import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s42063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 57349) (lf 57349)) (node (lf 7084274890716363292816) (lf 8412580075608140677150) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96718788228421268288241712) (lf 16577331248) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906726115) (lf 8707745992987516633114) (lf 15906726115) (lf 15906726115))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 9298167914032467279916) (lf 11879702695) (lf 11879702695)) (node (lf 1794255) (lf 9445363544462503018504) (lf 1794255) (lf 1794255)) (node (lf 2007267) (lf 15972810832) (lf 2007267) (lf 2007267))) (node (node (lf 10268893319) (lf 900806796556959774) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 9372063005305799114848) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101239497) (lf 7231763265011608305676) (lf 15101239497) (lf 15101239497)) (lf 70926889361469)) (node (node (lf 103914386186381) (lf 1080950782188306456) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 1062947927746248716) (lf 35738221912093) (lf 35738221912093)) (node (lf 12913153246644708950046) (lf 8781343811501069385742) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 9482770506747171569856))) (node (node (node (lf 89070240841860) (lf 3162443) (lf 89070240841860) (lf 89070240841860)) (node (lf 15503515783) (lf 7084360464600666636328) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 15972810803) (lf 141300197695665) (lf 141300197695665)) (node (lf 1639378441399468076) (lf 120957017227296) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9961593097067773902854) (lf 85771570872331) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8781505959783715618958) (lf 1080987067951611956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 647183) (lf 8707556831907562078216) (lf 647183) (lf 647183)) (node (lf 8121131061) (lf 8707854091473201627184) (lf 8121131061) (lf 8121131061))) (node (node (lf 101715631349897) (lf 954857688666898476) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 1112467182413004808) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 87970325725196) (lf 1794139) (lf 1794139)) (lf 141304224653501)) (node (node (lf 18144022421519) (lf 8264852999531353325596) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399599773) (lf 792711603165724686) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101304993) (lf 129751902421006) (lf 15101304993) (lf 15101304993)) (lf 3326217))) (node (node (node (lf 1543626759) (lf 3178845) (lf 1543626759) (lf 1543626759)) (node (lf 12550774947) (lf 1080981569588084776) (lf 12550774947) (lf 12550774947)) (node (lf 11953940565910645915652) (lf 1062952878165819452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007367613317292) (lf 8781532972581023940640) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520417992845) (lf 131956428505099) (lf 88520417992845) (lf 88520417992845)) (node (lf 132503030849681) (lf 1080973874617188416) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569875) (lf 120955406614536) (lf 14698569875) (lf 14698569875)) (node (lf 1040503) (lf 9445795923012080205892) (lf 1040503) (lf 1040503))) (node (node (lf 102815008776339) (lf 131953878761530) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 990866690986631176) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 140746884644876) (lf 68725718605853) (lf 68725718605853)) (lf 141304358985967)) (node (node (lf 720663361889681550) (lf 7084360458003596869660) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9298010295745849426076) (lf 12013748250) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079493) (lf 9445615749340171108366) (lf 134706081079493) (lf 134706081079493)) (lf 3326229))) (node (node (node (lf 9740205152082650513412) (lf 3195245) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906250925) (lf 6862999537914772619308) (lf 15906250925) (lf 15906250925)) (node (lf 44535120437257) (lf 140746079264848) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762365821102) (lf 129754184122416) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161240211) (lf 1008889889079164952) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 9150611991234194735176) (lf 434227) (lf 434227)) (node (lf 134705007206597) (lf 9445615746041636225032) (lf 134705007206597) (lf 134705007206597)) (lf 8389615675)) (node (node (lf 51129237069837) (lf 1144037460319125600) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845856923) (lf 12013633548) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218653) (lf 990868890010124300) (lf 139103322218653) (lf 139103322218653)) (lf 70926889394241)) (node (node (lf 10625756967207516209176) (lf 9298167905236374257692) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 10737836064) (lf 17114325167) (lf 17114325167)) (node (lf 8121016393) (lf 107762474844186) (lf 8121016393) (lf 8121016393)) (lf 3440941)))) (node (node (node (node (lf 90119) (lf 3473729) (lf 90119) (lf 90119)) (node (lf 8265006124671624741008) (lf 9371954882630858309662) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691421857) (lf 13154803780) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846282987) (lf 1062934181703188506) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988891270258698) (lf 3219847) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318524477583) (lf 1144046258291195948) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 6493893499862860808200) (lf 14832738501) (lf 14832738501)) (node (lf 2023651) (lf 140752253354076) (lf 2023651) (lf 2023651))) (node (node (lf 14429708439) (lf 1134993977180651550) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 1117024664285020260) (lf 1515671) (lf 1515671)) (node (lf 14295834777) (lf 8781289767206029213708) (lf 14295834777) (lf 14295834777)) (lf 114852675792889672658288700)) (node (node (lf 121506840682637) (lf 1080958478769815576) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 1112519959240359948) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 6936696425724523053070) (lf 1843297) (lf 1843297)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 3825541129) (lf 7084387486198430908456) (lf 3825541129) (lf 3825541129)) (node (lf 9445602264933595545776) (lf 882803945067020336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104396091621) (lf 7231916398394055458848) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365063) (lf 16107307075) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622121) (lf 1144046258828066868) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714383) (lf 6493974564656153624584) (lf 16040714383) (lf 16040714383)) (node (lf 16980582645) (lf 8707746011679214305340) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635278472) (lf 131952939237420) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120705081) (lf 12013600776) (lf 8120705081) (lf 8120705081)) (node (lf 1007707) (lf 720652911562194956) (lf 1007707) (lf 1007707)) (lf 139104664395965)) (node (node (lf 2080595983) (lf 9371657643955939688476) (lf 2080595983) (lf 2080595983)) (node (lf 106115557138589) (lf 1112492471583473678) (lf 106115557138589) (lf 106115557138589)) (node (lf 106993846205060452603936802) (lf 7231916388498450808846) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3260685))) (node (node (node (lf 10134560903) (lf 3293533) (lf 10134560903) (lf 10134560903)) (node (lf 128655344124076) (lf 9371954888128416448552) (lf 128655344124076) (lf 128655344124076)) (node (lf 1026932878649892996) (lf 1062957276212330564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13503516619794991923246) (lf 1071944679627030560) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 97317584773263) (lf 139654083887115) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751766673) (lf 1080987068756918336) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241820755) (lf 7231916385199915925512) (lf 6241820755) (lf 6241820755)) (node (lf 2089207) (lf 1153042459476590672) (lf 2089207) (lf 2089207))) (node (node (lf 981886983952629915) (lf 131954281414720) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11584834534455804051482) (lf 1062924286836965384) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12839492374438441861204) (lf 8117360102938608271372) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1153061709118619838)) (node (node (lf 855771350710796430) (lf 9297969746852769595420) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 846761396367941658) (lf 4362592303) (lf 4362592303)) (node (lf 134155788370116) (lf 1152999578523009038) (lf 134155788370116) (lf 134155788370116)) (lf 3162395))) (node (node (node (lf 92918464454789) (lf 3162479) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915728511117) (lf 7084387488397454164012) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646789) (lf 1153042459476590643) (lf 1646789) (lf 1646789)) (node (lf 141303419363505) (lf 12617121852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3557007385) (lf 756690508969213980) (lf 3557007385) (lf 3557007385)) (node (lf 1482931) (lf 1135039060915486792) (lf 1482931) (lf 1482931)) (node (lf 1761491) (lf 1152996279988125704) (lf 1761491) (lf 1761491)) (lf 16980599003)) (node (node (lf 6241394717) (lf 139654084034686) (lf 6241394717) (lf 6241394717)) (node (lf 35738222026797) (lf 1112485874379390988) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 8707854071681992327180) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304359002361)) (node (node (lf 123705863954589) (lf 1135039057962696732) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356260897) (lf 846764694902824992) (lf 35738356260897) (lf 35738356260897)) (node (lf 8120999977) (lf 130852219371546) (lf 8120999977) (lf 8120999977)) (lf 3211569)))) (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (node (lf 1859747) (lf 1117024659587399710) (lf 1859747) (lf 1859747)) (node (lf 141300197744801) (lf 1466448) (lf 141300197744801) (lf 141300197744801)) (node (lf 1941613) (lf 8781641055673546145818) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221903) (lf 7084387492795500675124) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832738445) (lf 8707502788712033533960) (lf 14832738445) (lf 14832738445)) (node (lf 2056371) (lf 7231970450385677025328) (lf 2056371) (lf 2056371))) (node (node (lf 1677910025) (lf 864783497096069160) (lf 1677910025) (lf 1677910025)) (node (lf 1466519) (lf 1135043461646352504) (lf 1466519) (lf 1466519)) (node (lf 16711950489) (lf 6493947545257412608012) (lf 16711950489) (lf 16711950489)) (lf 141304224768189)) (node (node (lf 990879889489084556) (lf 9150593950447406153752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 95509714830349899919622172) (lf 806229005224329230) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8657838161) (lf 8707583856803861233678) (lf 8657838161) (lf 8657838161)) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3260753) (lf 9463472261) (lf 9463472261)) (node (lf 101166882300070) (lf 9298023796645367906344) (lf 101166882300070) (lf 101166882300070)) (node (lf 9445602263833815416992) (lf 96765009854512) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590605) (lf 8781442900588476366880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113811198713999) (lf 131952669949963) (lf 113811198713999) (lf 113811198713999)) (node (lf 1369129474381430828) (lf 1080973874214535226) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184724396580942) (lf 8117288043145546956808) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980549861) (lf 990899676335702084) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590831888008332066826) (lf 131953073455150) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 846751500763291656) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 9445453618654073847820) (lf 14832853147) (lf 14832853147)) (lf 9445872513900345000124)) (node (node (lf 88521357615255) (lf 1080956280014962716) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472861) (lf 990869989521514510) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772475619) (lf 8781442890692871716878) (lf 15772475619) (lf 15772475619)) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3277151) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 1080990365681238056) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503909071) (lf 135804450734160) (lf 15503909071) (lf 15503909071)) (node (lf 140203907735783) (lf 9445723845626832846880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97317584773257) (lf 756688309945958424) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607889) (lf 1080990367291850816) (lf 132504104607889) (lf 132504104607889)) (node (lf 7852433477) (lf 8781442887394336833544) (lf 7852433477) (lf 7852433477)) (node (lf 8658034745) (lf 8781713149551467921500) (lf 8658034745) (lf 8658034745))) (node (node (lf 2214830107) (lf 1008916277358231624) (lf 2214830107) (lf 2214830107)) (node (lf 12819341499) (lf 639588116323221516) (lf 12819341499) (lf 12819341499)) (node (lf 12839492374438441811996) (lf 8117414146134136815628) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841401)) (node (node (lf 53328528793625) (lf 8265006121918684200988) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 1112496870435356698) (lf 12953575611) (lf 12953575611)) (node (lf 7449927779) (lf 8781713106670514438158) (lf 7449927779) (lf 7449927779)) (lf 3293467))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877965025420) (lf 1080969475228434476) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 745551) (lf 76974940848136) (lf 745551) (lf 745551)) (node (lf 132507124990128) (lf 140750105870396) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10182836931263069306884) (lf 864776900026302492) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11363716799950966136882) (lf 1144046260975550548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711868629) (lf 8781713103371979554824) (lf 16711868629) (lf 16711868629)) (lf 17114816699)) (node (node (lf 4093878285) (lf 5829873772398985314328) (lf 4093878285) (lf 4093878285)) (node (lf 33539064504349) (lf 882803942651101196) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523620443) (lf 9445795892225754628108) (lf 8523620443) (lf 8523620443)) (lf 141304358969537)) (node (node (lf 88521223381137) (lf 9372080982320913285148) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738222010401) (lf 87968916832288) (lf 35738222010401) (lf 35738222010401)) (node (lf 1621361843262521384) (lf 8707655920994969059354) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 8264916056523206393896) (lf 11342766215) (lf 11342766215)) (node (lf 106115557105825) (lf 14765416540) (lf 106115557105825) (lf 106115557105825)) (node (lf 68726792429613) (lf 96767761055776) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828892453732493) (lf 3441023) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040583343) (lf 8265006135112823734324) (lf 16040583343) (lf 16040583343)) (node (lf 663631) (lf 84671522357256) (lf 663631) (lf 663631)) (node (lf 9224480056518695862450) (lf 8781532981377116962864) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428900450345598984) (lf 131952670801960) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1368215) (lf 12013461584) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227672) (lf 8117261023746805940236) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719085)) (node (node (lf 990895282853224588) (lf 1135039057694261272) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557187741) (lf 720654013691068430) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555735073) (lf 103363622961166) (lf 53332555735073) (lf 53332555735073)) (lf 3178761))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 101166882300040) (lf 8486403086197690269736) (lf 101166882300040) (lf 101166882300040)) (node (lf 55531042054213) (lf 1112519961656279088) (lf 55531042054213) (lf 55531042054213)) (node (lf 9298240007368016167084) (lf 8781496943784004911136) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 927837190414786694) (lf 900825483422752832) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 106114751783081) (lf 1117024661466447930) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698586323) (lf 96766150443016) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 8707854102468317904964) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421711769747) (lf 1135006071808557108) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 74772159815688) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 9395896332) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 105014166282383) (lf 7822194192156302082076) (lf 105014166282383) (lf 105014166282383)) (node (lf 7084401006900703232156) (lf 720660606197432346) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806341) (lf 882783597659455502) (lf 6778806341) (lf 6778806341)) (lf 3178773))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 1351139265865973805) (lf 1144046258022760488) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 126458200129670) (lf 135805524607056) (lf 126458200129670) (lf 126458200129670)) (node (lf 131407411994799) (lf 103365904662576) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 792721505079378056) (lf 864774701003046936) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 8855301943827497320592) (lf 1080980472223924296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510330785989) (lf 882780299124572168) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315284664)) (node (node (lf 1946378253) (lf 1026943870007279712) (lf 1946378253) (lf 1946378253)) (node (lf 16845873339) (lf 806229005090111500) (lf 16845873339) (lf 16845873339)) (node (lf 139103053766813) (lf 8117450174931155845132) (lf 139103053766813) (lf 139103053766813)) (lf 70927023808577)) (node (node (lf 10625612834976808796184) (lf 1080973872201269276) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 990890334647713818) (lf 12819325103) (lf 12819325103)) (node (lf 1108016365720846502) (lf 8117288053041151606810) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211553))) (node (node (node (lf 7379454317793767399558) (lf 3424627) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060943) (lf 1080980470344876076) (lf 61026184060943) (lf 61026184060943)) (node (lf 12175328519692063621130) (lf 630578719991365640) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 958515) (lf 130855037943876) (lf 958515) (lf 958515))) (node (node (lf 5838675991) (lf 1116978479159509020) (lf 5838675991) (lf 5838675991)) (node (lf 134152768102578) (lf 1080990369439334496) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101255833) (lf 5903597691702104670220) (lf 15101255833) (lf 15101255833)) (lf 2072701)) (node (node (lf 85837127663781805736280076) (lf 1080949682676662296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 135799081926668) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620383) (lf 6936669404126758780942) (lf 8523620383) (lf 8523620383)) (lf 141304224686273)) (node (node (lf 123708011454621) (lf 1080958479172468766) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737953509409) (lf 1112519960582537248) (lf 35737953509409) (lf 35737953509409)) (node (lf 7449960547) (lf 8707709964190497603610) (lf 7449960547) (lf 7449960547)) (lf 3359035))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 8264866511433774596240) (lf 1080969474288910366) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96718788228421268288241696) (lf 12616958003) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 8781532969282489057306) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1080989266438029356) (lf 12819243183) (lf 12819243183)) (node (lf 1925327) (lf 5682236760618164142088) (lf 1925327) (lf 1925327)) (node (lf 2007251) (lf 17180917840) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 1008893187614048286) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 9372081019704308629600) (lf 1515699) (lf 1515699)) (node (lf 16711950549) (lf 639588118269378572) (lf 16711950549) (lf 16711950549)) (lf 68726792364093)) (node (node (lf 121506572230797) (lf 7379454317788934766616) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 1112518859728715788) (lf 68723839311917) (lf 68723839311917)) (node (lf 12913288357932333449246) (lf 9445426598155821203470) (lf 12913288357932333449246) (lf 12913288357932333449246)) (lf 9482770506746634698944))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 7379508369780556333096) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 15973376110) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057873125) (lf 129753110380576) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9961593105863866925062) (lf 85771571191836) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450033) (lf 9298167918430513791028) (lf 1450033) (lf 1450033)) (node (lf 7449731087) (lf 8781343808202534502408) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 8781641067768174051376) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780617) (lf 1008900884195442732) (lf 10805780617) (lf 10805780617)) (node (lf 8120639541) (lf 806229004821676040) (lf 8120639541) (lf 8120639541)) (node (lf 761947) (lf 6493974566855176880140) (lf 761947) (lf 761947)) (lf 141304224522429)) (node (node (lf 2214846487) (lf 8412426952121298173980) (lf 2214846487) (lf 2214846487)) (node (lf 139100906021037) (lf 806241099852414990) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474209) (lf 130851414065166) (lf 141302345474209) (lf 141302345474209)) (lf 3178765))) (node (node (node (lf 2617368583) (lf 3195229) (lf 2617368583) (lf 2617368583)) (node (lf 15772115117) (lf 1080987067146305576) (lf 15772115117) (lf 15772115117)) (node (lf 125908377215173) (lf 107764152664132) (lf 125908377215173) (lf 125908377215173)) (node (lf 1957999) (lf 9445615759235775758368) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 131956428505155) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766697) (lf 1080980471687053376) (lf 106114751766697) (lf 106114751766697)) (node (lf 981902380739747986) (lf 129751499767816) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 974951) (lf 9445804930211334963268) (lf 974951) (lf 974951))) (node (node (lf 120409073901723) (lf 1135009370343440442) (lf 120409073901723) (lf 120409073901723)) (node (lf 9150449853405299277976) (lf 990890333439754248) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057749) (lf 6936768482219049484300) (lf 68725987057749) (lf 68725987057749)) (lf 141304358887615)) (node (node (lf 855771900802187414) (lf 7379508363183486566428) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808193998979228) (lf 792718200235491354) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260036) (lf 990869989521752078) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375385))) (node (node (node (lf 9740205152083657170950) (lf 3244397) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12684992653) (lf 7084360466799689891884) (lf 12684992653) (lf 12684992653)) (node (lf 4899512329) (lf 140754065293392) (lf 4899512329) (lf 4899512329)) (node (lf 9372022478413690945710) (lf 130853695766576) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 945853788618670227) (lf 131951597060120) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 483379) (lf 1080990367828721736) (lf 483379) (lf 483379)) (node (lf 1098999269653364932) (lf 990866690986868744) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8523833451)) (node (node (lf 51131384569883) (lf 131956697333860) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029082) (lf 9396215820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 1062926485121794060) (lf 139103053717661) (lf 139103053717661)) (lf 70926620958785)) (node (node (lf 88521357631641) (lf 9371954881531346681884) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 12013797408) (lf 17114325151) (lf 17114325151)) (node (lf 8121016361) (lf 10335420442) (lf 8121016361) (lf 8121016361)) (lf 3457325)))) (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 8265006124671490523280) (lf 1080989265498505246) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197744829) (lf 13154312260) (lf 141300197744829) (lf 141300197744829)) (node (lf 1958123) (lf 1071941381092147226) (lf 1958123) (lf 1958123))) (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403519221927) (lf 1080969475362652206) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 6936615357632695353352) (lf 15906480325) (lf 15906480325)) (node (lf 2023603) (lf 130857722298476) (lf 2023603) (lf 2023603))) (node (node (lf 7895918115861830975622) (lf 774711504548495400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 1135039062794535012) (lf 2023609) (lf 2023609)) (node (lf 16711852185) (lf 9445372553860781031436) (lf 16711852185) (lf 16711852185)) (lf 114852565098911132447113276)) (node (node (lf 121508719763613) (lf 7379508360984463310872) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570745373) (lf 1153019920293822476) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321745) (lf 7231844330904412749838) (lf 6510321745) (lf 6510321745)) (lf 3227907))) (node (node (node (lf 106501) (lf 3178833) (lf 106501) (lf 106501)) (node (lf 97318121824393) (lf 7379562412976084877352) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545760) (lf 1112496871911751728) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507057823917) (lf 792721500716531744) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387271) (lf 131951864864796) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416605737) (lf 8265006138411358617658) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791076936) (lf 6936696422425988169736) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16712114405) (lf 8781532987974186729532) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 1116987275252531244) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 9127780360) (lf 3825541145) (lf 3825541145)) (node (lf 745499) (lf 8117288045344570212364) (lf 745499) (lf 745499)) (lf 139104127525053)) (node (node (lf 4228112411) (lf 7084306414808068325404) (lf 4228112411) (lf 4228112411)) (node (lf 139101174472885) (lf 882803942785318926) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 792711605111881742) (lf 15504023779) (lf 15504023779)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (node (lf 128655344107682) (lf 8486529186987256873000) (lf 128655344107682) (lf 128655344107682)) (node (lf 1026937276696404100) (lf 1071964475467087940) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13503584176538449985582) (lf 1153009474127659040) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 88520417976457) (lf 139654083887171) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751733905) (lf 9298167925027583557696) (lf 106114751733905) (lf 106114751733905)) (node (lf 5704933445) (lf 792708306576998408) (lf 5704933445) (lf 5704933445)) (node (lf 2023655) (lf 1071986461069115472) (lf 2023655) (lf 2023655))) (node (node (lf 981886983818403986) (lf 1116998270368809024) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091634) (lf 1112518859460280328) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839366271999406669852) (lf 8707655913298387664908) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153061708850118846)) (node (node (lf 1318945) (lf 7084387479601361141788) (lf 1318945) (lf 1318945)) (node (lf 4362592287) (lf 846775146571595802) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260036) (lf 8707854072781503954958) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195163))) (node (node (node (lf 110512261111941) (lf 3211631) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812916909) (lf 1080966176693501996) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490495625) (lf 5239505895649074839560) (lf 13490495625) (lf 13490495625)) (node (lf 141303419347121) (lf 120958896275516) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5704491033) (lf 774704907478728732) (lf 5704491033) (lf 5704491033)) (node (lf 1532083) (lf 1144046260170244168) (lf 1532083) (lf 1532083)) (node (lf 1761431) (lf 8707854069482969071624) (lf 1761431) (lf 1761431)) (lf 16980598971)) (node (node (lf 33537319477261) (lf 1135043455203901560) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 846775145632071692) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 8781641047976964751372) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304359002353)) (node (node (lf 106113677910161) (lf 1144046257217454108) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356162593) (lf 1112496870838009888) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778593321) (lf 7231916395095520575514) (lf 6778593321) (lf 6778593321)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 1144046257351671838) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 974928) (lf 106115557171377) (lf 106115557171377)) (node (lf 68726792478821) (lf 9445723842328297963546) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 774704907479523460) (lf 3539325) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745419407) (lf 8264979113515059462196) (lf 11745419407) (lf 11745419407)) (node (lf 15906480269) (lf 8781289765007005958152) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 882802289357127728) (lf 1859795) (lf 1859795))) (node (node (lf 2214797321) (lf 900812294115098664) (lf 2214797321) (lf 2214797321)) (node (lf 1564839) (lf 1144050660901109880) (lf 1564839) (lf 1564839)) (node (lf 16711753881) (lf 6936669403027247153164) (lf 16711753881) (lf 16711753881)) (lf 139105067180253)) (node (node (lf 990895282853224602) (lf 1080989265095852056) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 95509714816837451367415836) (lf 1112473779885522958) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510223393) (lf 8781370833098833657870) (lf 6510223393) (lf 6510223393)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 96768366002312) (lf 9371810772940340330536) (lf 96768366002312) (lf 96768366002312)) (node (lf 565315) (lf 135801497845808) (lf 565315) (lf 565315)) (node (lf 139104127590573) (lf 7231970441589584003104) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113811198828687) (lf 131952670171176) (lf 113811198828687) (lf 113811198828687)) (node (lf 1369129474381430824) (lf 1080987068354265146) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 184724396580936) (lf 8707583853505326350344) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980549845) (lf 1062957271447371844) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957989897477251082) (lf 837768496401563700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 846775145363636232) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 96766418878476) (lf 14698569883) (lf 14698569883)) (lf 9445872513899808129212)) (node (node (lf 88521357615247) (lf 6641602571436743295004) (lf 88521357615247) (lf 88521357615247)) (node (lf 103915996946589) (lf 990890333842407438) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007331) (lf 7231970431693979353102) (lf 15504007331) (lf 15504007331)) (lf 3260687))) (node (node (node (lf 1171591) (lf 3318163) (lf 1171591) (lf 1171591)) (node (lf 59927477755949) (lf 9150620980841263448104) (lf 59927477755949) (lf 59927477755949)) (node (lf 126458200178888) (lf 129749620490291) (lf 126458200178888) (lf 126458200178888)) (node (lf 132507192058031) (lf 8781713116566119088160) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 720655664502898824) (lf 774702708455473176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7084346957107568115856) (lf 1117024661869101120) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12544308438262509879364) (lf 7231970428395444469768) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 13872528070710259515448)) (node (node (lf 18143888236557) (lf 131954818285640) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 806222408020246540) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218715) (lf 8707709956493916209164) (lf 139103322218715) (lf 139103322218715)) (lf 70927023841377)) (node (node (lf 53330676293663) (lf 1080969474154692636) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 98416626106394) (lf 12953575599) (lf 12953575599)) (node (lf 16040911075) (lf 9445795893325266255886) (lf 16040911075) (lf 16040911075)) (lf 3326235))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 9298023798844391161900) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 6493884492663606050824) (lf 876623) (lf 876623)) (node (lf 1153054011731837104) (lf 13153992772) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182981046451145162756) (lf 900805697045331996) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 103366442524850) (lf 1080987070233313366) (lf 103366442524850) (lf 103366442524850)) (node (lf 14430150809) (lf 9445795890026731372552) (lf 14430150809) (lf 14430150809)) (lf 16846250171)) (node (node (lf 6241361933) (lf 6641530511643681980440) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860085) (lf 882782500765073420) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510305311) (lf 9445804899425009385484) (lf 6510305311) (lf 6510305311)) (lf 141304358904001)) (node (node (lf 106113677893785) (lf 8412471989217083588638) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221944865) (lf 135800424103968) (lf 35738221944865) (lf 35738221944865)) (node (lf 1925227) (lf 8781442897289941483546) (lf 1925227) (lf 1925227)) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 1080958479843557416) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 16577691740) (lf 141300197728433) (lf 141300197728433)) (node (lf 1639378441399517284) (lf 103364830920736) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 918828892453707908) (lf 3211649) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452239) (lf 1080969475765305396) (lf 16040452239) (lf 16040452239)) (node (lf 7449747535) (lf 6936669400828223897608) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 990888681219424304) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929289) (lf 1134999474738790440) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023575) (lf 806221308240166920) (lf 2023575) (lf 2023575)) (node (lf 1117010369560772760) (lf 8707556834106585333772) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224719069)) (node (node (lf 1302559) (lf 1144046256949018648) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 9529876494) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313249) (lf 107761669537806) (lf 70925010313249) (lf 70925010313249)) (lf 3211529))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 11745468579) (lf 1080973873006575656) (lf 11745468579) (lf 11745468579)) (node (lf 11953940565910847266882) (lf 882808893070671932) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8855504637150434525356) (lf 882793493264105504) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 927837191354318991) (lf 1008916274136809483) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318524493969) (lf 1135039059975962682) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916691) (lf 103363220307976) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 8781641078763290329156) (lf 16443416757) (lf 16443416757))) (node (node (lf 102815008792731) (lf 1144013271063314484) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 98415418146824) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057755) (lf 120955675049996) (lf 68725987057755) (lf 68725987057755)) (lf 8658083951)) (node (node (lf 87421577519247) (lf 1080958479038251036) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697964) (lf 806232304564568090) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315693637) (lf 8117450176030667472910) (lf 7315693637) (lf 7315693637)) (lf 3195157))) (node (node (node (lf 40134926082057) (lf 3309929) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865974057410572) (lf 9298275998224501112872) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 126458200178822) (lf 130853897093200) (lf 126458200178822) (lf 126458200178822)) (node (lf 140203773452463) (lf 107763951239216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 792721505079361672) (lf 900803498022076440) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8855301943827497287824) (lf 1080987069293789256) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832804037) (lf 8117450172732132589576) (lf 14832804037) (lf 14832804037)) (lf 2056315)) (node (node (lf 4093878299) (lf 131956428898400) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393243) (lf 1112473779751305228) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 8707745985290935238668) (lf 139103322218709) (lf 139103322218709)) (lf 70927023611969)) (node (node (lf 10625756950164884652056) (lf 1080980469271134236) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 1062947928685772826) (lf 12819325087) (lf 12819325087)) (node (lf 8121016421) (lf 8707583863400931000346) (lf 8121016421) (lf 8121016421)) (lf 3244321))) (node (node (node (lf 7379454317793767399556) (lf 3539315) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049777679) (lf 1080981569856520236) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695949) (lf 8117197971152999383048) (lf 1695949) (lf 1695949)) (node (lf 1007667) (lf 140750642741316) (lf 1007667) (lf 1007667))) (node (node (lf 5838725143) (lf 1134992877669023772) (lf 5838725143) (lf 5838725143)) (node (lf 134153036538034) (lf 1117024664016584800) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711868617) (lf 78074720927756) (lf 16711868617) (lf 16711868617)) (lf 70926889607277)) (node (node (lf 88521223397517) (lf 6346391613663047041048) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221977645) (lf 990868890009886732) (lf 35738221977645) (lf 35738221977645)) (node (lf 8523571231) (lf 7231817309306648477710) (lf 8523571231) (lf 8523571231)) (lf 141303956250817)) (node (node (lf 106113677861009) (lf 7379562407478526738462) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862534689) (lf 1153009474127421472) (lf 70922862534689) (lf 70922862534689)) (node (lf 8255299691) (lf 8781496940485470027802) (lf 8255299691) (lf 8255299691)) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 8265006124671624773784) (lf 1080973872335487006) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268019740704) (lf 12617932860) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941739) (lf 9445615755937240875034) (lf 1941739) (lf 1941739))) (node (node (lf 1206980094170578948) (lf 3539321) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702671) (lf 1117024660526923820) (lf 11879702671) (lf 11879702671)) (node (lf 1925339) (lf 5903597689503081414664) (lf 1925339) (lf 1925339)) (node (lf 2007219) (lf 129757136912476) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1026907586123563038) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 1080990369707769956) (lf 1564857) (lf 1564857)) (node (lf 15101239449) (lf 8117206980551277395980) (lf 15101239449) (lf 15101239449)) (lf 114852675792889672658419804)) (node (node (lf 121508719730843) (lf 8264898033328603856920) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 1071955127001006092) (lf 68723839311901) (lf 68723839311901)) (node (lf 12913288357932333383710) (lf 87970459942926) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 9482770504547611443392))) (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 3825606697) (lf 8264952085320225423400) (lf 3825606697) (lf 3825606697)) (node (lf 141300197630113) (lf 846773490995847216) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104396091627) (lf 130852622024736) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961593105864873598986) (lf 105562780491840) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189365801) (lf 1080989266974900276) (lf 26941189365801) (lf 26941189365801)) (node (lf 1958095) (lf 9445426594857286320136) (lf 1958095) (lf 1958095)) (node (lf 7852564533) (lf 8781713125362212110384) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416458905) (lf 1026915282704957484) (lf 12416458905) (lf 12416458905)) (node (lf 4362543145) (lf 1112473779482869768) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 6936696424625011425292) (lf 6241869851) (lf 6241869851)) (lf 139104664527069)) (node (node (lf 2214846479) (lf 1080950782456741916) (lf 2214846479) (lf 2214846479)) (node (lf 139100906021021) (lf 1112485874513608718) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821409) (lf 140747018862606) (lf 17248821409) (lf 17248821409)) (lf 3195149))) (node (node (node (lf 9666265043505212620807) (lf 3244381) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 102266259734690) (lf 9150593959243499175976) (lf 102266259734690) (lf 102266259734690)) (node (lf 1026937276964864197) (lf 135802840023108) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 69826438324271) (lf 990879885126402080) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88520417992841) (lf 136355548954691) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318390276241) (lf 9371900858127027437632) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 130851011411976) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 1062970465587003472) (lf 974935) (lf 974935))) (node (node (lf 837756402579759250) (lf 900825488254632000) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 1062924286098300936) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 7231916387398939181068) (lf 53332555767837) (lf 53332555767837)) (lf 1153061709118619886)) (node (node (lf 855771900802187406) (lf 1080962877084827676) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564735) (lf 806241100657721370) (lf 1564735) (lf 1564735)) (node (lf 134156258156770) (lf 1062927584633421838) (lf 134156258156770) (lf 134156258156770)) (lf 3424537))) (node (node (node (lf 9740205152083657170948) (lf 3309933) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906349229) (lf 1080962878158569516) (lf 15906349229) (lf 15906349229)) (node (lf 5436416009) (lf 1062970470351863900) (lf 5436416009) (lf 5436416009)) (node (lf 141303419363565) (lf 140749300564016) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1946361875) (lf 1116976280136253464) (lf 1946361875) (lf 1946361875)) (node (lf 417827) (lf 9150620998433449492552) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 1062924286098538504) (lf 1761367) (lf 1761367)) (lf 17114833147)) (node (node (lf 2214830093) (lf 136355549151352) (lf 2214830093) (lf 2214830093)) (node (lf 1548349) (lf 16577036300) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344076) (lf 1071933684510752780) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 14167680482238421467232)) (node (node (lf 88521357631633) (lf 1080989265364287516) (lf 88521357631633) (lf 88521357631633)) (node (lf 9371810785588751483038) (lf 16577200160) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6912811049) (lf 120956614574106) (lf 6912811049) (lf 6912811049)) (lf 3440943)))) (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 9150611968144450551838) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 16577495108) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925347) (lf 1153006175592775706) (lf 1925347) (lf 1925347))) (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155279) (lf 1080987067548958766) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758931085) (lf 639585919246123016) (lf 13758931085) (lf 13758931085)) (node (lf 2056419) (lf 140753327095916) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 810740301567524904) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1144046262049292388) (lf 1564851) (lf 1564851)) (node (lf 16711950537) (lf 5903651734897633214476) (lf 16711950537) (lf 16711950537)) (lf 141304224768237)) (node (node (lf 121508719730829) (lf 1080969473886257176) (lf 121508719730829) (lf 121508719730829)) (node (lf 95507501207548606221221916) (lf 1153057303689166860) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8657838173) (lf 720654011073822734) (lf 8657838173) (lf 8657838173)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222793) (lf 8265006128515753967656) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595480224) (lf 96762392371248) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091597) (lf 8117360113933724549152) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938927759) (lf 1134992876326379548) (lf 96217938927759) (lf 96217938927759)) (node (lf 11215908654132681343016) (lf 1080969476167958586) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513262256791076936) (lf 7231844327605877866504) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16712114389) (lf 8707854098070271393852) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673631771) (lf 1135001673762045996) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 16577003528) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 8707583855704349605900) (lf 14832853203) (lf 14832853203)) (lf 9445872513900345131228)) (node (node (lf 2080563215) (lf 7379454319987958022172) (lf 2080563215) (lf 2080563215)) (node (lf 106115557073053) (lf 78070694699022) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772459235) (lf 8117360104038119899150) (lf 15772459235) (lf 15772459235)) (lf 3326221))) (node (node (node (lf 1122439) (lf 3162463) (lf 1122439) (lf 1122439)) (node (lf 128655344124066) (lf 1080989266169593896) (lf 128655344124066) (lf 128655344124066)) (node (lf 1026937276964839556) (lf 120952453726259) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13503584176538181550126) (lf 8707854082677108604960) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 97316510998665) (lf 702645114417414168) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607913) (lf 9371954901322555981888) (lf 132504104607913) (lf 132504104607913)) (node (lf 6241820741) (lf 8117360100739585015816) (lf 6241820741) (lf 6241820741)) (node (lf 2023639) (lf 1153051255569743952) (lf 2023639) (lf 2023639))) (node (node (lf 981886983952621714) (lf 1135012668878323776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 1152996279987888136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 8781442889593360089100) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1148555360443678910)) (node (node (lf 18144022470681) (lf 1080966175619760156) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523358271) (lf 1112492472388780058) (lf 8523358271) (lf 8523358271)) (node (lf 134156258156740) (lf 8781641049076476379150) (lf 134156258156740) (lf 134156258156740)) (lf 3244315))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577741) (lf 9297996777246626889772) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646729) (lf 5682227753418909384712) (lf 1646729) (lf 1646729)) (node (lf 140753663541484) (lf 129754989428796) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5704687641) (lf 810733704497758236) (lf 5704687641) (lf 5704687641)) (node (lf 1466531) (lf 1080987070099095636) (lf 1466531) (lf 1466531)) (node (lf 15101255893) (lf 8781641045777941495816) (lf 15101255893) (lf 15101255893)) (lf 17114816747)) (node (node (lf 51129505521677) (lf 1144050654458658936) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 1112492471449255948) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 9445723834631716569100) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304359002337)) (node (node (lf 123705863954577) (lf 9298275991627431346204) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862583841) (lf 87966299349024) (lf 70922862583841) (lf 70922862583841)) (node (lf 8120770601) (lf 792718202181648410) (lf 8120770601) (lf 8120770601)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 7084324435803647606824) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 2023504) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930565189677) (lf 8781713113267584204826) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 918820095555379332) (lf 3383707) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452263) (lf 1080966177230372916) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472097415308) (lf 9445372551661757775880) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859763) (lf 8117450194722365145136) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 1008898685172187176) (lf 3825475609) (lf 3825475609)) (node (lf 1564823) (lf 1144052859924365436) (lf 1564823) (lf 1564823)) (node (lf 1117015867253227720) (lf 7231817308207136849932) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105067180221)) (node (node (lf 8117414157133615939724) (lf 1080990364607496216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187765) (lf 720654009127665678) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838113) (lf 9445453619753585475598) (lf 8657838113) (lf 8657838113)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3342673) (lf 13221601413) (lf 13221601413)) (node (lf 101166412513416) (lf 8265042157312772997160) (lf 101166412513416) (lf 101166412513416)) (node (lf 811075) (lf 990888681219186736) (lf 811075) (lf 811075)) (node (lf 139104127393965) (lf 8117414157129253093408) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206245908614) (lf 131952938418187) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1369129474381414440) (lf 9298167921729048674362) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839167571) (lf 8781370829800298774536) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 1071964470836330564) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590957988797898440714) (lf 864790094165835828) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622837) (lf 846751504722788360) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 103363488743436) (lf 16846119067) (lf 16846119067)) (lf 9335178535360133824700)) (node (node (lf 105014166282395) (lf 6862963500321660567580) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971885) (lf 1112510063769780238) (lf 139100905971885) (lf 139100905971885)) (node (lf 1053968771944571042) (lf 8117414147233648443406) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3293455))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 59926672416781) (lf 1117024660258488360) (lf 59926672416781) (lf 59926672416781)) (node (lf 117661570236550) (lf 129754385449040) (lf 117661570236550) (lf 117661570236550)) (node (lf 140203907735727) (lf 9445795903220870905888) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 792713258540826760) (lf 810731505474502680) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8855301943827497320616) (lf 1135039060378615872) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804051) (lf 8117414143935113560072) (lf 14832804051) (lf 14832804051)) (lf 17249018101)) (node (node (lf 33537319477275) (lf 131955623592020) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001528627387) (lf 639588120886624268) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103053766869) (lf 8781496932788888633356) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841345)) (node (node (lf 35736342732825) (lf 9298023790048298139676) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 135800021450778) (lf 12953575583) (lf 12953575583)) (node (lf 15504007335) (lf 87971265249306) (lf 15504007335) (lf 15504007335)) (lf 3375389))) (node (node (node (lf 7379454313395251101828) (lf 3359091) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026184060967) (lf 9371810775139363586092) (lf 61026184060967) (lf 61026184060967)) (node (lf 647179) (lf 6936606350433440595976) (lf 647179) (lf 647179)) (node (lf 140753663541424) (lf 120959433146436) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10182981059645553131524) (lf 1008892088102420508) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1098981675520925874) (lf 1144046261109768278) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101255881) (lf 9445804897225986129928) (lf 15101255881) (lf 15101255881)) (lf 16846119099)) (node (node (lf 6241624093) (lf 6862891440528599253016) (lf 6241624093) (lf 6241624093)) (node (lf 33539064438813) (lf 1112496869495832588) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523620439) (lf 84671925010446) (lf 8523620439) (lf 8523620439)) (lf 141304224751857)) (node (node (lf 106113677893777) (lf 1080956280149180446) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862567473) (lf 990879885126164512) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449976939) (lf 7231970438291049119770) (lf 7449976939) (lf 7449976939)) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 7379481348182792060968) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728417) (lf 15839158380) (lf 141300197728417) (lf 141300197728417)) (node (lf 1639370194860933164) (lf 107762877497376) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1171471) (lf 3277185) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 9298023803242437673012) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465167) (lf 693629114774667272) (lf 5436465167) (lf 5436465167)) (node (lf 8389599349) (lf 1062946276331094064) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 810742500590780460) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 1112466082901360648) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 8781343810401557757964) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224719037)) (node (node (lf 18144022454287) (lf 6641539521041959993372) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665325) (lf 12013649934) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010214945) (lf 9530114062) (lf 70925010214945) (lf 70925010214945)) (lf 3227913))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 12550791341) (lf 9150485872852442087464) (lf 12550791341) (lf 12550791341)) (node (lf 11953868501719538221060) (lf 990895278289027123) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368015970476) (lf 8117450185926272122912) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 927837191354310790) (lf 1008916274136809539) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030849705) (lf 1144046259230720058) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602707) (lf 107761266884616) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040562678857908) (lf 9445723865418042146884) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407194837147) (lf 864793392700719162) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 74774777298952) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605909) (lf 129751768203276) (lf 68725718605909) (lf 68725718605909)) (lf 8523735103)) (node (node (lf 105014032031887) (lf 1080959578549895196) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 1112477079225761818) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852564549) (lf 8707745986390446866446) (lf 7852564549) (lf 7852564549)) (lf 3227925))) (node (node (node (lf 9740061028098481635332) (lf 3441003) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685025453) (lf 9372062974519473537064) (lf 12685025453) (lf 12685025453)) (node (lf 1646665) (lf 135805658841168) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017742) (lf 11811815472) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 221203) (lf 954846693550620696) (lf 221203) (lf 221203)) (node (lf 8855301943827363070096) (lf 8486529204579442917448) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16443482325) (lf 8707745983091911983112) (lf 16443482325) (lf 16443482325)) (lf 8523849851)) (node (node (lf 6241361947) (lf 1117015862554853472) (lf 6241361947) (lf 6241361947)) (node (lf 12819325083) (lf 806232303625043980) (lf 12819325083) (lf 12819325083)) (node (lf 123709890928797) (lf 8781532961585907662860) (lf 123709890928797) (lf 123709890928797)) (lf 70926889590881)) (node (node (lf 10625756967207516225564) (lf 1080987066340999196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 1112518860668239898) (lf 17114325179) (lf 17114325179)) (node (lf 6913040457) (lf 96767358402586) (lf 6913040457) (lf 6913040457)) (lf 3277089))) (node (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 61027123585039) (lf 1080987067414741036) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794253) (lf 8707493781512778776584) (lf 1794253) (lf 1794253)) (node (lf 111830139851395718072385586) (lf 14764703824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893331) (lf 1144000076923781148) (lf 10268893331) (lf 10268893331)) (node (lf 417831) (lf 1135039062526099552) (lf 417831) (lf 417831)) (node (lf 14430052505) (lf 6493893502061884063756) (lf 14430052505) (lf 14430052505)) (lf 70926889492573)) (node (node (lf 103914654638235) (lf 6641539518842936737816) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977629) (lf 990890333708189708) (lf 35738221977629) (lf 35738221977629)) (node (lf 8523538463) (lf 693632413309550606) (lf 8523538463) (lf 8523538463)) (lf 9482770506747171700960)) (node (node (lf 123705863905425) (lf 7822284265248361283614) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862469153) (lf 12013928496) (lf 70922862469153) (lf 70922862469153)) (node (lf 13355992209000642732130) (lf 882790194729222170) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 8265006124671624773776) (lf 1080987066475216926) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421873) (lf 13153894451) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040943843) (lf 990876586591518746) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206988890263601156) (lf 3187075) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16040468655) (lf 1135039059036438572) (lf 16040468655) (lf 16040468655)) (node (lf 128657491869900) (lf 78074452492296) (lf 128657491869900) (lf 128657491869900)) (node (lf 2056439) (lf 130856648556636) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 131951999713310) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 9150621013826612281444) (lf 1515687) (lf 1515687)) (node (lf 16711852233) (lf 8707502790911056789516) (lf 16711852233) (lf 16711852233)) (lf 114852675792889672658419772)) (node (node (lf 103914654638221) (lf 1080956279746527256) (lf 103914654638221) (lf 103914654638221)) (node (lf 33538661785629) (lf 1071933685114978316) (lf 33538661785629) (lf 33538661785629)) (node (lf 12913288357932064948254) (lf 6493974567954688507918) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 9482761497348356702400))) (node (node (node (lf 73733) (lf 3293515) (lf 73733) (lf 73733)) (node (lf 3288670217) (lf 1080962877890134056) (lf 3288670217) (lf 3288670217)) (node (lf 7121298999747529801888) (lf 1112492473865175088) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104127639781) (lf 140748226822176) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 81605370723245044522893318) (lf 16107307019) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35737416622125) (lf 1135039059573309492) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695887) (lf 87970057289736) (lf 1695887) (lf 1695887)) (node (lf 7852433461) (lf 8117450201319434911804) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393353) (lf 1035922481959714860) (lf 12416393353) (lf 12416393353)) (node (lf 4362543129) (lf 9127223304) (lf 4362543129) (lf 4362543129)) (node (lf 745555) (lf 7231844329804901122060) (lf 745555) (lf 745555)) (lf 139104664527037)) (node (node (lf 4228128799) (lf 9297870667660967264284) (lf 4228128799) (lf 4228128799)) (node (lf 106115557138605) (lf 846754799298174990) (lf 106115557138605) (lf 106115557138605)) (node (lf 140752589652128) (lf 6936768483318561112078) (lf 140752589652128) (lf 140752589652128)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3277149) (lf 9597689991) (lf 9597689991)) (node (lf 128654538801314) (lf 9298167911833444024360) (lf 128654538801314) (lf 128654538801314)) (node (lf 954875284611965060) (lf 990899682174271556) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13503584176538450182222) (lf 1062937480238071840) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 97316511015049) (lf 138554572243011) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030833321) (lf 1080981571198697536) (lf 132503030833321) (lf 132503030833321)) (node (lf 51132995625029) (lf 140746616209416) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 1071977664975962192) (lf 2040055) (lf 2040055))) (node (node (lf 981871590655615122) (lf 1008911879311720512) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 67624059232283) (lf 1062947927477813256) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725987057693) (lf 792710505600253964) (lf 68725987057693) (lf 68725987057693)) (lf 9445881521099734106302)) (node (node (lf 855771900802154638) (lf 9150395794262824747036) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362592315) (lf 1112485875318915098) (lf 4362592315) (lf 4362592315)) (node (lf 129757741859012) (lf 1071934784022380558) (lf 129757741859012) (lf 129757741859012)) (lf 3473689))) (node (node (node (lf 84122371432581) (lf 3342701) (lf 84122371432581) (lf 84122371432581)) (node (lf 15906218125) (lf 9297969755648862617644) (lf 15906218125) (lf 15906218125)) (node (lf 1477224663142137864) (lf 1071977664975962163) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507192107185) (lf 107764756545596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704458259) (lf 711654512695427100) (lf 5704458259) (lf 5704458259)) (node (lf 417811) (lf 1117024662405972040) (lf 417811) (lf 417811)) (node (lf 1540295949585891350) (lf 1071931485487497224) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16980599019)) (node (node (lf 4093911069) (lf 138554572406908) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026805) (lf 806241099718197260) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265136760400524181660) (lf 1152998479011381260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 14167680482238421270592)) (node (node (lf 106113677910173) (lf 1117024659453181980) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 792721498770374688) (lf 1581121) (lf 1581121)) (node (lf 8121000009) (lf 129752707727386) (lf 8121000009) (lf 8121000009)) (lf 3178801)))) (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 1368227) (lf 1080990365010149406) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 655411) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056427) (lf 8707854079378573721626) (lf 2056427) (lf 2056427))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458762415) (lf 1144046258425413678) (lf 131404458762415) (lf 131404458762415)) (node (lf 15906611405) (lf 8117206978352254140424) (lf 15906611405) (lf 15906611405)) (node (lf 2056403) (lf 140753461313646) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 837761899331797032) (lf 2214797335) (lf 2214797335)) (node (lf 1466535) (lf 1117024664419237990) (lf 1466535) (lf 1466535)) (node (lf 15101141145) (lf 84671790792716) (lf 15101141145) (lf 15101141145)) (lf 141304224768221)) (node (node (lf 846764701413228684) (lf 1080987066072563736) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 95509714830349899919687724) (lf 693632411363393550) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510321697) (lf 8117288046444081840142) (lf 6510321697) (lf 6510321697)) (lf 3318163))) (node (node (node (lf 565253) (lf 3244369) (lf 565253) (lf 565253)) (node (lf 828759099802173576) (lf 1080969474959999016) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602264933327044768) (lf 98418102501424) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091565) (lf 8707655924293503942688) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113810124972175) (lf 1026907583170502686) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369121227842879528) (lf 9298023806540972556346) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 184723389923400) (lf 720650712538939400) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712114357) (lf 8781641074365243818044) (lf 16712114357) (lf 16712114357))) (node (node (lf 85231410240267290920763402) (lf 864786795630952494) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 806241099449761800) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 8781370831999322030092) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345131196)) (node (node (lf 4228112399) (lf 8264898035527627112476) (lf 4228112399) (lf 4228112399)) (node (lf 139101174472877) (lf 98415820800014) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789603) (lf 8707655914397899292686) (lf 15369789603) (lf 15369789603)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3211615) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 9150611973642008690728) (lf 1417261) (lf 1417261)) (node (lf 15503909065) (lf 120958292295760) (lf 15503909065) (lf 15503909065)) (node (lf 132507192090855) (lf 8781641058972081029152) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 97317584773261) (lf 711652313672171544) (lf 97317584773261) (lf 97317584773261)) (node (lf 132503030800529) (lf 1080989267780206656) (lf 132503030800529) (lf 132503030800529)) (node (lf 7852499029) (lf 8707655911099364409352) (lf 7852499029) (lf 7852499029)) (node (lf 2039929) (lf 1153052355081388112) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 1144019868133081152) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957909018) (lf 1152996279988445192) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492372788973043740) (lf 7231970430594467725324) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2105473)) (node (node (lf 35736342749209) (lf 9297996768450533867548) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 882803943590625306) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 9445723835731228196878) (lf 1892455) (lf 1892455)) (lf 3277083))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884109) (lf 8265006130714777223212) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490495625) (lf 5903588682303826657288) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011731837104) (lf 130854501072956) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5704687645) (lf 837755302262030364) (lf 5704687645) (lf 5704687645)) (node (lf 1466515) (lf 9298185950421209350228) (lf 1466515) (lf 1466515)) (node (lf 14430150857) (lf 9445723832432693313544) (lf 14430150857) (lf 14430150857)) (lf 17114816731)) (node (node (lf 51131384602653) (lf 1144052853481914492) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 882782497342382092) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976408625308) (lf 8781713105571002810380) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002305)) (node (node (lf 123708011454623) (lf 9372062967922403770396) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222010417) (lf 98417028759584) (lf 35738222010417) (lf 35738222010417)) (node (lf 1621361843396739112) (lf 8117360110635189665818) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 7379472340983537303592) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728441) (lf 14764703795) (lf 141300197728441) (lf 141300197728441)) (node (lf 68726792478765) (lf 9445804907121590779930) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226767) (lf 9297996781644673400884) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 5903651732698609958920) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 8707746005082144538672) (lf 1728691) (lf 1728691))) (node (node (lf 3825410057) (lf 1026913083681701928) (lf 3825410057) (lf 3825410057)) (node (lf 2023615) (lf 135802302988339) (lf 2023615) (lf 2023615)) (node (lf 1008923978503880856) (lf 693631313797922828) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139105067049149)) (node (node (lf 990895282651873420) (lf 1117024659184746520) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187757) (lf 806232303759261710) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313297) (lf 96766553096206) (lf 70925010313297) (lf 70925010313297)) (lf 3424519))) (node (node (node (lf 107761535877253) (lf 3391829) (lf 107761535877253) (lf 107761535877253)) (node (lf 828759099802173576) (lf 8412616109902717845544) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1613893) (lf 1112518862144634928) (lf 1613893) (lf 1613893)) (node (lf 9298240007368016167116) (lf 8707709967489032486944) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 927828394321764486) (lf 131952938606636) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318524526737) (lf 1080989267377553466) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 9445453616455050592264) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 1153029265336959044) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590957989897410068490) (lf 131953476108340) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526441) (lf 882803942382665736) (lf 12953526441) (lf 12953526441)) (node (lf 1126020867820241050) (lf 107761535320076) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 9445872510601273245884)) (node (node (lf 88521357582479) (lf 7084324429206577840156) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905906333) (lf 1062947927880466446) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 8781496933888400261134) (lf 1876069) (lf 1876069)) (lf 3326223))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 59927477723149) (lf 1135039058768003112) (lf 59927477723149) (lf 59927477723149)) (node (lf 126457663258758) (lf 129750358917200) (lf 126457663258758) (lf 126457663258758)) (node (lf 132507191861423) (lf 9445804910420125663264) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 792721505079378060) (lf 837753103238774808) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8855234388183685070992) (lf 1144046259633373248) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916741) (lf 8781496930589865377800) (lf 14295916741) (lf 14295916741)) (lf 17249018041)) (node (node (lf 51129505521691) (lf 131955757809750) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685107355) (lf 1112467182681440268) (lf 12685107355) (lf 12685107355)) (node (lf 121510733455517) (lf 882782498147827724) (lf 121510733455517) (lf 121510733455517)) (lf 70927023808609)) (node (node (lf 53330676293661) (lf 9371810766343270563868) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 990876586591281178) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 7231844337501482516506) (lf 16040911015) (lf 16040911015)) (lf 3178785))) (node (node (node (lf 7379454317793297612932) (lf 3391859) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637904994319) (lf 1080973873275011116) (lf 34637904994319) (lf 34637904994319)) (node (lf 876635) (lf 7231754255613330292744) (lf 876635) (lf 876635)) (node (lf 140753663525040) (lf 129755526299716) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 2080579607) (lf 131951865495580) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675520925874) (lf 1080989269927690336) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950551) (lf 5682236762817187397644) (lf 16711950551) (lf 16711950551)) (lf 9372081034554964132026)) (node (node (lf 51131384569869) (lf 7379400274593406222360) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860077) (lf 98415686582284) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510272543) (lf 6493947546356924235790) (lf 6510272543) (lf 6510272543)) (lf 141304224751809)) (node (node (lf 123705863938193) (lf 8412490003615593103390) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862567457) (lf 990890335050367008) (lf 70922862567457) (lf 70922862567457)) (node (lf 8255283307) (lf 8117414153830718210074) (lf 8255283307) (lf 8255283307)) (lf 3522871)))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 8264925063722461151272) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 16577822828) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399517228) (lf 10738073632) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9961448981879698046982) (lf 3309953) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458745999) (lf 9371810779537410097204) (lf 131404458745999) (lf 131404458745999)) (node (lf 909391) (lf 8117261021547782684680) (lf 909391) (lf 909391)) (node (lf 8121131109) (lf 1071953475720052784) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893321) (lf 864785696119324716) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 806222407751811080) (lf 1515577) (lf 1515577)) (node (lf 1117015867118911640) (lf 9445426597056309575692) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224653533)) (node (node (lf 2214846491) (lf 6862900449926877265948) (lf 2214846491) (lf 2214846491)) (node (lf 139100906021045) (lf 16577052686) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821469) (lf 120955809267726) (lf 17248821469) (lf 17248821469)) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3539287) (lf 2617319431) (lf 2617319431)) (node (lf 15772016813) (lf 1080980470076440616) (lf 15772016813) (lf 15772016813)) (node (lf 11953940559313576148996) (lf 990895284127760444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298226494919463764140) (lf 8707745996286051516448) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724190736521) (lf 131954817695811) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783057) (lf 8265042170506912530496) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134419) (lf 9127460872) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 8781713136357328388164) (lf 991351) (lf 991351))) (node (node (lf 120409073885339) (lf 1008908580776837178) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622825) (lf 135798813491208) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 130851279847436) (lf 51133398294557) (lf 51133398294557)) (lf 115457138711704186634747966)) (node (node (lf 7010483411371519295630) (lf 6862999529118679597084) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401632412) (lf 10335182874) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681093) (lf 8781532962685419290638) (lf 130307497681093) (lf 130307497681093)) (lf 3277077))) (node (node (node (lf 9740205143286557491204) (lf 3178861) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879686285) (lf 9372080988917983051816) (lf 11879686285) (lf 11879686285)) (node (lf 5436416069) (lf 140746078945331) (lf 5436416069) (lf 5436416069)) (node (lf 8855513644349823500462) (lf 120958090969136) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403111059) (lf 963853892805378072) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1080989268317077576) (lf 1466419) (lf 1466419)) (node (lf 16443416773) (lf 8781532959386884407304) (lf 16443416773) (lf 16443416773)) (lf 8389615707)) (node (node (lf 33537051025421) (lf 1135030261064368224) (lf 33537051025421) (lf 33537051025421)) (node (lf 16845889723) (lf 9395658764) (lf 16845889723) (lf 16845889723)) (node (lf 139103322218701) (lf 9445615748240659480588) (lf 139103322218701) (lf 139103322218701)) (lf 70926889590849)) (node (node (lf 10625756967207516225560) (lf 9150593952646429409308) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 1153006175592538138) (lf 12819226783) (lf 12819226783)) (node (lf 6913040425) (lf 103364428267546) (lf 6913040425) (lf 6913040425)) (lf 3326241))) (node (node (node (lf 122891) (lf 3408249) (lf 122891) (lf 122891)) (node (lf 11142328850567594819598) (lf 9150593961442522431532) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925325) (lf 8781280757807751200776) (lf 1925325) (lf 1925325)) (node (lf 2056437) (lf 15838576720) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 774706006990356510) (lf 10671562903) (lf 10671562903)) (node (lf 417815) (lf 1144046261780856928) (lf 417815) (lf 417815)) (node (lf 16711868569) (lf 6936615359831718608908) (lf 16711868569) (lf 16711868569)) (lf 70926889492541)) (node (node (lf 121506840682651) (lf 6862900447727854010392) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311925) (lf 990868891822161932) (lf 68723839311925) (lf 68723839311925)) (node (lf 12913288357932333449294) (lf 8707556835206096961550) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 9482770506747171700928)) (node (node (lf 123708011454609) (lf 8265006123018195828766) (lf 123708011454609) (lf 123708011454609)) (node (lf 96716463925156082222497824) (lf 11812134960) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040960235) (lf 8117450182627737239578) (lf 16040960235) (lf 16040960235)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p42063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210e79b8842a0db0a6c330506b844e018a834c79b0f4b22243d250678dfa2b52832c2eb1db9211e423886d1029418e19b820aa0c31bbc3a4505f8e06187a82ec025044e021c82dcf1505693f060128fc094b7296c523875714bd416678a82b0a0af0a5c18e50558e860a7c330504987aa41240e35053844e24421b1c2eb07b60d8a828c29b1db5251e4a789470eae252a827c59b0a9941361758362a0970a6c3058246a0930c242134dcf8dfe1c0c6e747c98f9203cc44387b8a08f0fcc15850458c1e1a62821c123041141061fa8390a07f182c124503d82e205d46b0503b82b6345a81cc17f1c1940de25b8698a06b1b5c3c0487790ee19f2804c29b0c164022819c02d0b761e32818c54b205f3f8c416486190c222244164fef8f063fbc330502784e229c23ddc489204d1e7644487ba80cb21f43ce806380ca0004031502d821a0822815c2731e313d7e78685bb1ebd409e8138564a0530f8c3a4502789c21364806502581ea1ef643e87bca0471f24443880e907b220441e50218c1a121a80fc60f203b183434c501b83b240663e488870fad405e02380bf0171405614d8fe0a027167c2b5501183c2403e41a87df90061f7a806c4870c0f18243038698a0170fcc0ee5009849a007405e500789e21e02802c03308de1122801c01d049940061a2824a9fff08441264ffd8d021a3439a4ffb8d521cd27f8c17b1fe202527fcc339084d3fde2c6854c9feb0cdc2144ff39f4208227f8c47d028d3fbe13983e705613fb600b814a9fd712141264f1184e63c427f4c4c50a9d1ffe43687fe8f5b200c3d64fe789b6159a7b1c01d017111d623a84711ec51f7643687dc9fcb182c13882489fc722244214fe18c1619827efc0c11f96005405b4fdd8c16121a7edc0bb017a3f6602380da9faf1acc3974fd5808e02fc05b4fd382de15327e8c46509653f3e02380c5016d3f36305824c9f971244060818901293f2601280869f8f1fb44194fc588e63e9a7e1c30f0d2a17627e0c0850f461e9444388890f921e6c098800b00c13efe0c5820a9f7b03247ddc29101713ee604387a3110e1f240ac8f629f6f089c1198a3a9f6b00940304fb386ae05227d8c1f10a3d3ea60a98fa91f151f3e43687ce9f5f198433482709f5b014c22a471d806601da388c7110e3a1a627d5c04d08d6115a7d4c7a3110e1f247b14fa79f3a021a7d2c70304ae05dc30f8ee101113e8e43288489f431044211831c9f3f0bbc17680209f3b3b8430f4f9b8532198278cc025044e3c627ccc22305693e5e3c386550f013e5614d80b88fdb214c3f64f938366051a7c8c835109612b4238854a9eb700b47ad4f8f802e3e36249809a9e0b123c7824f8b80fa00ac0b280849f1306dc0dc831c9f0f16642594f858056022c770861c90cb214c4324f83891a026a79ac6c907ba3cd23a4c6c90e913e061d186eb0e5d3dfe019846f089508de19f82369efb017c3d7c7af110e1e627bdc309060a0722414c82908f13de6408882c9eef00b47bac0871ee712b47b8c7ad100620d27b7c87d0f393db64448860869b0b8c1a646d98d8e0cfc36c4f6b8a5606a40984f69862a10ba7b3c1f908593d960fa842c9ec703740984f619eb2021a408c88910213d7e431843e9ebb3b943d14f5b810a10f47acc7ad1006206244ac84d110e20aa405c80b101a224a3fcc8950ff1325e0b08c969eaf0c540944f5581f612d42734f538d8e1b627a8c12300e53cc63638f309e9f048c1024f4d89aa1a627a5c3d5085d3d26363833f1e613d1e34787309e8b0f8432f4f438d6a0be27a0c1751a313cfe36486e50e8920de447883685ef0ba41d5832f0d6a0bda79ec6b10e610bee17482fa838b0ba419782f68383070418a81c49e7705746864f398f4a3cde44487d88f271e4c4054f339e6604623e2c8810f8921d636386af066a1b623cac79510ea19f279ac6f10e911fc63ca87f106013cce3e28881100d3cc635486d89e5f1b9434c4f2d8d720be2795c12300ed28a617586c90de21a6217ac2e905e90be617482f886970b8c1a547bf90da1efa39bc531028d0bce17482f28e671cdc33f8732944326ac510837114513bbe35887350b9b1a342e245c78d661cd2202c3c9080a16ce1808eef10090876365821d0b661762218c5c70d021732216c431060a10b2794c305062608d2793cad316221d545894f2583123c8e01a80949e430cf411b485b8842103c18e478f8f1e216a431c863102721f44094f1f866e08dc78ec31308513b6601a8ed88fcb0c043f288810fe908e601a848d012d08ce119830704713c6e10f85ab0bb13c660438f17855e3c563d288890fd13c4e05b80b900ea01cc08483df067a3b7a788c227055d3c3e21985bb005210fa3c6c0870f4e1e34409843e9e1b16ec30e4f0b8a9a3c263d48f0790da211a782c605090d3c0e2ff84869e03084434c4eff84ce18ea1a9c353036a051277ec27901453bee30282670c793be610a8230810f01f404340a380fe028a77bc28501713bd603a80731de70cf4118483b8cfa20ec44788769de30bc418087ef1ddf22543f84eed8226076a775c7a31dd3221c3d74ee782360c72772c8870f913b8e3e588890f613b8643288530f553b7e365821b06393b761ee86f106c53b6e25480bc9db312342244ed7961e177c52a4ed584361762769c05508b50c8619083670801) (q (ReplayFast.packedGroup 6 0x168410151ab8b4615aa7dec4a91f7946a604391a79eb210fa8d2c6032347180434c5189891e46228d0c1590109467e35c82faa33b03740ac86d2a33708442e451998cd61c7c31e51978f5a20a28cac6030c0244b28c9d0710d32180c2435191853609328c7c173010946362db843ea317122c24351898c7618fc8c3c71f0ce9461629a83610295460e2508fb8a303098431d517f8a16082a8aec4a122b945f61198912a2f717fc85351798a5e14c482651779f9241a47da51758c0a09841235173824a082a8b8c1b3017945be24585bf0b82110c838856d0c4e121a8b6c5330d3145ae247863722d31c948388486a2cf066c8b2c15921c9458e8348084a2c31e947e4515f82e6133443b515d835202828adc4930062032c8acc267012d17f641085fca2af1e9404551198066446238cc7190d31455638f8636a2a70344019812322314546266843ca29f1134198914d8d760bd28a5c0cf04da08e28a4c7a30115451e3c38785228b1b943a651438172079405e514187ba1bc43a6513f8b56176289ec47b090618ea89dc233121544e605b804f063944de2ff86670c75436625190d888f31f3c23c51358b6e18ea854c22708c60184854843ca26711a476c51318a5644be41487d3026144b626b84df0d3144ae291854a9dcf048477351298b9218fa893c819224b1eb4042410b89d6042a891c03308d6013488c8449088e01d42df8ed509e61162890c3d920993c0609f85330a6a3c04125511f8916170431f86b3089944763d28084a203440488b4863805e218a88dc4bb01c54466235804d00e5445e06e815d0261445637a8362a227040c0838020a223066c407910f9dd20282886c7cf0f660282885c5a10ad544261898230a20f1bf43105105819e097c87e80190125440e86686130a9d440681190cca1ff006c03950fd84be41e287dc20d1f9943e605190f78f6a1fb415750f584e6028a879c44721e31adc2e240a79dc6029a877c04d004143b637e861ea1d713cc22a478b848e092410683450f161f3409a50e9a15210fa873c7b10f96439606e8130a1c7048c03c50e19082152a86fc0cf21b9218e30e886321993c8e2468f22a1bb097c11c50db884a081a86cc03b1df9435e21280d104114356141831ca1a7129c0298273017943462928132a19f006412350cd899a1102865c6ab0b56171208dc11b111143264378648a18f00cc026846b00e900467728525002204c2862c1730111430e1808898802300443cb50c181ba04d285fc5a50cd9410e0689042a17b19f43fe834a883f103420f50bb804a021285cc52b10d142de140831ca16b00ec050505584aa3f22819c4a508a940560648291095202ea7dcc03b01453ea624182469f0b129c0298f949ed7129c02980bc9eb71e947aac02b010d3c4e04380010145227e1388246913b06a4369888f80160282446c5f504f2192a444c22b045a0c72443c4a700a602da440c03b0f463ba4051487d868a21ee254900890f3011c789487780fa3d6a439c0811f5121b603e8f848f1b00b43c6486980563ee242ec4332065215e254905490731b147aa46d381023daa21ec433087911062198440887710cc21d443f886610fa1a7c2e3069d0d2617183488d7f1afc36944e78d8a139a39fc6c10e7d04de0408136825f02040974135810204d2099c081026504c60408130814b01fc05242f185c20bc204fc07f013d029e03f80a6814301fc0504321878e0c82042c07d0109022603e8088811701f4045480d895240523fec80d0ff92086440882086032204180404591020112401c8811071004e40180128fa7200c3e947c190061f023dbc8030f6d1fd644487f4903f215c40f47e390e61f8a40ec87310392166447887690a7223c446484d90a6227a400c8531001209e436889c8f1721f43c545a9910e16a23cbc8870f2d1e264438788904b221c4344823910e213233ec87b0cf9208643c867c8bfb21742fe45a990b216a223cc82508f11fd641184788fe7209c23c4797904211e2180c7f506011e463f98300808b1e5c02240138f22004a3c5c78b00251e263c48012a10310cc23185bb0052420283ac03308913c6e3658f1a9e1f118c78747458d921d123a6c6c90e991d1e36487468e971b243a540e385de038a76ac6cb1da9176636585d89f8712a483a468b8d163f0a859c4c50acd42c606490af80a6129c77b485190da21427dcc07d1f7142b600f8241029542ae2368072a15320443cd4fe78b423f9a853c4a5090d41c62979070a14b08b411581b5036306c418e4fe789123f9a851c5af0041428623d84810acd427e144831c90df214c437509d89b6113284dc73b0c95426625482910cbd3eee2548fbaa12f048c10550958066122426d909388de111a844c0cf0922422220fc41f210d4246375824aa11f01fc3cd87b100be0284086819b0405421e0249086a11b103414782daa117033c24881892113097c04c507d819641f2843c04b063942162fa864aa10716dc3104f258912033c7925081887e41fe431861ca0fb12440c4907b806202523d0c8030f4101ee0bf873680f301e400a807aa0f3182c1438246a0ef1c0c2a6507580a20a7405c5073897214da0ddc1bb063941c629686989dbb3b7480a47f7860220343fb4ffb8f063fec3c247cb91121f2a7ffc60d1ffd41be18e8051052602f279bc54d03c2) (ReplayFast.packedGroup 6 0x2f6a61dc99f2636310461d8b3308c24a9298dcc411cd11dc624284810ee21dec32e412d8d96081420e85310a5e4aa43b7930f0ba641c41748569261a141c329812d17962f6c26d85c3263904b63659071133e15a409684db0b861b2c838856909b63106174931b176f16ec604412d8ad239a426d812d08be30ea4d3c0dd2625267e1748bb7188226760d4815b134e26741b9899e9563056c989412d956227640968a04a63b4c6c2dd8de0a6372c2c55b837315494c6622f85bb15bd4c5e0ad931593d227141b989cca62746d4988cee30da54c3e7e68fff05da41c2986c65b0ca61df23b7c205090a12042aa87770ede1de432e844f0a314c2e9858a550bd62c22985c5ed0bce2932843d08700ed4c2651d8adf0bd22b9a983c08d04e1113e227851ea60b1b3429881090392445418683df1ffe41c2981c52f0a6211f4240829b2526402488a8fe51f9a00647e55009840a4aa480453018bea126c3cb52ff8076443c3d152fd8966187422e85b708954bee0be92c4a5f3066c2728586a5ef223c09852f582c2149409852f38062032c03952f182e6463c977cf090a954bb6416881122a14bae29184990fe94ba67b892ba8adf1094091856ea5cf13c422a456f81a2082a2b4c56908fa15ba909c15124254b1e3d28ee9258e0212972c02d24f14b8e0398075042e4812970cf070aa148860189220a5bf1cec2c252dd831a09a404c52db867a08d27cecf9d011521e6019846b10f14b66381854ea22f149488b52d784ce4b56302824aa5a712a47e752d1908e153a967c7d310954b3621e92cb908e152a964cf7109614b1e00080a0a58b11fc23e83572587052c960c01f0495463e015918ea57f3de421e52bd82c24aee01680848f7310cc01684cd02e602143d187a70f521e5c4098f07220511d6089815101ba03cc3dc8ee91dca11d295cc357029548862499220a56f12a480b464188da01dc27f84548c7318e423f8640a56b194c959c21f0bb14ac610b8230a55f03dc0e881188dcf1b9c37484868e7f0f3c39f41a3853e06e405d410f8346043c0ed52ad8912121a955c4910312159a954c3d120992b9602984a701712b8636e873e95bb013422a84f900e528f61e58402947304ec1b14a3795ba28f451c85db146d2b7657085e90bc62b72570cae50bbe2b82953c499095622542bf52a59e1e42044098473254720bc25752a1893a12bc93180a2a53f17fc31e46e58dca1d227fbc5231fed493603f81a90a564934050529d819e026294dd0710e26159294cc00101094a5e24d84aea52b162c2555293850a182c2548fbd202a121c00e81b3222a3f32948c5a102fe159483284810cc54a3e1f1874ca51b165c255528b8b3e496a944c5f30df218f229dc53b0c354a1e2b3856f0a421be4942c79710be187a941c4850c754a060bf927f8a62159a8e5c027239549f626a84dd234949ee012927982da021293bd25d095949d60c491bca4e714c40a55271824a047418e526fa21e1e62936c1610a4a152a935c1b30405468e320863b0dce468a934c4250415499e21282dca4cb443c41552638f6e20d2930c19d0141497e2cc84aca4bb1e8441a5163804a458a92dc71f0ac949667b880849dc3009430e8ee1010d495e7b88086a26303748985255855e029477487e6a4a712840d280a49ebf10cc7af5251803601da927c5ff0cc149363db8828a3231ae417a50c98c1646423f9d0c90fe5492e2db86f90c7d4926375904ca2b3124c8ac52458186097c92252478f420182922c285012e02e423f9243803a091a920c5ab0d3148fe43287f2a47b13ac22a523b8b12147a91ccfd507be405a91bc58109ca1152806c4a5201948d613c80a4a46711b443cc4a7009a115c43c8454a41700c49054efd89463bf2918c49103060252917c4cd22a2211c895522d824e415a915c81510321efc3d09227a44e03ca914c56b0ace1acc3738698a44f002c02f5225898a10f23a3c0dd23e11bc637883dd0e8d488e0cd90b4a2a300bc8a85221819a487e1368096a43b16cc200521b834a163c8ee52198a6a14cc90bc5bf0b821a6290ad12b23aa1edc4254475807611d2909c0270076472c3cd87990f963ba423a521189b611a4223520f84be026a906c035091a482e066825f012d4826247863aa40f17d430e40c7808e031a8fbc033091641d422385bf232a47dc8965205824e047c18e52038f4a3e2a900c19f10e547fe35885c4a3fb127c3cb509f816e427c05c51fba34e022a8fcc29d053e0c7282bc29320ad427e1ef909ea257163c89551f78a6a121a063c0c71ded47d63cd87a5217547ce2958872a3e3067c8f7c52b026147b62fa886ca3d7167c2b2516382ca458c8e5515f8866457a8f4c29f1fb5479e0278051063906ee0de81baa3cb129c78251e38a4a067409891e1a032076a8efc19b014147768ea81db23b71f743d951d980ae0c728eac4a123a911d60ce84750141475e06e80f2a3ab069405051d381423bac04248cd822623328e8c03b00bd473e01685bb239b469c04251cb8226017a8e4c2470496085c8e3c3d9054147162c68548a37f124c8df51c3848e006404d51c18062032c04a51bf84ce026a8dec493019e09b404c51bb9eb243328dcc7bf0f5116d610885b490d306a443451b78502091a8dac4a1035202928d9c6eb06c546c606291af808e3e562548f94a35b))) (q (ReplayFast.packedGroup 6 0xac4157801d00320f9c1118b910c823e5a495c93b05464c8c42985310a5e02340c581890ab2249a35ec93b05464c8c429848108fa1214298852f011a062c0c480a90ab2053c35e91cd04e6249e7f286d526511af649d82a32646214c23e84850a6214bc046818b031215642ab86bd04e22ac44938fe5048e4ca400c86ab0899249e14a8299209a092c00c844d0d563e5c98681f50846249c49582310bc6242a35ec2a30daa4ca47f28f97084610c417986bca2af20ac2574fef905612c249dc8530daa24ea44ecee51dd2128444e4da78f9e20c24cec7a5105a12ba49dc93b2646214c298852f011a062c0c485590aae1af499393291fca3e5c21182f292774c8c429848108fa1214298852f011a062c0c480a90ab2053c355932726523f94139899d127639a46d58ded1d3a095c8ab493b8a62120423e84850a5e02340c581890152156442986ab264e4c8c9948fe504e626747cb81f50d7216dc2ab814f0a4224ec32a931c927700ac04287a5105a1e8c77287ab10ca3fbc6d38d771b5e095c06e9165026a12643108373096215e449d4fef893a3fbc2575329a0ca4aa43c05327884a19a43c3532390a602342ac85570cca1dcc35c86ab0f0e07d498ec93711c603b44aa4fef88ba147a5e6c5bb08be10fa5d2c665253d214e240847d090a14c4046818b031202a42ab8853113e0a1c9818edd179a092c1278ba4978b408c0984ba58ab2155c0c4814f260609cc5d28cfb0a62269c6874ba58ee609cc2988fef26462e944d38dec974b4c8c296852f0a62148498e8ba5242e21a45e2531d8b6e4c72991c5b70a5a14bc2988ba31b56485c98e8ba49fdf1dcc7f785b70a5a14bc6ce9323173a485a991d31d1b353fbe29893231bc612843328273090a120404487ab0f461e943f68ee9105a3fba991c27322ad3fbe05180391fde12bc32d845d08ad4c7622f9008a2af46d498987b1000a455a981c6cd0d8e1462949d31d01ba38028e6cd07134e346a5e6c853113e0a1c04681890316121476e8bcca01300b48e64edd85da0844838489fa6464c3a429c4850a6214bc046818b031215641759065209a4aa43c183170532199433490710422227a054c29b22864a4c00e82471f9a0bac76e866504e1023629785310902023414d932301524c0c804871f0ee64454429930e81530234514852d0a6210743918263041608142b480c5015206dc99386bb09c20ef4071803704820082993c7230ad2098c14d9323261e0904296853109b6038c01b8020a64b1f3c3d4808aa647121424086cb0d92198a514c29b0a5a14c42428481048e092400e82ed042202e476d81eb222a1c8c1e185690d7641c451486c70f014c6e35d82f8a62f095c72c530b9cc24c261288e6ca60b141c3c34ae1a0e21c6c26e8568912f107439182f90779214e38d86b70ad1027e01d809e8edf0f7c1ed8fcc8dbb1b74570870910a6225a083c4dd20e10236298808d090a1dbc2b4871f0e461c6c88a930526120724188831b020e040c838930f04220a1c010824b0a321ddc983820aa6130c5c1ef930e8edf023429884dd0ede072418b83df07b64c3a3b7c08d09ba1204188831b02121dba202c2a9042610126a9c49d0149350e3b982708edf41c42e98ed2811b1dbc2b484dd0119310624e84ae984f3de42574bdd895e00bc95f4bd3a6164c225d2cdeb01ba4c6a5c8c22719852ac612a82531a691dce242847d0cca18da046c76f040a14c4297841d25521094211820308fa0234332929f04ce170c98782950ee527ce3fc888a933b344467e80dd1a851dce33280d5090a11f431b8569090208c4026877308861c723b9c04d0b9216ac23684568ee300b47b0843c8b871214240812d8d961b2432e408d8ede081420e84250822108c2428481025a1dc42e187730cc609cc14a8569040a14c429792a907ce080c240808d13e6267406a8b6d049e2ac415887e70fda3ba441991b51b3a1264257845d08ca2c84592831c956303745c88c2715622e925c8c48517212e4e01d806096db121423e809b0032092a4cec2f5090a11f48e08b6d133a2e4c127824b0422307c8384b93972646d43d887cb23392e4e9918dae933b341c4ce8d5296db14842428b6d172641c41088bcd84e2092a5c9cb9305621fa43f387a51dd23d548da8b56978f057c0444b93974a21a45b44b6d890a093c125821120e22db412982571a652db6613825516d927ce298848508fa27cc5c8d071188216d2592c05508ad27ce5e38bcd17ba27cc12991c105622d6c506cf5b0fd127ce5928b9317aa267e232803b2541023610285310a5e4aa4101848508fa0bb434a899f049609c483e808d0b8a08c47cf803913e62f4c5c88b2308ca4a824f9c9f308ba03745ce92a1187527ce2248a37176e27cc0d48b1f175e11845d549f393e617b450645c3840a04b43b8876f090a120432f8273052a170c98b531da63a3802991d0591ea942a601490a8a64310cc0b888768f1b10cc3c6531b82b24c6a6a1cab11a854c5e3be86c9040a14c4297841d2552108c24082f51da6114c22d8fa108ba00e498f8e69262e2f4a4cfc99f17b54c7e9508b9ca63b3aa45588dbca6374c4c6d44c4189b610c261dd31302b639a22e1c4850902197c14a87710efa1b242b485310a5e107495484eb09b613bc7d0845705da1a54026824b0b86093c61d8bcb1882) (q (ReplayFast.packedGroup 6 0x5bc80553619e1202229afd2c9231d4d762538833105621bc41185850afe066c27280bd08b609cc2e7864c83d307dc0f48886a6b702f40f680b8a6b3162c9abc49909614d5624c84aea50711f494153538066112a9a8c7030bea3e72946c49b22a23de4946534f875e1cca9a6c4a900a6174c22b534b829e40229a4c49b09614d1e1ab8248a48b117c6138bcc9f53030c1429245012e005400c8fa901714916142847b08fe433c9225345892609bc04c534387e60ad29a0c52502ae04c299fc031091a424a99ec16f0b1e148c83b52e38052118421e5239a02e48e4971533b805a10f291bc52310463ba42c791d5034a00e491b5339891e1214312856ca66f095404353358b7e17048388564a167053c8595333816e082402780511f414cc678d8444a65f05b4892c54d224a212a996cf5d01094cae20982d4a6531c8431c52efa5de0222945c48f2515496e247925a86470c8c35f53278ede071a93bc02524ed476602a91d8a64b1234223527f830649fa991c89d0f454a8e01d849d00be3dbc951531d82e2059471b4ff585963fd2987c15f11394c3601a844ca4ef00ec24e927700bd4c1e93184b08fe300fc3f852ab895a093c92b52a58fba4a4e41884aca5230f540e1830908553dce7b98084a39b182c853504d822607827d7c7a5105a12ca7cbc15325753df602984a708a93d5e0b381e0986f11a42224a7388c212b2536c3391eae10aa534c49d136d299e29885a12555298e0ce812e94c300cc2264a298f4a20b44dbc45f095d26d624e84ac80cb117403249b3835242d2469c1710109227e244844490a712440c480988f3f0f8c3a5476b9b361af62dd8da08c8312440c6809a8b8724dc4a48367128115561c0838706ea2a4208ec11d0a2626cc1b389b68a2704741b5837114c5142606e802b264a04d208ec9b514c20df453440fd83160efa054c0a914e6299c1b38a6c815302a4534837314c502a61b6837f14c1023607e87230e36144c05485590e3e02342978531090a09c4514811d0a123b7418d83170392081c09180d48a2714c42428481050e19a444f90650cc114268e68246823b1c6c391852f0a6212143bc92a90b863b7412540a981fa1c6c39188d30a5e14c424284810152413483283170532198c2e99070815303f438d88d30a26023444f829501521b2c32d8653023a1e12054c08d01fa1c6c44f829b0ab22db41398513220a1c7c127907d0aaa02a446984850a12043424086cd0a2a117422d80390d7a1904031879f0fda0abc61b8c33254a30aa35ecb2125422cfa320c227180103f6289808d0a5e14c423e84810ed6155c7d784f301fa4c6c32093290d7a07ec04a801500323f34986845a8d7b144c3b5855701fa14c42978faf263619049948f9709ba227a320c41d1ef903f63b580a911a6144c24280fd083a1e1c3c086650d92194426e8509a0e210c42da40fd9f5e1dac28980a911a6023429785312652142433286bd0b861adc9878edd0c82214c01b80fc823b04747d045098a2614c42979329264e3f94986808d09021dac279850908a53ebe092808c9efb098c1e140a989b602a43b5c56903123df2054c77311a6023423e871f0e3602a401a844d0b8a1a2410885ab01fa1dac298848509024c3c832866281fb040407e80208ed7049442940a98e361c7c3b9852f0a62121423e848101521dac22640a98e361c7c2978531090a120400c80a90d964734987824720ca3eba8e6c287053209c4826824a8ed7171410885ab01531dac32e865f20ca02a23b5c6690ed609c4331824b053241327bec7730a26023429785310ad24c9c99481f30f0e3e5c3328fe491a7234c34282eb113e0a1c17684850496144c23e848108d2136c9088773002a00d413884570e3e4c32469c6850d2a17244694f219ef212b26a1c4610052017a5d5c02d010d234e34282eb113e0a1c187808d11a6048c7904b1f893a028a51bc08709322672493c03b1efa028a469c08d02463044469892188be119459b48d38a62023428982ed090a0bac1258685113e0a1c35e829b06220c340e48123124200e47cf889704e24c1c0c48207124e15a43bc88d312c524ee5ce892b80762ca2493c5550a124c3451b48978d0a0c0c175818b112d248604682eb0d0a227c35e829b04e6043460889271256248402f879b1022234c21f492ba5422c7a493d2a1175524860148c088a271b1c36a808d068214c42428481023a142c28990710ee6214c7ff90650cc21dd43b98fff090a11f42b485d32521214e14a829906391dce0c587230ad1144e17482eb0a26062c20e87230779144e36a86950d8e3b7424282eb0496023428984ff0a161dcc2e4811d0a620c3444f829b03920a1c42985690e3e1dd43b488d3161a2bdc2bc8a0a91a72edc60e48538ab206246a1477388fa1204223801508a91af638f87728c830a5414c8ee68153092c1438270811b214c298852f011a062c0c48559264624ec1518927011a053c35e893b0152095404487ab0fda214c2ac82730c8102a635e893b05464c8c429847d090a14c4297808d031606242ac855712560a6482680a904e24c2c1258019089a1ae43558f9703ea248446980ed1239190615883e70daa3e5a054c08d0316120423e84850a6214bc0c480a9125609cc49d82a326461af4949814f25761eac3f68299209a1564138930b0496) (ReplayFast.packedGroup 6 0x5224a1880b8a91303245f080c9050a18149a38249290e52242db948ca9130b8431d8639091e522ca44548f82d605b461e548d981e2c9c5f08bbf08c2054c804548b82da054c5eb519b8c0a466c1255489874a0e7c4e2509b893e426aa18c47b2861521ea3680c71735521639d8968818f129c0635483887e511e7bc9294a8631814142863d04920e6c16c54278b6e1be431c53ed88e6511a08dc0d102354d4612b9350880b0c94202524d89424932780c4851e0144060179100a3c7055c8f1401181020042789cf3f27d91a7624e8f128aab073c34e43298ebe0ca2289c5550a2521a629588688a1305642844add88da2b727d2c07d1f494c5e013943091a700bc4694475804e11d25e3c257178d4c2612a93168b530954984408d8b46023221ac4350b51433601790cca84b0994a13536b8926509204ac0c101294c96067936a8ee7168c3b952dd89224b720d1c4a9034541fe83f843ea63700d4992530d891a4c322dac60d0b690cce199931aa903120c31e547f9ef23102a36c02d28e251b413286050e56123c31f85b7181e1274a3d547d9dc604da4b7c96d129e1d7c4b7547b88be51e6a3984ae9fe3123c7f8547781a2106416e54758a62429aa39cf79087d51b6a38848f180651b40168c0f177e117c298917b18424a5c41687a511a551c6a1c8c16a8df054c0af8be8a8db0564a35d323257551a612785b70c7d519e298817f0ad54f5e469817104a24f5aa32c1b51f65518e0bf853128c313142d08566a04b00b417382e1204a4aeaa2fc3d305415176395922ea8b71814395863ea8b31274922545788be10fca2acf79252d514e247872b28a3181431e544f88be4a5aa26c5230b01512e3228584a8930d5c9608144a88f148c2c5864526b2511644a8584a8570944a155443850e4d1a7a2cf450cb951062d58ed4a87f09cc9a3543d8a5604daa1cc02d05ce0b848c784cd287146ee01691bb231d50ee2cb84b0a87305cc812d0250f4d42ce99d90b3257521de2198876a86f09547aa543588c212baa19c5990a953e0e01a8f82a8630b9c170942f822603c2a15c2e305c205aca15542d8a5e485aa15c3f30719497e976925ea45f14c40c2856c9dcf05a4917435382fa0d4a08dcee700e6046c03a4ee780960124773888900f150a612e835105060912a13c60506a20922a12c26f012d508e2c794218a464bc2a0fc84b0f5a463aa0ecf592189506e9028076a8334e947b893c09ea3011c0628f509b4f50146d38746a82f037413c9312a82b00c412f80cd0125504e0a38481016d504661391508fe7127c3f9540f9dd626ca847c03b211d50362a98486a52b126494a52098c0a4822445c03b23a91e56291854c8e131e544458708a817095442e524788c6089c9238f0e8e8f05443a3498b81de262a7c8c59908c200a426681130f8305a47c887a10f82489a8ebc15123ad50262328952a80f14c40bf8fe6a80b164c259540384ce08e2a00c5230a9d4a4e2a584991e0e4a4a9ffc605048d4ff62509236a12700cc8495211891248429fdc8190f4241aa93fc49124fd44560a19114a7f300d426d9324a6fb0694250858f0a464df29fbc49d24bd4fd625080a0a7e7060c7c78736a48f491c40c51fd8a4647f28eec1a523b94fc60b9817119a94fbe2e4848b0b894fb63a58f3507ae0efa799c6e10e11202e08481c88d3b03dc1938f3314790ca6194869d06da1b84201880b0e0d4fae3c98402a7d31ad417a43238d420c8a9f3c3e10e954bfe97f90ba8c97128c32553e5a4c646d29f1c7110f014f862db84c508814f7e391856aa3eb009401d91f500c14f761988f2c860301040218300a7b70f5421553d9866a1abc17a53d787261ffe3ff87a8a7ab19ac390863ca7a73dbc02e51b9a372022a7f8c72b0c7902560d9817b1fe2025400d847b016d4f4615a8f1501114f3e10f82a0a79b1aac36c537da6fa16029e5c7b710a94f2610d8230a78f0eb421653c59f8e0ac29e1c3f50e021d9a9e0c16d01114ade14d92b6a77f0abc19282b09d533aa41288d5aa77b098c32053bb8306026a9dcc25102ee02229b9c49d0076089c9b952b98a624ae29d1c71b27454ede22d84ef08ad4ed639486989f6714c40c28fb28fe300f43f853b380a600829d8c4eb0bae0c7287bd0d904f243da8abcee922ad26ce25089b2a75f12749d353ad84c602629d5c52b0b2216029d4cee910564e9e23284aea74b16642584eed82d23bb29d1c70f0d314e862538053110e11540cd84e50b014e7e19982f2a73b12cc9cdc82f1ede4e660898062a72b12649ca84b0a72f480c2595395905a1e943e58085000a47c29c9c60b0cc54e4624c938f8b264e3690184b0a6bb014c419935d10de11dc323464b8c96028a871c0d121c54e2e1ae8244a713139422d53878522030c572538588fe092a817d02f0a993ea612f8fa8834301040d080a0a4df49bc02f538380760094257882d105620bc3d28ee91ede42ec050805f029e066c0868204a407480c416464b8f6a21bc3255381803a087422b537f809a115a9bec8550f6e02829bdc24526f3007c0a5536da6da20b29bbc10d0b1208229bac46524bb127401d84af24ba01829b9c4651f6b12bc92e8fb4a6e311ec04b536f84f23c5c044536d8f4a463a7dfc4191f7d4dae0c3826901254da6248818320f54d9e19882f2a6cb098c0c38092a6c7)))) (q (q (ReplayFast.packedGroup 6 0x3f6e7ed8e17894e385a82fc25320bd3f6e7ed94a988be3042942c5f52509470e248818d04c6470aa30d4610b3e1c3c38d8f4d24fd4eee24893ba853b0a7c14e9204a94b0ff42ca81dca1c3148c2c78169099a4382a51c0810a4a4e94a50d3011055520624881830a6215b2a3dc5f528e547a60939205037647a23e4c1130e8e054406e87c8a8eb067c2958580a8e7020429584790e8d3fb6131835703024b145b68fed013551be0b4946ea8e31cec56b546f899a44aaa36c18328c714c40a454618922060ca2dc59f020d1ffe04087fea8730d5c1df542b830a15a27edc4a708be3f6ca0ec463197d3f6e22f8fdaa4730d5c0e14141828200827edc45d247234e20a0c29b1f9a3f6c0a0876f03854d5e0cd8f6aa473011c05f8031247129e653e84ed14f14b2e1fe82b4908705bc2c7933d1086402a92bc49128e946e608385670e5241c2083c56b020e15a28c9c16b03b9461e2cd918187ee07728b6c7471c1937660ac816502e63762890cf090115427e0b58c16a04b10641e14edd88fa121431e4e578192014c44381b7213d385e36586cd00a6116a626c1b3029130f661e815f02ee384261ecdfb02c23aba612c48f0c724ce431f4c1782e605c471a4c039c7205dc7274bfb899a4b2c8a84bf58b22385a5f6c0c9051a06e405a4be9a2a2408c88b4be784d61cac31c4be1a83a45425efc02d1793495c2574bc38c0a46025dfc5911cad2ee6365845a976309ac7f84bad891e464a5d3c16d22552e862478637090a15925cdc47b29012e3e24d84aa968351cca024b1789321ffe29587968cf7044c8e5800b01e10e4e302828504910b9e3028285268d0b9617482eb07810b8617782eb029503d671081611ba9011607a82e5008a093c01680870f5620041738c030df20b8c17094a085cf0114127802d010e0b9c3d18ee528e2123c17183930ffe19eca558bbe8cf705fc33d47ff82e2300a172c04501ea51c43ff826105c91ffe02280f50ffe01141308be68fff098461647058c0a18da1c9c045049e00b404387ab10020e4a097c19b0e72161207ac265008b2e6ca36804517421c145d38251025e0b9c171802d010e1e8c77294391762123c07a94a9171d03d6a1c8bb11742094407a4705a8da01145d6804528da50e45d8872b091e126401686050c7e16dca3d467b8a62442a097cb9b28da01145d08b950cf62e9ca1c812f176119ee01687fe825f123ca3680450e5619ec0978b8e8cf748bc2628c4c81eb0b9c170802d28c605c48dc80f48727300ca158be0871f14d48b642ff893251ea022c045181e117c01682fd8b6e04d621f8813105e4d52022cb9b005a2fd45a0848f008a0b9417e8e6904a2021c3d58801026a0e3a17ecb9b17ea2d0402282e5091e00b417e82ff04a2021c3d58801071f529412882e305c21be438f8393071e057c1fa8bde85ff123c58b82ff0f4a20b4302863f0e3e1c9473886791e0a125c2c884b08cf314bc76e838d8496448412342ff979200b48d042fd97362d0460b8531091e1814782863f0952461a172c48f05ce0b8c0168c25026a2f0c0af94ac826b05fc298817128c24092022cb4117ea2e6c0168045185a39a43ff8bec808b14e45cd946d05fe0b9c33d82fd0cf20b8c17282e10c2200b4219807d17ce2fec5f48251010e1eac3d187a510023b943c4882d28562ee4a378135071a0e4c23883f50e0a12bc448846100892fa65f4812f17912fee5cd8be705c60b840168531187a094404387ab100250ac0b89025071a13141fa928b17f530f65f48f8b02ca40943d284c5105a528c9458e7097cf00b46128be702d630d69eb808497af164c9ab4b41a8b62fd45cd8c3528720b9c171802d187a094404387a31dca2d045eb94a982be52aa5a0c02d086601f417282e7187a094404387a30f1200e43d5880105c60b840d9817107261be4a488fcf017a40ac5a0549f8f4a319aa2dcb9b293e2fd6a2d8bf49ef310f47bc84b297eb2fd4a54943905ce0b8c0168bd702b252b604287a31dca52ae2958134a95305f40d994498c0a5122a53c01f028930d6a1c8c3497eb2fd4a2dc48f28b55296302863e989b05948124bf5982e2fd46264c6988fa121431f4bf5a8722fd2633c82d26b12fd66338bf4825f067c0974c67805a059404287a5105a528c6348665289e319aa51c59d26ad4f5e2c984992591305e5cd86390df2305c904943927ad527ea1c949ea7af0b8c170802d187a4f5c61a54a182e20e4aa4fc02d187a30d45fa87ff84a250ac3ff8086982f50e431c872b182d3136a1c8c4ca93b513ca4dc82d29331e9446950af8b6e05c48044b9ba15e51b45cd54978b1252569648084a92713a434c412f85ce0b8c0168153265a04baa48c47b090618faa47c67f0d1a172289ccf892271523619b8edea917040c261548789aa15b2a18c6cd02120c72857d0af2862199c01680c917c2059404287a5105a3084a278c0ea86318141428247041e521ca18948985ae0b6419b8234a86303245f094310c0a0a141238211003a0924170843729160b54a4685c90cfe1ac435c863d08f6123ca44548d85c218ec31c847b091e1bac17b9488a9170324a188605050a091c1078211003a0924a4382e1086e020c11a833129161724358863d091e0664a4789c4a9170b8431d863908f6123c3759489817a523c51c89c4a86318141428247003a) (q (ReplayFast.packedGroup 6 0xd949f5429d805a382c2dd815923f5019e94380671c3d09060dd8f6a80cf043c9438067005a39fc12a93370f5621942dd92071d0105060a9932d23e1019e08784a708da011c22a84e909d6115c70b9287005a020c21b934d0bae54a4086812709fe13e414e8255266e1e8c3d48ee50fba10c470482711f2a019c7cf8141063a47a4120887b033654ac1f183d527c645b2704c46d094e011c22b85d70b76385c49280672a5e3e7c8f4429d88da129c02384570bae385c0418c55053a47a47b58e09033647caa94d50503364a1c253846d008e043ca92802d266e1e9c40985bb088213143d487dd0f463b9422b85d71c2e020c0b291bb294a54bc14d952900320bb403b81bb067e147c741859f1cf954a63059528aa5f1d1c6f155299f9a54a4123552d87fa0782a95c59507fa077aa94c35704e114a62fd85290f2d549e298814ca3e3054c8f855259cfe4a1e22f92868ae317d403e80870f561e8c3d2886f260220b432385710961547e35885ca9e2f3c5c99b50e589364392943c10f250e3984a65c02d2995542e24d912ea993173c3245287821e502c9435413831615a2943c10f250e504c6618e8b252e20b4408933b005a1e94042882f1ede2e44a6454139986089ca09824f26160a6c3058f6b268e09240cd8de7068a126429584af1f6a20b400587cb026d53260758062a82712645ef5287a50e03142368ae50536542a943c10f250e00b4a09802d0b762d0470c54139c5e059492c9404a50f043ca05810f093212bc41687a51f16388a897c02d24893f2e90192969453167425947f385d60bb47e643b39452021a087c10f2a3e02541d98de3225e043c7e5951f0766549422e80c10866014c253845715ca173c1398e810bea020429587f2a2031494880512f821e44bca8f4095a82602523ffc49f0ffd489643292069f97043ca8f80c1110e043c1d98fcb0366378a7e5c19b17d2547c7e58023021e549406083b3299239f42d08853049e06242488e81010210cc2fa849f0ffe4a1c4079224a9930054087950d2a3d3f2e087951f076653247e58e7caa4b0ecc73f552382fa12140a4552182221fdaa8fcd390767117c1d952cfaa2a4b3c88b50e58bea19227efcfa30c410ece08783b321ca3f7aa8ecf0710624a52872d4df21c9546e2c59151108e5452a8cc4e52a2f066ca2650e5aa2e0054a098499095e20b43e5881125c6131487291511d0943960608853092216840c490a104c6159c05b8521033639b46f3815b21c9504e00a8017018206cc0bd9412aa2f1264257882d102245447e58e84aa2b1494266815d0a953fce2d28ff2aa27203c8a84fdf821e3f7c1d955118b7610c44b14fdfa25e544ca8884991fbd544e6619511806211b47a8512f81823e127efd5112a26008c00a80170182214c24885a1031253e41278fdf090242842b584c50df210f440b88650c3e17d46624fdf8182214c131849108663f7c05c819b047e121c2908cc50bea326465d808102b644baa89cfcb2a233f6c660550f8b7653ce12994f2aa1b03047ca550b8ce2254aa84c7f510d5541e2cb84b2aa0b0a6c7b555038e06058c2a643b38766537c69e5501a4e23e8410254ff849e187aa7ed0651fc953ee7ed8c7aa9f306cc03d43b3876631f4a7bc02f299553d61e1823d077952ce8d88670876734f42dd84370862043c06291b107654fee363851c9fb7162c7bc410f9fb652cc08793fb1cb953ce3818620a9e33fb46f654ef8bea3d7aa76c3f51c9553ae37c8568a9d34064a5d501b833e406c3a353fba7f6387aa73c16701e54fee65f93fb1cfd21f60cd887ca45700a40899151099a05a491554d587ae1d2a087d4b31fb6043ca6a54e59fda37caa70c49b24bd043ea7094df021d538e4168f86821f043c65c52e1a2a213340b492e1102953860878e60a98f175c22d410f821e531ca6fc0292997126492254c7a98e388a097c4a90536203409780bca7f7044c9fd8f0ea98f043ca2ad4c728094d0e129934296571394a3a4b2783aa26c23f2c70115a9043e0878ca684ff51548a842138102532a087ccc3280a00bc4168833106a3db43e588110fda21343ef843d22a21314660810f198a17d41098cbb04a6187c37f8cc70e8e167c93f8c988427537c37c87230b26331c0d3c3fd0e761d9a087cb2716560274321829b0c16470c65d825307e6059c9a190470426164c0d3810f03c209fc08a87e4a9bf124491794dd8e8e3262a6dc02f1ebd5366129870329af17d430f40e781ce1e22a6acd3d296631c4a6a94d11a7d5356a5980db1f09534e0149244a9a300a424d9244962f020458b54cd893652e2a63c82f1ede044c835539389521b24365829b272552cea6694c72965533e39c8662a96752cc69c54cda96639faa65c525260153260cd8be8a98f4adc05f94c6a2630204898512f81ba44baa63c437086219c42dd8962a98b037c01043b38ce2258a179c33107660bcaa61c5bb0c413de601784cd1ef13f1e2578fc7055d53060239050834f0fac0d381dd01d6077a50fc2ab054e287aa5fc7390efd52f607f831ca08f094c82354bb833e52c2a5cc02f248952de017843ea96b059c80554b3808e52cc05f80311f3e48caa59cd3d1a423f6c2dd94b2a1a7066c86954b3805e2d02a58c155201552be14f8f6aa95b20ac5eb54aba9563dac1ea83e30f0152ae1f083d30f01) (ReplayFast.packedGroup 6 0x17aa9ec4611cd23a04230802d0bea2e3c741553b961a01bc30884370cda10c42dd8a82aa7303440438ce7244b48943d5553788c6017a586c05f08c6117c127845d161a54dc65f4b0d84ae017c22f8e690832118c2dd824f00de10dc308866d08623a047418cbf01a20b64141873b0e962c32a9bd07902460344a9ac04d003201caa99cf070a9d11e603e852b08f24672a97c04d08b1528638b872920e21a6426a84e92142130c00d8454a83b0e7c12550fb8b42048c0688fbe8f1b274c3af89e68f1317d430d405f80de1e3402f885c81cb05c4734405fa60a095c02f84191cd1017e98282571cd2017c98285bb049e4024072860b02b2510c6f140e58c2210dc21886110cda258a02fc02d260a16ec21f88190f42203c12b824f0c2201f421980d1201239a465f817302b200ec8e88e7d1bc6039402f83570f120b0487d866ca4df00ec93745498a46152202fc5a100bd1e366ce8611086e1daca0e8611086e1daca50878c9b0714246c154a18c2210dc3b5824f005a10fc409882f20124a5c0ac8da31aea182ca21541d8f1a46a612b8d98a16f528494b50978b42504a842c2e905d60ee283fc49d1882498c0524f5f88ee1522646c6ff12cd2ece2fa8b8f8dfe05c47ce481782e2022a2a0cfc920d2474229dc27305a5145e2db91a880df10942a080d100de145c12b85bb08be39a42d281230416435c7df817d033639f48808de28a2f01bc2a0853b08ba0344212802d0b76117c2d281230416435c0a7808b0f4e204c091802d0882131428b80d100f208b41158547982250c443481b51bc514ee037845f1b390a7636386c90f0901be2a080d1005a01f4219806f0cd214ec14e824f04ae4c142dd8e811cd210fc2fa8817101e219430d86f90a8e47f473e45478b463efc0c58bb30ee50a76212802d260a16ec21f907f102e20642fa88650f5a188404586f9029e05c4734825d077e0d5c14e453b80de19a42a080d10c2200b403e843708661dac21f8817101e204c432882f0a8e093c12b8da31b3a36642fa853b171e186c6cf85890df23efc0c5856917670ccc8124547805a184421b876b087e204c41788190f5a01bc334854101a2109483f808b08e617d40a78dc70956162484b4121893a2f22037c54101a21094016806f10ba093c16e82d9044609cc98285bb087e0a1c40b8e8110ca21bc3c785f50946421430d85f10e721be4367877e80df150406884250c2200b421b876b087e205c40988650f1e20bc037824f05ba0b646ce8223050e368c5c785892a6501be0168611086e1dac21f88190f5a15040688425011601bc09085a317c2370a090c14f04162f840b88dc31cd21c8ca97406f805a184421b876b087e20643d6808b029e204c417881710ca10c42a080d1084a3d7c3108adf08e61be425585890a8e082c103809f0f0601bc090952f07c62ecc16d4541a16e3234a0e8540a22349c428f45418b7654d43348cbf005a10fc40c87ad102e2194407807d086600ec7e49009049e095c74091110bea128c73e87970a82186aa9accbf005a16ec21f88190f421eb44078ee9084a00ec7e48061049e088c16a827323054ec625287870f061b5c3a191d908aa4ec422b409faa6a082a02fc5bb005a10fc40c87a1101e3ba401d805f239e0184086814f0446081404f82d4aa5f54bc2b44c8da16e32348af90b7191a217412b824f084a473c7348dc3029e1c8c1df835726ad54d607f8206aa6717d42f8861b0d9e1be43c355318bea4202646c463191954be2858786a16f00b4a2c90b6a60b00b4a2c491d86fe247285bc611005a10dc22f876b087e204c41790b70c2210dc3b5843108be1094334952b0b461e3412b8d9915be1dcc3919304aa57117c8af8d9eaa5304442025525898a1dca29dc5f5171e14ec980548b871e0532a15c4c5257f4afc257535182ee4d429f5d28f040944462d184251cd23a040c587230ee6409425184c5066610f48888204a21f066c887535782b235f204fc19b04e6027a881c19b040942de94b8da2a1671e9440890b2976b0424a454bb397662ed485b5029a14e1984297902890c700b40b984cd10c6440c862532d8aca3d3626e8f4ca5b3054c0cf94a4a20711dc3d48f070f4e204c881504f8dfa413a361c6c10d86191a943c531030a15aa8f9c4cd19d941161268fff208947a67b890baa35f054c92c514989362f223ffc1590ffe4522815c16d0f2b163c3ca4f0d8e4650aa10dc29b26ad043e0af81531c6d019e94380671cb903c62d2878280cf5494087802d266e1e9c409928700ce03c4787821a98a705fca3147ef899a148c96c42f1883a05f4102421b805a4cdc3d5886504aa129c029821b05360fac67340f180ce4a1c087802d0106036c0788255266e1eac43282f107d717d478642f1821e00b494380670106036c07893370f4e204c78780531f2a339a078cce51c8e315c6298887033600b408981651f161e9c3d48f6f0f7a1f740ec83f907e60fac81582ab00ba002c3f880f301e21fbc26882f0a05740ac572516d82fe14c46264e0982e61bf47ce46a1875e0812073c0e700bd086e05e819b036642e464e4067821e4a1c03380c508da221c73f82550372048c03c84a7008e115c10d81cb010610dc2188231063e0cfc19b8331235e19c476a868d0e9a16ec5868b09159e2a945418759079a1a8435f8271110a))) (q (q (ReplayFast.packedGroup 6 0x573468b828905823c6c0dd86d717a557c62538fad09ca163c24f8fca931b413c2008053094e044c32184691f5a115caf888871ed6573416082bf1e362f4c27f84f7131a263aaf8cf8b0f521f740b281130336076c2c78e7ca09f413c69c55ef8ad613b42b654cd8b621762827c401018e190c308811302ca3e2c3d487dd00a6129c26d8469113e3eb422b8f1b0b561714275913f1ed61aac183819b025248ec0ed4fcb83b6513441187d69323148c24f85f50e76413c3238825108126364c681d3130120162c78ec88803031caf78401299a4e4463b47f188be552227ec4651f951006af895ef09360a8cafa8053094e17d424d8465252e20b44178f6f2396003c00487f50226018c11488350fbe20cc4378b6f16e6164c0ef85cf0bc6115c22d84fb09fa13d44c841df8b26044c24d85f521ca191c1e7857b0e761fc40ed81df100a059c20055f59f1657ce3d2882d274d57c6a6895ef818e39cc65f8d392bdb118caa455eb850a57a612e937aaa2b13a4a8a41bb83760c7414680bcabcf216c8a355e5804a4522109c2131055578e0a98dfeabc312042b64827904e20c2aefd2eb105a4a5283cd20710ca41e2210c4210f0d5776262931aaa2b0384a8a55db82ca4aeaacbd5970f4d574633595d0abb31be42a855d78b3e1c7c2478ba124fa18daac4c48f2b1157564168a72aba7136c2cf866b0e3e4a2c5d0942d8a5a50b2ae8c71f0c71433e222844b08fe433aae7c28504ba0d5c12255cd817a0aec05b559b833e1d1c295959aab9718148c5538ba71615a27b1c357268e09142418f62ab9316649af521f8926487a173c26b05cd571e4b4879f120d571637e8788ab8709749a355c18e0615429bdc531030a4dea861c6b505f50fc61f890c29ea300cc2378f50ab7f11749d055bd9f5234baad9d5b30e8d56ee84a8e86ab7300cc7cf55b7836602dc240814c872709841c951afa35e2f5aadac19b217156cea3a95b18fa62152ad7c59d096156b64169296ab5700cc23795aaa333120c23d9198ab57481403955a98d1e1cbaad3c2571ccd56960158d36ab472184903453d8a7a10eaad0cfa91a7d567e5ad8b59063956761429174ab371f2c4278584ab3311dc2c2559790261102acad3dd07754e7e9cf80789a1b34340b38d12ab2718f431c86010b9137de0ac8df681eb05b407a55418366550286bc1230b4a435a7a3c6831e8d56462d08afeab1f1cac247958e984b00b43d28811010a10fc21e814f1849563e91785012b1156362cf871f0f05562e084845aa76b1b2c9da55898e564a1a9dac68b24091c5e38b93b4aae309741235563a592021a9c5c531031d363eab88d8f02d636d264bcc9702da054c64f508595ce2b8c2f18a3a9bf305c40ac8c9a821f043c6fc816b1bb5307e8428c1f2a9239fc0168120983f55240169085183e4e2c0b295491c45545626a84c2983f42140168c1f010a1e9441695492a29307e60f81712a9239b48af954921f63a12842d5491b41307eaa48da1183e330c01d91631c45307eaa48c1f1cda42144694c1faa9200b460f938b810a42163d2882d2a29307e20c9549049e053c8428c1f22be0564742901d1bcd3ab6141938a911f067444793409c6f38dc0b581771c9938de71b816d1d5954566208e7ea6ef4becab1863a8f7f454440a8f070f7e13345f480dd2a2a066c9bb80f2ab0f10fc21e8c258b6e1314612558582ca05c4655554b805a552aac1c27304460b5a9bdc35726f556060cd8fb2aaff03ac21e501d8a62062c1ab80fd02961c5c394801f01c2407412555638c0a558aabec16111394246848838caaf709acaa942d785aa07fc16b55798b161644677557784c218f2abac26b0c721c9c8d155738b6e5572ab8c16d02ee3622890c02d02ee4484ab7c7011fed55b60cf8d7caad7098416e532984d64ca2ab4c4850ad9559e107824caacb12849375551825a5542ab1c3570c7a1c9c8cd55618b6e2f0aaafc2832849552eaa58bc2aabb123c5e1555b8e56123c31f4c97992e32c2aacc27304460b52aabcee91f71555639d8a58a5bf128c29581a925bd554e3958c24aaa30c7414582db07ae1982145c28b2aa1552642e802d0b7610fc40c87ad1f16017caa48e1eaaa30a3c18e554fa2be39f295cc18525714de61ab9347048a12149bc554d868a26d61438fcc8a83021c3d2882d0f463ba424e8541216a07444da4fe1850e3f82aa5d18d1059552612b824f00be00b42dd8e1b2012515c712860b288605646ea5547850a3daa8c6c8112319474624e882d105620bc3d28ee91ede42ec85a81cd23a1551607f812892bb1ce44a387590eb62572aa1c5a109c555060be8200aa7f0bac176824caa7b05dc0af8e06aa770a440648ae4aa6f0a1416c4f439e8619b283cc833252d017e858805e9eb316442554f439f7a007483c4b0da18a3d648664863877e3d0c1dc454789421e5a037c6fd29ad017ea9e95372a7608b411580d12a7e16ec3088437086201bc586805f0a8e0b0c1668a828a8f048c2dd845d1b3a129402684550a8e218c10485a11cf954f602f845d2a6e438ca9dd53f197d54e62e985b4a7d3097483c406faa7e3a04a9d825d2a7e39a4037805f161a54f422e8611005a10dc2fa85bb2a725504091866d086201e430e82c3045a219c56787ad01160df41c28aa527d22c2aaa0c5f51cd22e3c674553f88be) (ReplayFast.packedGroup 6 0x11c4966492f84ca243e17682eb25a902ae4b980aa921b09e47e68c228157243413180aa921b2434055c1bf054602ac5c0490d837e24bc59482a3061a0c0c213830f045e093c602822705d60ba4486890f06ce2852497c1bf05460364055ca21037e0a8c0558067181102ae0df82a3125e25d413180ab008e2e06187830d05da0bac122824b0c160a825b5c2eb05d22d1e49a893d06e62532497c1bf17c60a8c1868303084e2d1c6028973037e182c15180ab047e308c0df83f305462dac06c892f04f22e725b5c05312e902ae4ba82ed05d608e412280ab01b12d1e51081bf17c6301417682eb049a09cc4ba8039183a411c3f38ee900a62c7c5ce4a2185da0bac96b4a1585d60ba450a8a21011e24425a1c5c51db1237e1bf836d15290c8623b854e837f2ff41908be311be06fa599c45f183d25d601a8f9e837f06fc5ce492b8b324d222a0c02508ca2f220dfc1bf0a823e2a46dc82d258e20aa2a0c541037e054c9914541978224ac0df849d061a0c4446d8f8b0f461e94774882d166625d42a081c716464e945a14541804a11942a04b3391162d1a4bac24f093a095c599818512ea57245a14975893a0bb4175897496670bb41758b3312eb3ee41398244925706fc49587a31782236c0a78085004643ba495cee9125647540008975164657ec5e7945917b52c8e17582ef2a4d25d61868311038d24ae77491d5037e00e4000892b18ca05b404295b90f5231244b8cf0728dd24ae01c95b9037e127449595c9188d24ae24e807f1832148c3dc41bf96c225cc4b8849d037e24ac77482ed05d60bbc05080a3033609cc7f5814c837f06fc5b0897516d625c4774849d05da0bac591803b014609cc0c9826904892dae46d8bd916462dac7c88bce96d72f645ed86910d0a0bac1748f231f0609a4164873517961c0c0b789cf13920d9c4ea497192ea1e64415897f12e22d0c4dac03b130311948e5497f92e62d824bec2391e4609a40c9497596c206fcb00849112ea1e644be920b164525f6b00803b0226472c6a1845d27f22f3a4bad601093a3ba40d2897492f712449054975a16a25cc59141bf837e067424e80dd18324d043e78831274925ce01890ee92e312749d248cf90564e920dfc30d062204ac0df8b61092225cc0ce897124160c0c188812912ea233a4b8c151033a0c0c18880cd0252033417582e912e2023c4c08b29022625fc4bd836f12f9260606682ed05d62ccc1228113058226024b8c97112eb044c594497385da0bac17492dd031a09a41dc82bf04892396415934891c30bb417589b491bf20dc5fe48dd834a2d4a46dc30d06220bac1778885838e051241bc2ed05d6098496a46a784e63f32190c32117c519ee247917a86432ff418683110642070c353867b061a0c440e185930932031c17682ef110a236c41b80530046008246dc19f11ae2df4348830d110e077c7b58291057e1d345c281bb1702236cac68b8a91b71cec50948d782a64f5c85d4885818e2d64591816510ff11941914837a35e2c6a33dc523061a0c440e180c70cf62c8c0cf88730d4e2c6a33dc311061a070c33d86a78186221a33dc0c706220c0c09485390b260bac17481910cf61f6441694051dda067c5ac8dd910fe044c5e581e112e60d9c4ba467b861e0c3418183110f4a1f2c7c587472b3d0c862c98bfd0d4e0c844429295105a20bc41a87a51fc61e747b787df1f16235c7d48169004e044c776867b0f2a07840cd837f0df220dc5b548d7818e1a543428b1b1dce05a40618b37225608e401a848d098a09b42e2844c91ab0a4425485ff0cce197a442cfa9018e1e4c22e86a70b26126417582ef02da21fc0cc814503360bb41778f7d00a61394010944d00464474427487f82da11742c984991f161e8c3d488231e0e1e5437c8f7d2a3220de17582e9110e3dac15b82bf07751a9e06382eb05de14c4170814d029e060c0cd86a7106e053c0158c34906f031c3c9c46516351a9e2c9849906462c6c08981db0fba20c4a02432380563dca190cbfd018e581461f8b7d0186236c5a1859309320c0c18882eb05d2044c09488e111aa235c2d3874f0a02143427a88dd11ca237c07786a7096a0c8c43f8885106e1e4c26983212023404453948db96860c0c18881290226236a61fc0c71686164c24c82ed004a12b441687a5010a05acae78c3eac0b031c2328b42a1df0bb417790eeac073e2c7b89404ac03060c17055ff808e56e2afec9d506e6272aafdc04d2b7123be17582e911de23b41b388f0abf309bc7c642e18a620b82172c18d0e5609bc17255f7811e06628d1c48f23461c9431c55f5a22a3daaaf8c52319a90026004800f260157062309548a09f16dc7d6c4c5089526460b795c0913f0adc7b544018336077e20088868377077c0dd9391018e31c2200c2c11ed5077e20081bb09fa044c02984a7018e0a8c23484570b9e227c2c99349132220cc415882f106a05a44378f6f0fbe2dfc5bd84652396018c004800f0452077c980489f80a6129c23484570b9e3eb427586110c86122426d889f227e3c6c2d585c5060e0c4c7b586ab0d6204a40e1851f0a6216242b6814f13234d2441988350fbe21bc0ed90d321c906ee0dd80c7197d263623493812b9d06ee089904f131a35840b4840116ee014c2538e170c8611a47d6845709d6173c4c88d672be2066c0cf88871ed6)) (q (ReplayFast.packedGroup 6 0x510e305944297df02ac5f74c5583a631523c5c0810f153f060408fc0a6bb127c9ae5227804e489a914c485245159863768486acbf118c60f4a8d951a4f9c57f565d81ba0574989537d9e724aea94cc82d274948de91b937d0f464a62b2dc1b30192221ab2cc4652529595e01a9210acab066c03d5265893a00ec9328a72aca7128403f8ee90f2e003c8ea51e18e8e164c0a8811323c145ce2119172aca317d424f8648a5fb4bbc3d587a5098a219441692fc81e3109407850eba00a4d4c23d90eaa4bf127422f925ea5af20b496b882aac9f099c31f54e38f4a538ab26c66b0e3e3b748d547c1804e044c26285990f81592e3d2882d275d592624e94d2ac8f11848af56458f4a20b4a275639895258e2b21c2670c0a025c2438019222a092ab20d0910c7d45f6234917ca47f17d491f92069e8b1a4c2e2465d8cba3d148304551829e1542b1fc4ed1ef958f61fe8e70ac77135c22356399f2a182c14d801d090e02ec88a8fcca46b128c91a5637822641ae231906aac6b194c78d563380aa037c22a81090e6d510e12e944280e700cc23780728a7b16ec2fa84331eda20443fa853d0f1158c624e924500024a823dfc02f0f7d43fe00b90feac5f13340b992eeac5b148c785c1731e164312985d309261549362fa924cac5709547425629ac463c9ab12cf272c465892b13c3df0541588e3ac9622ac4b1d4456a56238ebe2c52b10c3df2861587e3a887571595587640f888290c70c1420483d910c5565e01695970115449e01691270881586e2dd8d3ca5630af49585619892647027fac3d11fe9486e0b4921aac2f4e0412549618b2a1cec481879f12c158562db955aac27105410546598cb2087ca665611974e05b490a884b0002583e3d69278a2cb098c7c14f5d805645947ae91a0ac1b02fc9b451ab8e3e46aa809c71f2025582e2c585230a963c1c4189358a38305ec8e0560989d214dab03c5b726191fbe0ba87eeac0b4c347c186330ad9039e01380e6ab6f044c8ee559f84ae05c4436552d9dba15aa9fac04d276716ac22b460d806641d422386b70c194eb613c82b0a6ab019c06a4d0d8c06120c02690931a1a12dc22a534184de1902973d48f0c6d4b5e3e58ee9111d4b560268457288201d2963c6050c1b18342e2511d831a4eb288dc187275943d604b8019071942261378ba58e422e927f5d00521e2424a7ecc1612175272e012808a8a27396c1288e66823b047428989cb137e0da44e049cb86f60dbc4e5410181fe040405b4d139aa20574689494d8ea225327e7c95d12c1141e28392e68273040c09c911a9ee73ba487a4e57884a39c2686d2172009319605c83df016d3126247871f1749311e2538e56987f05840424c3582be09440454c1d8b3654b225fc0cf25b9041625f810501c52fde0c1908897c7167c9ef4bdb80764fd25e0c0ab18850bbe5ce80ab03a6017c17682eb05de1274620882d10561e947748c0917b64a840508273033654fc1228485049e09740a68089180a057c5e04bdb807256e449d48d180a6129c22b41d383a623446044bd98952121a5e5c49d1f7128860608ae4921b1caca0948d191a230745948461005228845b08a151792048424d890d17392e5e0c39344925f118494b926321b1234660e90ef002a008c4688b9d172e24ba5ddc17f05c12e5e50a8a69810e1e944168a6891a328845b080ab018a234450a80870f4a20b45cb8fcf033642e45e04b97892e26da5c2c0c700cd2d6617582e904d22d620e9cc1d170a074c594883714422ff49b98b6083a7074c8774b85973a074c5b5c2ed05de4eca497ca2116c1074e0e9892f18392d6620c83b883a7074c01a8b6083a72d640e98c1d173a301424e817121761e8c7748fb916bb09cc302953e8fe709cc3f94b5980662ca2591c5eb0241237617582ef036605f40a248d185d60bbcadb41d3802a129c234845703ae1a2a09ec58b284102ae09e80ab183906fe08988d0815706fc151813d03a6019c05595ff181102ae0df88dd04aa02ac49ecf5b105902ae0559354926b136c2b240ab815606fc15180db11ba09540e9845d00a62b9425384571f3e09cc2e78023010e1eac43790e5121b075c61148dd81562d820ebc2ed05d643220e9cb9d03a609cc0df82ed05d624320e9c1bf05462e0412788dd03a62e5c24e831103ae12c2188c82d10561e94774869c83af074c0eb858b17ed075e0e98b9711ba06fc1518b81049e0c3418881c7164621a45dd41d3837e0a8c5c0824f11ba2e7424e81d70d3a02943d587a50fda20b415881d30961075e3d887b51dd21e943f6882b01120ac40eb84b091bb02ac5ae8b53093a23740528ee91056164c258413d925e04f2317c4a90c5e3b6a477d00f03b918be7ec80ba827b04f4602430fa0b2022209ec1bf17c60fcc48782ed0c0a0bac12682a3061a0c0c21380ab061e04f4056862f11de24d40c78b23033124d617582e92bfa2702477c2eb05de053c0b58155028a2d62317c0ab037e0a8c1868303084e18144878be307e60c3c09e82ed05d6093405684a705de18bc31a8487170a05144e9816b02aa343209ec4a705d60ba45b58935127a221c31a8371090e23bc2ac813d03290c3e48782ed0c0a0bac126830d0606109c18782e901ae0a845b58935127a129431a83711fba23bc5c2c55903312856127890e92eb1664017925f099a) (ReplayFast.packedGroup 6 0x1a9e3f986a70f260bb4ace8c5492431a4434282eb05d20eec1dc818b0e591a9e30887f30f26031c87c86a70cda48945a18fa9124217d459b954921022c6a59bcb712bca2cda5a1c7f30f26031c5a18c42a44b1a9c3c9868b226711a44685079818608e2440c8811f911e4e3c98c10968743e43f9866b167654c462a4793a1f2074c91287931242302401794ee8f27489487c81d30fe657ec3c98b430b6e41e25a1d13316c11e4e0e986110d2a1a1422e8b430f2557eeb7b82eea44b57ec4b990f903a617d405587f3244a302298fc1d30bea02ac912c05f263d43e63538c22985f163ca264c29a44a3f225d1c279094643e25cec46124b92d9e24d885f104a3ba413c888d1dfa02942bd8008965f00e4adc47f38d4e30440e986110ce11a9e3538b2918221fcc17682eb165d1a9e4b986a696a702ac60847f383ae2e72353c1d7173a30443f98b610d4e0bb41758c4108ba3f34329865726fd1a9e17682eb0d4e0c423f9c1d705da0bac3f98b7716362d4c597c6a7133d1fce5978b670fe63c6459d4b6783ae2cbc594937317392cbe0eb8c2911c230bc5d18b67165e5be624e8540adef11945944c29adee31540eb88e1185e2e8c5b3849d225e57ec61456f78c22199c0e98c2eadeb1844b79c1d31821536e271844e9703075c5c0531f96e2117ca6d4943830e3c8a49dc93b263d225624c8591096222542c0493992720d9c4a156f190c212c2a75c7ab1ec2219426294eb0c415bbe23092a2ad9f5b3c7164f61805a3d842204d1393ba344c4f352c7a58e0922ac9d593086144261669109085d2ef60ac81651779578e8428ff09e77578c6ac4dd99bb23cec68c81511a555bb668a815d1ab149be24e846124dd3cee0b48f3aadd7057468849b9899a26e2b74c0db170a035a1e9c3d507a65b4ab73c49d29715b9602c8128adc7019c74b562bac5634eab70c0310c815b7e0188f8cadbb06a49674479894211e2af1d5e31c795b6e0b296d982e63882b6bc15d02b235b2b6ac48b08992f7e2308bde9e670de479956d3808e02d247cc8fb11fa1d4447c49ef8eba1d4c4f756d1803e0932b67c58f0b1638aab4cc5310ac9578623d95e0821f043c7364ddbad3239b40b781631bb55a667368e4d02aa383aab4c1751cd1531e72c817702c634426fbce710b2239a24f8c3d50385278e3ab89f093bf277c4f0875113c5375e02b84a5298d344e3ae89e8960f05ac0af8dd6821f043c5834a5394a6344c0b98df69a27294c689508588fe55a27a0d52f08aa129410e4b0f8d8e1b243be4a51961e42142f085ed14a12c3e8428b0f0bca2952583cd1b02aa34b2529c17102b63d02527c7511491292e52585dd0bd6179c5294a4b949617842f28a4e9497292c2f68b069daf054c6ef4b09ad323b5c5844ae395c629442ee8a3a95c7177c2f58ae2ad9b014414480b4ad971bac95456c982e605c47534ea98bea3e9210ccea904a609546a7421584320852aeec45d2bb921e605f88789317162c4c550ab809a048c8554f5d8a563d72b63c5230b165abab62c4552a5e1294a2052f38246013423692f2ad87117c19151d1804a4742b07d60f10954a6624e9298ad830004b36521582d24852304c6fd1fed088622984550b56088434c913f0a6a182485356bf893a5a9626696a4a13b00d4248909cad7b5a0cb3356bb830646fa08ac49d0866566c39d8114ad73066c5ed5237894248daab2c1a52ac95ade77591d4a9c7538c97251a78052469c7e450fd803243f204bc031017e025ab5ac1a524695ace143903e842b085401056b18dda1d12b57c4cd25e15ab60a791bead57085c1504f0389523c0a3dfc15d0f7d5aa62d196a78e3e15a2b52c461184e4b8ab51c60504915a8637a838cad3f397c1138cc08b9b19fc2e64aa395460d9c565569d8d261a3429b569b9e520b6ab4cd699149a176c52856998bd2178c58256979c4616ec70e569586260c1411756938076491e0149246ad23127496b93f6ad1f166481793f6ad1b16647e8568b829e3e0a919c0bf24655a262459092ad0f1394b42c4a102da48dab40c1532d015a0e0009244a60300b48d748e5a6022392b40c89d0f463e5aad1c3d508513b8ea4f918e9387467477189b2931705cc43f495fa22e56c4a2648998e66257a371d5a3269104560ce849d01ba05442c98747113a51ccacd93130f9e1f5c37183cf0c8a1ecc0ed873f23aa0454180889892ef25dc075898a92ef25dc07689c2a35b048c8d6567f88c648aa3dcc07d0a4612843dc567d8b1e4bc2b3dc24d2cf3007c0a6404b80f201d40259204853f0a7c76d5677897612e40a549f3803a3cd47e647078dc21c1c4f9834cac43085cb10567585d20cc418e567387aa07bc0e3514587c24512548c38906ee2a42a73c11329cd59c61b090448def120424186f6ac471d6452a4a9786d20e0c1bd8a969e4f5894793962315ad59be026846b0066446403a84f3288254bab36d40524c64752b35c5bf1759590e2499642acd300d413391bf0472062406c5667a3aa498c5eb5665806611ac0268076acc7089c65d51e1833e47828b9c5a522e5589639c9624ac3f1d64b0f51ab891e46aa8d0c02b234148ce5b592328f93009c3e4544984ca5122623ce17188d427e1b2909e86530f1c194488d894622325acc18716b142262499088aa2b14cca8a4879abfe21e2994c66b2651))))) (q (q (q (ReplayFast.packedGroup 6 0x5c46ef816502b2375407e84db212e1cac232802b146e3d0c12a8de69e8705640158465029e05946ea80fd146e37742d08419204a136c84b872b0ee6093c6ba841901923d0ca9b40fd88ca03f2887c5911c0903f60b281591baa00ac07e8de117eb1cac2d09413098a126495f4b01905a093c61240fd82ca05646ea85a101fa056401581651baa2c040a78bf5221e37ac6f894591aed443e015815904aa38046bf8c2725c603ac9514bf580b2020c58080d5010e1e949098d7b10ba35fa580c0671bd6380412a8a3681fb05940ac8dd50056053c12e80fd16021c8c5fa8465083216847a18c1f1af6409624e803b25463104086882b221e08125fac0fd083211945fa80c92a6d2fd660f8d7b00764a84aac925c960303f42328b012a76307c6f04b019bc2552470a849b2856425a07ec419091e09ac395964d204a03f479a92ad10ea11945fa9297105a309470285a10b221cec5808b030ebe2b32956c667253d2fd67018bf5184a1264aea44d9a0e2136430392acaa5b0c2418281c6aa370cf419f851ca97b189c3188486a9531cacaf1547d88ee186a8e2c5230dfa4712a23c20f05264ffaa06c2670c0a12a414d93ff0492007405e911523d1502e0608b96a70b06041348f829faf1b9c7eb5135849e44d204dc4910135145e016872b1fe218dc12785169df33be41235375905a20ac3fa8ee90ae6028298fc3d5038d4a2606494f90366006c05a526f82fa512292fc73b2136193423b85cf0afe1394a975213893a423a422c4cd0866152c42088450f2e204c2f9920ba26a43327c6cfe30fea4a242a64d4384da3e3223ac4751cd639a46a180c3019a033c6cc8cbb1c36395e01d859902d256da6a1ce6908ea39ac6a1848d1cce395c65d80c71b32482c92f8e1aa417395c9798cba9caf350c2468e671cd2118423a8e6b22a21184a234d439cd211d4735920b197649bc70d931f1cce118490991511b32203c40c88130076127477487a1105e02846a18a73033604342c485971cae082298fd26f1c36482c65d8f231f52053c0bd8d9921ce377a937d20b197639a423a8e6b24de399c3e0c46908ca1f02937ce69241632ec23a8f911cd5484e73484751cd60254a8d8dde88eb11d48458e1a88eb3ea46cc8e6908ea033465d825f263d11d67d48d992116386c23a8ddf26d2060c9188cbb1e46005c011811324de399a23ad08b1c36124423a920b197511d67d48d9908ea484c733531fa63e399c08980272426377c0c193bb002e39a4937c737033649ba909d21308c239a298fc03520f24eec6cc84751bbd1f063e0931aa527162c2919292a623163cadb486784aa481c42f88671dd21eb477e8001266d49262c282730e7219828ccc26123323c12613c49d08c2309a912d0910c7947a63028493090d276e4ed89c501da25e28f1c1a9136614aca3e5157a62226ca874c22726e9439e4d981a90a56439a487cf1b11a11bde123824904220d6489643e180ce036217fc2551c460944151824f21d2181448782ff091616fc2e08be51c36387c1f08ee31c421cac83892ad09b2578424b8565029e00aca4b43e19c3e2f942e0848b121e181490b83590e2a4b1c125863d041e0f847718e208caf162c9af43e197ca485c38a85c12cd61bdc32b83e1094e0a8217fc5b71c3a00b417f8e1ea1f3227442050e9849e094487486051c36388487c863f0916387c70e802d26b220b43d28085029e4b1407a50f9849e09448748e1b1c421c8471386f9005605cc7fbc0850f523c1c7fb50f78b1a4492874c6052ab6386a840cfe31fed40c611390f6a02b31940e14fe9805243a45c94f2180ae175c22b4c4fa06212aa611c26727fd306622f940a980b124c13380968f5f00ec5c987af1df925f6066897c97fb11848ab4bb78bfe199c5d84baf8e0644925c0cf211e1d151e03f85468abf157ca064b6186763d4a593cb27130d2d661ef94bc8abb15742d340f981f20462357c1f72bed0cd6357833505f12d4e1d2924896875ac479f863c966f119494b4b2f893650ea594c4c52c0d2c6e137818d0e5654b2577c18d268924ee24e849b1a1124861758691181123862e48636905316dc7b042eb85d62bbc5fe45cb81ba478a176c5f5094620a2175cc1117fa0bac7d48bfd0156017c5b042eb97fa02ac02f8b6100d62ff417682eb04be09141398b2908c224ea035cbfd05da0bac035825f163501ae4708bfd106e31542e580c70d220ba434a86850b7617245978b7701564c7c22f90ef049e248456f806b28ed2cbea548c1e8b971a4462181d30c222ff45e080d105d21a5434285cb176e258a470cbfd11c2308a348cbfd05de1a42577c83718a90bbe17780c722a642540558bef175e313c01592790f463ba459791d4949706cc80a47f39dd226ca3c9c1f515a91a9e37c8fe88d232ff434882ef2bf6304234bd1e9274d1a465fe8b530192014c2348fbb0d162342177c2ef1821138e39d959a88eb484caee847485df2d8486f80aa85d31a9c127890f05d21a9c1278b810ce10ba641b86a705d2304434286950b8a315412786910d2e02ac0678b590fe6214c5db8c0909c61cd46028c190e06133457742e98d0a1a542e28c550d4e093c17682eb05d2248460880ab0f26106433483bb0d161dd45b08245057a0a1452582ee96374e14905492196c2095c60247f3819e08e23c9c4191241) (q (ReplayFast.packedGroup 6 0x1bc4308b2ea8b716dcb8f4e518b1639429cfc29b268d4d9e9b3939ea5a34b4421d5129a12219fc3469128989f148c627421384264a5a570d45b15c21c3c7a68566af5309e49504fef913a16447f74b679c822d9cb4b9206af4f20aca2757a5899a5e8e01797a188be4afa925c4cd08663f8c40887f50a9e43342f9924aaf3f053c422579d82ea5e6e266854aaf33498c94a5797913a20aabcac031032646fabc9cb2f0e02165c81756a1a91e5242886d6a10495434688690d0a5271314949579182ea4a4abc7c5230b161532bc6c2632c715e2e3029224af1309a432057878b1634aabc2c15b21cd5e0e2c88d94af030fd415a577f82e242eaaecd30d098a124c7c1863f029e5762bbecbe91ba941de0bb90768e331c3438c451d8a3e40dc28e577b8f4a20b459b5779843a5672bbbc17d06ae31328a2c65b22895426a84909aaeeb181412656d3818a5b4a17cc6bb06620be2879d0f320e95dce09b800b22b928060d484a102c2474a4fec2ff175527ee4fd8a01087227f281bc6b7206d21ce2928872aee320b4b46576f84c608e2bb6d35f08e24bc2bb5c4c526a5541e22f9506aed3098c72c496b8eaa1d644b54961834a2582bb3d2632d695d960b2859329295d8e92c95aeae070cc48c8545f9e3a517a3bbc77706761aa41e89702aec30c4c790874cacc3294478d8bd2a0c34184b308748aebf1aac26f9352abc7578c3c3575d809a12942368454aeb711ac7be54a786ae05f4a53824caeb310743c355f783ea57dababc2531ccd5d560c68be2aea705ac12b8088aea317d45b3861c8a2b1b3428a56ef80525bbaba7cced19d6223466655f7875a57daba6cfed03815d2e6508ceb19665a44648574982ce056c6ea442786060bac15184268d5f15841db86aeae8f21343b3554faa9e34e2afdc2572bf55d160c095f8ae870f6c126574180ce355ab9fc30b062e109ab9ec0671b6147ee01691fa8e0f0f1c383573ba61634f2b9cc0671d655cde19686beae6b085ca2f5627842e589ab99cd4f0e063562a73c02729cd2e3e12b8b8ea587181496153df83164f7a9eac26b27a93d060268f4095230e0c548562987ce58a25d9c02b17655c16016843e97a312945e8511d89224472b26c6a92e093c862528f20a2b300648ac5029894a40a29d8c29d27613f2e2c78fca8fff00ac3ff54878a5a521a686c47f1a1940765dd901c971f00ac5c74e09805638228fbc46f23ed48a623f9228ac0b123cb265601891258124bac16912e950be013942eab5f126cad754e188be53820ddc1cb037503d629c80f49767095c5d94529893e14a280dc15120355186b009460a30f05bc8c35731835237521cac3d1065e0e54214572f83fe10bab96c0fd1a9e056c68a572badda1684b7b56ed9e865bb2b94c2a1048d50761da941c9d235ca474883fd1c655ca61fa83f71c515c9e05c81eb01793c761838f1cae4b144c69b572380b6337a493c025124d5c860cd9050ae3f00bca3c52d78b324b5a038c223021a01c2b8ec2270f5d3c26784854e9ed30c247b455fd9a2e05746b049cfabfa0d9c1bf89ce8c1b11fc306571b8912136c61b57198a6219eaad4c6832b515c5e0be81b328914b0e1ab826525855c568ed900aae2705bcab7571180521184a414f8d9f1a20b27acc19911ed305e24c8f588753305c0b383a8a83f507c2a7570f81aa256ab86c015002e13a4261848108a95c2e0b88e70ae130c6c0e345158d8e1452582ce7104a23992571cae315be29342f28b04ae0f0c4c3a185d8ada35b440a55289850a4a227efd31b1db213142db8fdf0a9d3c5e12a8ba304f2000478b567988de00ccb09848b23ee137c26b90750902485c1b096792ce15adeb5b8f8a809700cc237804aa59b009c2668463259943b67b68fe30b2e1bf47af90ecadd731c4aa48cc296b30cf45ac54c59e865bac6a44d2583f63fe260bcc17075205d469547358dd61cd21d4c3a902ca05a46a843a9982e3492024c049298907161d481c4ae0b1ddc5b05703885209847c042c3866e0b0c2135701a79a18e2b7fc4db0ad15bf6237871c933b267404456fb8d5a2d828f3d1e701795bde07e8d2702a23452b78c6cb043e0c72b35d48f251d584e2458446a5af127496b84b0a7a30fcc0b593d0a7f71b349fd51078b2e5bc488353e5a7ca4d625acc21716b1581e132863cabf717d47d355dd8a5e15b2ab1c5b7265154dea4f8086a85b1274ab14bcf95f62bf43af8ac882b3136c84b40fd81fa05645e78c98a7bf168c9ef4bcf979e50b25e8c46d0ba64dfa5e7cbcf02ca05646ea8f4302e22f425fac24f2d652f4687d8dde979f54dc5e78c1902b22fd46f34bcfaa6e2fd47a1816502b237540158171029e577484a85a31c0237d499b87730e4610743d18ee9009a2f3c5e8812308da3d3c105819b018a35ec91a8e03094a4ec4283937f2bc719443c055dda12a380470295d589321644adbd2c9266d54de5fa8f4302b200ac6f895b71aee12749229536ab6f2e14a9b4bf582e205640b28dd51e862fd484a8de0aa6f42546f54bf597ea377a414c4c510512fd6015845f17e925de262897727b2147aa98cee90bea1e5c0078efca8b344e4938961281fb03f4a16c1591bc546e608391b909aa1c5aa09c60504ca3fc2971c6cd0d96114a909d42d18d1409602f8e6c9e8705cc0ac8de481fb05640b98de502b2) (ReplayFast.packedGroup 6 0x1274c5398abad8e607c53458a982ee5252c53c04d08da40cc27584a525c6048c30881d30cce03448718889081a0a3c0da8209049e162422f8f7694d300b4534581f9cbe09447355537912a18440e984a5009a626c2368bd1206613ac274871900566294b928f79aa6e39d244ac61103a60134c4d98a708da2f4481984e509d613a438c8f7919f634ec6878d410a4a06a444a4f7982fa607c69d8d4108be165c7bc581f9ab2357c291981f1129629ec4d861103a601342368bd1206613ac27487191a6e34d469d8d4108be05d4c4a4719894a4b8c79086650b4a3e8438c93b0b14312942ff8667025a034430881d3009a6282c52c66704c25acc79a8fe0b147173c2f758a1a15611b400c90e3206608b4275828b22e9627e2c894949fdf12747f7589d88be2f82c4dd09522a6122c849846b009a40cc80285bf094a4b8c79085ff09e65994118830906060c14198833709da619c81b81c9040a065c38a85ff214e1bd413283ba9de711ac88c90c71e423bcac4cc1632fc5625e019846f09ae584a147c28f081a0b62c4ac58d0a462fea8fdc5fd189216dc12791fab12720b47f18548978b14ac5e258918e5605626bcc17702c235e28a6c22d2e064534b6a4a6189160bec35d85c114c15eae13297aa842b0854118588f8eb227aac46c48f0a623c0a912c49304ce48940bd8098a44b124c91251818b2a4602c45c1631a2d60f62ff8f9504ca60f2c44c48f05f61aec392856cb10f17fc14d91c32819529601893411cd241f41338c49294962162629154a94b378c70f8e8302aa5292c41c26f1fe15fb62478267237e0064bf64427861a109ab98c1a52e61205e0158816b10345746f14829891e18dc4148564b0ff4254739587d891e1cac8aa88290c6d3c5678a9780b0f709ccc3ccc23003246fac3bc17d258561d62c68d66940332fc6f18025140130fe61f92791ba95fa669c8e1f1bc609b40ce81572fd143460d490d0afd35fa4868586182f644a2b0fc18723794dae24585ff223e18ec31f866530c14d8ebf280d926d52c0e0d293628be3523cc3942b3856617c41f3875f0ec6587c58146a1876e1a82c39d69d0a6e1a0c2e45871b0b631c2c37d69d090d61b63b686e4b0d7366c9158c86b0d33b9c6cd5109866e4422c33d219090d598eb318e58a9db39a4be494ed1c556196a478f3cb0c7617465f58618dce1cc2260c0210982038ac2fc01b028961761138e5cb0b7089c69952d1899a4b42854c4cd215161662498096b047167cc115857abd6380ac2ac48f0bfe3124254865d1e05614e3018f4ca0831bfc820499d84aa2672c28c5a12b11613e127984d8b6e4822c25c16d02d63abac24c42d1291611e128816b1339517607e85a1250123ae12888eaa54f1c3c8f55155891e51721fcc59f12b5089611283f905691b0636086c5254d43064a081f7156517f6247866522a90d1e265815b21820d1c2fe45498b161522c22c2a70ecd540e292950286b705f41ad8148b08714c46875841982e498c4d9583f8c0a60e2c1ec01d2f7160ee2d28a42b07309949a35837a42e1112c1ac48b200960ce68290951a0160c663f80c71a1160be6a490951a895fc6bf88cc2a5a706cc969582d99ae031c6db582b8b465622c14d5eb01f956eeadd8cc4a4d31694934456f8b4a15bac13d15f1cd55a9e2cf96a6b04b457c74358238e465bfac10d4431cd94db69b69294b03f066ca24581d83523d72c0dc3e3053d60660688073824601cac08c2613021605e0c591b8b02b1314b09581385ce3a9ac08c0c907265674142801d05b202e405a8419173606cc8d952c797623aaa1afc26106be4b1ac07c0fd292960360338da098cf4bac633580b8b3260260b6949486431c0c1908fa4ada70a5c0dc96d2af63162cbd8487d8a56142443e90b8afc32034bf09050b00f1e947ec8de0b00b067c43958039ee24a52c00c01d04e25ee2bb5c1772add43b62cb84b1105a441c87685b72ed55ffe1388928affb44b422257fb84aa2f2287ed0fd241d5fe6b388698afef089c6624fd39fa6372a817c5230b1640bc9ac57f5a2a2366abf9c17b019e3c8abf8c0c71b415e462669790a8b31684a2c56e3adc636babf7c22726855fb63028ff12f155fae31d863f0e4219d2894d21f003209b4302912921e95fa61a296b2afcf3ea46455165830e4592bf2c1872bf15f8ebcb9294ac83099c30291592c814896133860522b2489282fc82b136d3d7e3818f5f20bd3f4e0338eb893233f4c5948990a8fb00a45a04fd38e0651f47e957d7afae31b2bf0c19b0e72161abefc4a91fb95f6629897d8afbb16dcbedc60504ca556abecc18525855f5e2988fdca2ab17fc8aa57d5819a41eabe9d00f29755f46be497cfad5a0772be6c2632dc15d562489754af971c7c58795d6af9358f473283f71cb15f1e3aa8968af8b167c38f849104da19ac76e863d161e405e93e85649fab366c0638e5a80e300c405f8047202e3f54139819b055e01c40ed57c39b422e1473b57c1a70a060406c8f229fa71c0c7e957bf9f52324abdec1132ac9494600b9250af7716dc77fc4930c0a3bfab1ec3f32c795ee614d8246af6f1f7c9b14efb8df23beabdac16f02ae326abd9c593297637921d9c02d07655ec6291812ea53f199c94f57af84c2312294fc26b0e2a4a7abd6c7410f055eae1ac824a965f0d4414b824890c3))) (q (ReplayFast.packedGroup 6 0x26dc41596ad113928a62498a289607402c23693fd0fad1386270829906be00c4910804d17ca117c24e843709264bb44db88350fbe2c0c514c26f14512c0e58197b31cd52c0e2cc96911606377a976ce5f08be5a446ee4be589c2127414c85ff06be124c85380312442129438c89b7105620d477488230fbe164c5f24f5d88be25d2270c29908be127414789b725da388214cc35f051e0a6427090951b35138630881d3052a366a14cc35f051e0a6484a8e1d212a5c640268f5d08ba40cc2728de1093a13827aec5ff0926429c84a80312e3212742908de1033a5014416882b0f963ba4930800b2d5a04c214cc28f06be18440e98295092600c4026829904de1c64514d5f90bfe429c25285f1250618fc37383a50a6e12f422d86532d450a66147835f145218440e982950bfe124c8538521009a0a6422e903309ca12747ae885110624e9473a429986be0a3c514861103a60a549109405106a1f7c73a8e670532396a7aec49d034a164c2c04be5893a14840d28d530b0a09cc39c924f0cca5f4214ac5ff0926429c25289a1052a5e52514c03117ca57e40a790891452375430881d3052a3fbc7214295894a11ac971829497cb5e54514c5ff0926429c30881d3094a38744d0d00508d64b8c90c435f851e26841af8be51eba5c645148d84a3f712642c9940528ea11742729032945335d422f81531f2e47ec3d2882d145236927aec35f19f52f961af8be489b3123c2ff946a86bf13641af89a12e325b047ae5615805a2f24a3c824f2c295b0624785ff28d6117c24e96c1093a377c0b581a511b650127aecf5d09b151ae3958a68a3ef057ca3549018b3e4ec226cc28f13425c641af81c11a42117c26c8bb701ae0694236890089b3117c6878d35280a0554bcb435f93425c6426c91f7093a01341af980308ba40cc27284e11bc1600eb8c849d1bc25b060d2940502a6236a26cc04d2d82117481984e5094a4dfc2e992e323ee268430881d309b21274b8c8d1509c3164cad944d9891e129484984e109b15b064d091f72d8247dc4d097190c22074c4708da71a295b06b8c96c1212a34540aa8d4ead835c6484a8d151a9e06742c9889d0fae52c48c08d452f5e357a8fbd1f71ebb2684b8c828f1baa5cc47ae51f793420a3c84a8d26934347dc4d0828f1b0a5b046cf96f5a5ca1e94416845f25295b064d08cfaa3ef26845f2c35f1b3526865f289a123ee34ecb42c49d08be0694a02959582ca236a94fc45f253e4fde4169404a53f1e9495d816b1cd547de4d08be5094a11b422f93f727fa20aa4d0cbe50c22074c4d088e11cea11b487cc4a521f126864d08e7506bf0134236903309d612949718bd10c22074c147848b2126401489686b709e64464b3280d705760d7c44449a197ca18440e984a5009a0a3c2cc846d20661394b4289a11a6d43e69fe94ac934311b4971848b212647dc27683a9033207040d289a097cb0a3c710929f17ca12741478d2108be00b42c592951eee20b417f87a521f2386294fc61103a62f94470828f1c39238614788e0a1f3510c61f48e1894a11b4971804d2066122c84988e109e6035c88c4be5851e18440e984a50bfe2f947108d211c36162c0bb90f91c3a117cc0192baa1f3148c245909324b213146ea90f90a95496624598672009443ea9693daa2135b045a042998b322c0a14ad08904ce124c2ff933f306a625c37b921705320a54bd5871506b2481400e863d2dfa4424aca48e1891660d4c4b929f242d1c660189744851f456c2ff989b051e2f4438c848f2e324964b7a872b221e1a1417488e0adeb39a47398e5d1a724eae01680fd04a2022c3d18d9d113a378a92cc2a31242496238cc04d08da40cc27484eb17a20a3c9d596f50e3234e473e8e830a461634b575469a19a211cbcd53ab851e626c739512184a2448244acb0d1b850a3e30881d3051e123c8878895051e18440e9989b19f600ac92c98ad1b36117c51b525988da013481984e917a213ac38c84a525c6168424785ff0cce438c1168889051610348149042912b0a3c247861103a6443c44a4a69805a127422f8a6928d251e2887c18b094a16842368bd125c646e244ac28f2e321294026989b31422254236903309ca4eac015910f08be310407e9258a21f00acb92972d010e1e8ca16889d221d4eae69b849d08be12bc41588231a1e4eac6a04895811a3c12147d89b112a0a3ca958d9aaa6f148cb574ebd82e66252147c28f112a18440e9804d1d7a11b45e8903309ca13ac27487192a6e5b1c24e845f188220ac6f28e8910464eae0d493aaa57b058499192bcaa6f11b4252937f02fa00b424e85ff08be29a4127947930724b0c2db865325053af644a989b1cea35e624e8656851f2254c4d828f1d7a54dcc4e8d9f315a18440e9804d1af211b45e8903309d613a438c802d01161e9441695071b493af675e989d31553af630881d3009a11b45e8903309d613a438c98a71d4e37fc75e815f1fdd629e7338de11cf605dc7f7589d8c22074c252804d0bfe199c068812d024611b403c9033032e08b427588890516103433083e304010a3e44a9537314e0a3c6cf989d315b36641288d96851f0134236903309d612949718123005a18440e985ff0cce034487190ff045a2224145840d051e06d4330824f208608041ee8589029e053404585210f523c1cbcd8d9eb14f) (q (ReplayFast.packedGroup 6 0x5c6425285ff1fd2035428b86652402093c33c872b09b230946d2882d182d19e6127848f22ee62b41288a6918021c9433c8f048a2f1194247851722ee4a7c6ee8d9702be2c8c89a9008a53f089c48c4fe988ca5c6430881d30bfe3fa4332929f2402093caad92d38b6e03f4804529f804a5c649009249960a12642c8980ea40311948b5c025146d3fa670b84a5091e17fc51a85b72e0a20643d68bab049e18f4c2a85d322d13ef60d2816b23013eee297852d11a92f96147811c974b1cac9094a359c2e12942ff953922d5235690b971a8cbf12942ff8667025a123c02988d505223c0c7dd85d31ed614b45d6916922d640a4355863d0592167caf1411d81ea04746608ee318e1047651a8d3b023a367c5d280f50cbe39d45f284a53149197e3338d9f0076127401284a50bfe1184591966d2752093c7108bcb17b609cc0cd924f0cbe175c7de8e890b2249dc95f80eb29293ef623086670e86109416a822323ea3fa40a785b7240261b431c4ba5a6e6397a08eca351a76009425280f50bfe014c23284991f7a492473a848b231608ccb4f8521274e2f24419882b049e607c3c78823174a60f414d8e8901b6164408e52499a763ef42328053093234ec2ff969f136e0ecc7da882d049e607c00587cb05364d1c82896a31bca066c1a2943c9f7b11940298fbd1c42501441687a502ca42ea51ac0f506be28d467d92491a66035494f8d37254b08cc11384651ee54a7e2c5849d00521184539882f1ede616c5c95249894a2d9430881d30bfe199cb5f8d370916119494a882b1dd226cc6879867178528d61af80f508ca162c29192491a6608cc1139259146a34da92cc4651fb54926252866705223dac927819b0e7249227b8cf711fb145de6cc93731cb12c8e01d8461004a469c5919176a4931264a2284aca403081496d82d4a05b066c81651fb89324d7a8f8c1610a4a3f027c3c48b30ce14d4bfe4a35946a3e1a8a6c4e50afd18b63328053094a17fc5728f6b26b604740cd81eb0c5a16145168755148d405606d85a7122928d62348053094a234451d8a350ca64d6a7c3c0db1ee711a44894edb9ee63b5e132848b0dee4ffc00c844697cb122c252861103a617fc9ea898b891617fc333812d1fc20984b598bc330ce4192470c49d1dd2208c9248d528cf7058c44e466382ea55ba1afc49913150506135932a823b12a405c8edb26b6066c0dc81eb0b0a418451686630eb2628a07ac11d180a03d408e835f0cf662344708be5005a378c06e814097cb19ec84a80f51ce50cc619882308cf723841af867b01ea39f4972897192e21ea2470c0f51a7119ee1af80f50cf6238473e8de31ce61494b4484c52cf9238607a92a48cf70d7c0e5811d1c2e03d402380c7095217fc5bb8d611aae122c849900508d649648c5975b09e6141c26b84ed242e3c8438e8d170dce1bd4377823105f20cdc0ab858f03220ef43c094ed13a10d7e07a811d2362387a07ac11d180a04742ff835f01ea117c33d988d23622384581802d0932164ca4a98472c2a3b5a470d1b1311a03d422f8d0f1b4e348233dc11d06be03d422f80470bfe238433d91b11606538c6f28f970f461e94411882d23f519ee22f80471a76343c8d88d210b323e1c415882308da19ec81948e1a5a62384581845f29c64a7c24c83b3049e4e7a581c2ff145312641d948e1a5a6117c69d8d210b3212cc4158823008e4b4c6908599093211b481984e52a2e530207ac0f5311a425469b8de1093246c470e815317ae164c80a40f5895217fc47091b1145203d473a8d3b1bca462c290920081eb23848d88a29160603d42cc8be5272a378280ad495105a00143e591f097cb122c84984c52ed92c0e69b8d0f0916424c0ab89a0945338746908e210916424c07a89a1898a582a470c0c7095217fc96989a11c3a39d4a4f8d372782093c9cf97248cf71264595435f818e34cc1af8ddd0cf6396c22f91b11c32054c97494048cf7031c699848b2126131426d813d1cbd0d7e06384a90bfe4b4cc4689a11c32397cb7a8e5a8533405405b429588ba4a520cad5bf2529047614c811d2e320d7c0ca922100624d0433d8e690a42378c6ce8e5d02aa067425087d9294906560ca835f023a5c6414c8de31a725a046ce428f894a5ebcc524195823a0a64c3f411d853239f414a85ff051e124c85385210062488408e843706be0a640268a291cd2378c6ce81951cb90a56147922106be0a6425287191cd205bc6ce8e5d034a163c581428f853239f408e835f0532129469c8d9d005a2f9493c411d85320a3c08e8973052a39ca0cac157033a12842c787d92975047614c92ed1ce6013408e95b911c104762459093009a11ac819828f032a13cc14c8e69094a11ac971804d2066122c80285bf212600cc14791192cca035c8a682c505960bbc956811d0dd640da976c299254b12942ff89a11ce52f963d1846d27f92686026848b2b7226848c544e1811e27da1afc28f1c3e0a66147835f244200c414c84e117ca5c649a08d8513f7117c6cb8d751b3212642c989fa97cb0a3c14c84e117ca36124fdc19f13f52f9622f843730d2367a3ecc7d90fae1f2c77492f693f74a94a5844e197ca0a3c270971906be07040189341093a0a64910845f2cce0004a3c92bf0b6e13142fe97c9085a069423689fa97cb0a3c270971906be00c414c8dd5093a) (ReplayFast.packedGroup 6 0x474c4380608567124c8bd84a50bfe199c13692ad025a31248b485d30cb9018608e806101ea0acc3328cc1190e127450a9363006a5e9465e466585660474030908901ea28549b18023006a1994b4f8d9f173a39d2332c4650cca3b5c409882f2a0e12bc24e8da48ccb3b5c32ac46522a10ace08e806101ea0acc660940b194e05a430881d32c1613345348cbc85670474030940b270e422407a846505665a7c7448e210b3a4e72159c11d00c24224a0585a7056611949c380f50466385c252826f0bfe12cc4168655044e2864bdc829b00325a8c50f95f9073228b232ac8111fc618440e984931c3245448f08e5b1bba619caec4347805243a2159c5970b32389a030c0f500c213646438cc10b1632ec08e849322f614841599359105a20ac7f1867b1932099c28b979d19790ace660858b092645ec29084a50bfe199c136828f255a053c37c978f108222744708c99034a05ec6534061823a124c252861103a603d42ff8465176e00d41a3936b1f06053c1598c1b30ce3794a068d9f007622748ab8799000a01844c5969e85672edc08e8347047217fc01a911f1f0612949b5846501ea13647f482330a2e03647e082fb03ee07d4113858b0b6e11947e88a25145a2864521883306f6287c15386650c521fb43c78e710caa0aca7f4c11d1f06129401a936b092618440e985ff0cce452c096986703253f0672c8d9731323772781c4c517cb11a498d4bb7823a03d45db8be51cea397c01490e9281a367a5f2c0f5023a2edc232849322f6148426c8ed70052162c94a8be5105a43a440897f49daf396c6cd8c35804e43a25f2ce5902ea4b325dbc465092645ec290938704da0a3c89b92ad029e16dc2f886f902f62edc73a947d1c412ede5db92d11c392edeb47986a973f044c596c03b243529a62348a479c2e17fc14d8ed6942b129484498a49403624c94a49af807659b246ac2670a2d19e602988d109ea116a32fca47145917f61338c688a2f08e47c1817b01b11366a06811c868f099c08e428f892643f210dd51d2f1d047607a811d1a7232fc2528025068e5c6410d8d9d00760a3c39584d901fa305404592bb1ce62854782428f81ea047465f821b1b3a00ec1478d391cba0d1cb8c8de3004a39a461a84d98f463ba4c40421b823a34e41a3971901fa0d1c08e86112de6086c46a8e7284370d1c2478f030a42047407a828f30c634e465f97191bc6118c10d8fc0851f0a3c1a3c11d1a7239f40b980f5023a32fc26c8d9d0076280406a8a691ce608ccc318d390bfa39f4012808523ea23a43d18ee9068e1994c40817d0cbd136607a8a01023a34e473e84a509b2058433c8de289b303d4500811d0466618c73e84d90cca0a6c7418ae51ed6036c0f681e5135d136608e8d3901ea32fc5008e7d004a02143d48f0714d239cc2458f030a42618c2528c150c225bcc2ff85171bc62cb422e8f7d09b213a490b86ef20d92cb6029972123e128062fe811d1cfa34e407a8cbf094a305430896f30bfe09ac5348e73091644dc9ea92ad30ce2cb46ce803b14012cb633384a505223dac9278a3587c61b922fec11d1a7239f407a8cbf004a39a40bb8b2d1cba094404287ab0f461e9c3f68ee91ede28d473998632f023a0c33285fd1b3a0d1c5c945fd823a34e407a8cbf004a397404287ab0fda39a412898632f023a0c33282330916129402985fc946b047473e8d391cd205dc07a8cbf004a2cb404287a71ede28d46ce8cbf30c6118c5c94a35823a39f469c8e6902ee03d465f8b2d1cba009404287ab0fda0944029986304665e047418665146a3e52596c11d094a1844b798a69131639ca1a3c0f5023a32fc01d86112de611741a3988094d3047407a8cbf08c6553a50ac24f142a484a46ac48f1e0614b42978e1711a929266fe8db91d26057c9918c34948f291c3aa8a48935f16344d74a35a0a2036c0f289b08cf30a6c316465fa02a163c2c68e4a8bfb58e42fe80da8c5b014c572917101b517f678c89b104e6450a28bc469068d136624586370d4e11121a3c48b094a17fc0969867231618dc2248445002a1acc22b85d3071d047608e971909b2343c07a8c7108ca2f94699823330b60d1c69b851719f6035494f86653082350228bcb65091e18440e98fbb1e050d1e69984652e32343c040848f0c22074c2ff8433005243a467d8f030a4212644db9479257e20b4419882b0b6e16f42dc87cb0fea1fb43c788230bfa28d46a08591068e34d4aad824f055e4b2c139862d1a410d1e2478f030a42343c5af8b630c22190c1a344d9823a5c6407a85ff09b2326428b8cb90932197c65e8679303a321a33cc499165a123c30881d31e0614bc29692170bfa331c2c8802b301d197e22f802d076651e412782510b6e556c65d451781ea129430881d3176e145c4c58cbc8a2f03d430881d30cbe321cb8c8c99176e47dc65d44d9823a5c6425280f50bfe0a3c11984d90a2e0354900824f08ca18440e98499095e20b441587a51dd242ec0a7867922ee556c51b822726e6244c6cd8b9f22dd28de6ee89b31b2d19e6128815f1bb9145e23280252e32123c30881d31c2e3c0c29085170cca480412792490e56484c72d8de11cf6089c46b8499182e164470e883310560a6c3c788230c59145e2478f030a5a14bc70b861103a628d490b8a37049e514c28944d981ea0474147823308ca)))) (q (q (ReplayFast.packedGroup 6 0x17c4a5e8497095612c44168fe308be201212dcac914fa2bfc1e683ff10121f8c12c41f983f209bc5cd8edd23d107e60308a9529aa096c3cc8ac32312469c4b281f903fe07ac0fd89cf148a60d42378ab50b7e4fec90c835b0a39469e80a8b60a313035461bc23330c62462561c06129aa2b0c4b281ff0b222912561c48b16c25bec2e08c36952b018412d8799138a430452380d50d8e122cc4b9015234a581a4e2c061143e3c9c06a874b00660c4c18282310f1d1e66245826b28a110e65748ac10eaa2baa12dc0610872096c2e4ca1f29aa259221cc06104b6099431c8edd291e61dc3a28f2703f207fc4e78ab51489096e12d826500c218e435585c91ea616bc2d68307060a5ca212dc06104d6106431c85b7291e1d1479388750d564f341e18bb928ee0b540a781f702fa09cc21c825b005602143cc87a288731644549437595fe281c2be8af286e32b3c21c8ac286df0dbc4dd8a6506e229aa1b7c36f070e0dd454a436f939a0dbc4e2517b9e7e247a8bbc9dd15660dc4550516f89b245bc3b1875b162545be26c8ad70eae2b4a8b4c17d029112ae255882d1fc62044a5b8804873f1bac1cf873095cf00940168cd88eb32b04573875915d50dee494837b1291455e4f3875713d544de16a92b316112016b76978f100944d6258882d1fc6603c6b58d1d02ba5e3a886c9c92926116a873c9e7311e274a154c91912920aa4498437991be0de2548ca9112cd43063a58745060a19fc7a950a989ee143422a4a9192920dfc49b41f983ea07e454843d787ae1b92120ce1704811976240865ca083094c820508988c251f2601c59f2f951c1e1b687068d0f1a3c3434bbf8b262efa359d84b1805042e36486b280ab01540855087972e4892836c52f254d40de3669036a0c312148865013891e404a33cc4a70cf140f630797aaa02b11bcbaf4777872e1dda15cc2b92e693fa61cd96ca9f9f127c92f4fc189424dd208ac593022915c624c85709e5f01fca9846f7aa7e1bda795c25127a12e062318b809daf117cb1846878d0e59c2728c49b294537fe030918885db01fc1764d0d88d6343268fc1772249336e2d081231e9a147a624c6810d1a1cc25cec029173930762b085a69837035c4ad4aad8822108c091908686f32b544e9837915592ff61fa837289731b243778699097a12e428d4bb996c24f3416e490188da24023c7c04d08da3caa2f7c78f0b2217ba5dbd7312ada36325a3d7311b16067c6bd4a7b894a01344e4846d1e42506a52ec04d139211b453f4a4595f6291457e4a5b959229f41558a4292db1294790895da5c629fa4a3ca5b0ea61d7452e48059b76336c6ff89c31ab11e3e03288051c951b464a3895d1f9e1d8c4b645ef8b2a1634722425b9a2e3584b2e8d0281f71844259882d10661e3c42685ef0ece1b441ff8807101220f43f18b4704b629ec4fc80fb09cd2d1e3d2861104b22eaa55dc58d1d612ad65558aaf81fa57f2555c59115475b5c07e8d1e953b0f6ca574a9b8b1a164474d4a998b265b3a548ca9112b525964b289690ea2259a54bcccb08c63a4a549caff15fa1d545644a9192d21d4c4b347998f3236e444e8dfc94ff476491e831c94df12645fe89b294d307d406d4a4f929225041b68966948f2524be38966948b1d4457f4a2d88c6469a1bdc37b126d247e48f8948925b40f4734491f92ca1d644b4491d923e24744964a1f92ce25943af8948851f0a3c7384a159cb2089c6554373955a2a6c1b98ad4937b43045648367154125be01691248bff17fc734496b820a008207ac1b501e925364e989b1055226f24a5c96f12d625344a549ef8406568c105437786ee0e0c55549ed950229fc3af8a6e93c7296c5278a4493bf0f8c83049cf93be27bc4f189ec853f06f414f49c98d9a2ee24e3c3f51591262e4c58aa31569262e4c5837f06e62aaa4c5ca9306da2a6249cc0531316234246fc8df154e0d9c55d4933968e24e41b6837f1265270650a8e68937f0f8c1ef86608d671acc7974329939e271c4e089c9065226fa50ad53d311635823ccd0092376118c6714667b0ea3582318c38f028d17fe232845f19a5166e31886e71e79136657f8afb0eb22b22147c17102ea35b2054c28f01522a4454e836f155d0f06232845f19c10cbe1c4838315310a3e1f38a97015104762c98cb081eb50c48ec903280cb164c7284061823a018403285ff094a03d450a828e85670f041df832f1e590a3e07a811d00c201942ff9257092645ec3cc811d310e0182032c2a312420aca030c0f500c232fc030811d01ea0a3cc3184d91cfa39740328d9d26c600ec01a866680cb018408e90891d0639f430896f3092645ec290940b1c3e05a42cd8113259a307473987db00ca291a50cc46322a113660308e7d1cd2047426c8de302c650348738d9c89b301841478e5d1cfa047407a84d91b3a00ec13385170ccf42a4739428f823a0a8c490938700c2367401d8e7d0926129413692ad0dce17fc333812d226e45ec041828f09422864c39914b2fd1286690c817b1ce659fc70f46659f1e01ea09ac1351cb5018607a811d0c22074c03082b30bfe12943328a1584de1904c418aef0e56005400c988701b2308c329845708b613bc84b498b89de116a332c5ff023a18440e980610566199407a849322f6495c3ccc52f0926099c88690f5003203640c491be8ccb) (q (ReplayFast.packedGroup 6 0x2a5683e81891936099c33242e3a60e436209ac0fb1b2e03ec13d86ab05c641f465c802908c25eec09a42e381f61d3c13d86ab20fa06243f1873b0b22124c0308cc9095637ac133908705c63e3c413c1ed00f51aae3f1873b0b2209ec3a780fb00c21aac54a88630e7612642c88493104e12c4419884d155e0fd477d8766955f36d477f92f30b6e5c4464548278b2236ec4138db290c7124c5cb826f10c62d0c57f8a8903fe0a9c56b4a958e7612642c8874f04f2218c25888331056213477490d9236a124c54a93c31bca47046604a95997658646ef4827a6b2209c9e1486389262e5c137818716862bfc5448a8f03fe218c56b96ab05562962355c0fb04f6397c72d9359105a20443558efe8fc709ec3f1806120fa126473c8cc5149f00a423097bb28f11f8e13d80610fc6368a4edc49304ce181477f863d2d461bac79e47e380fe39e4743843326b2319c41685f31fc620443f186631cdd1f8e249826f24151aae2db90cc8d3b41645d545b395fe535456442e395fe3cfca33427b80c203ec3a782e30fc61cec24c859103961aac34e8cfb04f609e42588833105621bc41185b28d3b12642c884b1105a1e9434e8d9b175618141278ff131591a7624c8591096220ac4118ee9106621bc41687a50e76123c3a7806104f609e477e869d2136000412785f31fe218ecb9285b71f9e1174a3c46ab8fc61cec2c8848f0e9e396c6998d97005a1aaca1647e38b22398c69f8e791b4600b4a168389849e0944a298e6e85c70e2424c859105c633ec6cf802d292a1f8c0b08d99079a35d2171c0fb0712276c39d84990b220b8c13c84b1106620ac4268ee91dfa46d40008a4f1a76343c9e183cd1a69293e2c8942d149e607c1e68de4949f12642c8935e8b6711b47e742e39cbe54dc699427b81aa25a43a5914129aa3cfc9f3879f078a5a544a08949149e24c4483891905520b8c19283ff04f606b45ff85b293b7018424c859113b334fc422d35f1d0d0e26030849901f6164473c84b11056208c774838910590f36132860526ed0e267f18e5b079a366c91a92df033649bc6f040fb81f6033c843436f8a46211207dc36f1a720dbc07d859100c234fc39d848f0e9e2014ac8436f80c21d3c07d848f100a27641b787311d02367439d89db01a20e242368aea871339a422e812326ce266c0b88aa913d603b40bf8af11bc6158c43483891629276e7348cbf08c60984857920893b30dbc73946ab849e2d0cac846358d5612c21b7c06101f60dbc247845f2a96305a1b7c63506dd2016b5887451e7e4b9a31ac6351cf11cc6247872b031609ac76e910a86df0dbc73c873b093216447338d9b197a00949d386aba92a50b4419838b07025d1a1b7c48f0e9e1cac5d88be704d61064b5895930d563c9a07dc36f01f61cc40308d650c6b1cec37440fb8e62201407d8e690c6a39f2374c0d10dd225a231ac02d0c69273e0308e80900b39cc398c36f00c21cc440249bda2824f9cb5148099e7e2bfa402c6e901a2521469f473186de018437487308fc7165cc54473181a2521473c8e870b2254da374c0d10e9e53543a28f3f27ce19fc50f86d905b503ee15189210e9e03ea255c9b308734f2c96f436f8e9e0a8c49080fb06de0f9c25580610b2210e422f84b3105a20cc41787a5102221347b786e919f634d46388d3f1a7600a45c994570e761c042f487648dd32eac95d9705049e16dc31c86f90ece1b3c0bb873b1d0d1b3e39d8e6e86df0a8c490874f01f60dbc255ce69095632fc69c8e7d005218d60bb87011fed12ae7588d5715761c042918ae71a3d0dbe3a7806106de12ac8bd8a1e89570dbc3a7806109561d2c3a283131e521a34a4785d9161112ae1b7874f0546248403080fb1e4e45bc21c845f0eb213d462498650c0a098489e91371daa0aec921845a8873164424c84b1105a3f8c1e6ce671cea5dac69b436f80c21d3c860836f148e3d24ab5436f80c21d3c86082a3124203ec9ec86c70b22072c30883cd08723d1c3548f31234a1cc4183831f0d1a1bac37485d90956092c00f85f106de052c2ff825b14a614344ec45f1839607dc4de825a89571d3c35487310dd63d249ec824f0c6a18cc3738497096220b43d28bab095617c42868ae28be345dc69a44ab83ee26f469a44399526143422f8438879b01843a790c10546248407d93d90d9e164424c84b1105a20cc7f1884d079a098430284ab0df21aa43b287310dd60dbc39d8eaa895701843a790c115262e6c31c863d0a1a13dc35593ef0b56114a1e6c14f03ee2a4c57f86f90e765e3c75d41418a4a3c2a07dc06103f23cfc20c814122de247c0f681f721ce03eca248aae81f701840fc8f3f083205048b7891f03ee03440f6826b05460d940e5944900c23cfc1e6916f0b121be422f875909ea12640178bdd095644d439d8b1315ae284c57a85e90bb60f2c25a80fa879b5bb487343a5945e588c52c4141883209ac0fc88751e623d241a082dd02820e9428181ed03ee512455789da874b07e413584191e620d0443a83a5077208141ab8f7a874b181438a872700c20e948cd824b227a0074108821d22190506030826b08323d24a3b8f31028209cc16e8341063e21d41518f3f0df20d940e586110b22096c281850d09ee07b40fb9449079a44f44ed972b005e126422991350962173c419886f0e7619321e6c6f90b6e) (ReplayFast.packedGroup 6 0x115207fc26d24421cec2c880ab1b162fac65684ab1baa060ca8a8f8f13d6468c39b92732a5a0f6c79681c7155203fc54a487f8e761d3c6808d27034a504c6a783f7107f20f4a6a879f140520f6509910f15ad20e672c97c904ce025c668811302ce404236dce31093216446d881a524ca33441338031268239640d296df2776053c6f991810a561f62355c09d091e0184c18956121110e560898f5686df123c58d434da8e634720a5c48f1aba390474c922104da337c013811323c2380c298818301323e3c0618147029636fc1ed803b2aca071c8ee845d2c66059c24192c6839f04d42c880fb0e9e01842d3834d06de0e541fd84ff06ca1aac39d8aff0b661d2c8a094d50e8a3cfc0e746ab9d462c246a644ff885a5f2456443fb80c21b1471843958b221d3c1fd84ff0b220e541fd809d1ad63e44c1843fb8932164441f95bc86df16443a7836f1a8a38a474c84930e762bfc2d98b4304de5f221b7c5910e9e0dbc1fd84ff8e760fb657f85b30e964504a6a87451e7e0fdc0e7c3ed07c62acc36d8bcf039e281a1fdcd5d072b030c4ad436f8e9e3904693873b092609b45a18afe869b16443a783fb072a0dba0e7c19f039e0d344c787fb09fe142c41e8af310722bb21b7c4990b220dbc7518d4d1b6238c4b3381a5007612c4668883510fe1f7c8c38e5886df38942c88ac3244209b424c86ab06dd2b0e24c8591096220ac774882d1fc6230c4608d6b1a122b0c96b8c67034a354c1358d1d0be650fa1fdc59101561d3c1fd873b15fe1b243a591410e8a4f9c1f1867f0d1a281c5a38687a916007c3434b09892609bc04b8f9119a12b0e6b597131aa921fe38c92cf1be51aae24c846114e6422441585b71dd218e444586f925c237321b7cc7f19da324c249807f02d20dba1fdc4990b2236fc6ae8ebb1c823a640d2922119be42d43d987dd1dd904d624c859101f6018409a83fb16121aac362802d17fd1aae04e859100c2031c36286aa907f12c4293c4a700a61cec24c85910a4d1aae01684990d563664a4a816b305a55cc84446ab805a32d423086ab309e51e2362c73b0932164402984a70962149e4158ac326ba208c13985cf1ed64be422d43fb826a03ec43f8efb161109f624c8591096220ac4118ee90e761d3cb3381a50342010c5098d530b0a161ca9693db04fa149c36284e715ae20fc1fd87f69df71cec2478083093216443a78061096220b43d28bab049e2d0c75ec96901a611b422f8aea9b3309ac01684b1292a20b40a78811172d347e0d295c6961312642c880fb271a387243fc59100c22c2443f4bff97ba38c2584c02d093216440308b0917bb0594a4a4b9797ce4f84a544b09805a364ca16824f08be6134a3c487f893239046df876789620694aca46b39f7a05ac9be46658f4a4aea09ac59101f61d3c03085a7026a0e5639d82f595fe535479f827ba1822f3a09ac4990b2203ec030827b072a00b409a8ea3301238c209ac02d0932164409a94950d6605b40a982f4872b390474c8ebb018e05b443f8cde85eb0b9c708427b81f6018413d859100c2117c9cb8ebd1c9d09ee24c8e411b7e3aec9ac81a502da236a09ad6c71c9d03ee17a81350cca09ec15187670e7603ec3a7806102fe45b437889eb30a239a41fa8ad7072a0f442148aa906722a56074899a85eb04d413d87670e9e018454a94131cd20bd409a86650e761d9c7348b092fda40ec4f54b09831234e254ac66504f61d9c3a78061152a39a417a8e6907ea1cec56b80fd17fe27aa54ad413026b09ec3b38b09152a199407d873b172e04d46b04b979cd216349e1889b1fc655a4ab74b09952a1d9c33280fb079a502c3a786670e7601843028265165e1d2c57f8b092bfa27aa54ac66504f61d9c07d8b9717ba2a5473442f58e964504a6a87451e7e0c1433f82f517f92ffe0fa896897bb5c5c73e873b0e9e01842c6860504ca2cbc3a58aff161203f44f54b978cca09ec3b3873b1d622aec5cb8e6927865dac7f1889a972f1d9c5cb83cd02c237f25cbc6650e7603ec3a780610c0a0994597874b13d62bfc584c1f712d109ee3b3827b1cb92b0e25380530b22127c39d883310564d7443788230b9e426c22d847722991d9e07d874f00c21d9c3a593e703723daa3b3c66501f6164439d8aff26924d742e7867887172d0c544438187160e043b3466580c219947404863ad5e3592332c66501f601844318e790b22126456181351a7d2b9e6aa8d6b0e022b8e0ba902e958712c441687a5175609447374ab5927a12c24ecc177205d218ea09806101f6164424c940b13b11aae2308f768ccb0184731827bb02203ea09ac0c1210d03ee09a80fb0e9e0184355827b0e7619944318189282639a41fa987903124f9c13390872fda2b5c7c781eb0e6d218e39d874f10c609cc61189db00325f92431c74f00c2218c73483f5156a4f9ca2f8ad6956b2a3ca6a8a8a90c71d3c03088630fc7163473e46ab826a09ec33286ab0fc6367413c94131cd20fd469c869d84a21a72557c74b27ce50923f1c6ab0cca04d46ce87e31cd234e454ad1211cf91f8e69c8e7d079a4af46f146ab826a39ca332c0fb026a397213dc9cf026b09ec3a780610b221f8c39d86ab282604d43328d9907ea16842d94665a82641f40c484990b2209e417184b1106620ac3f68ee9246a46d40cd8a9507ea0ac464c824f0cc9))) (q (q (ReplayFast.packedGroup 6 0xfdc2d9438980c23ad424f8c45054624845d886030c02566c6fe8f4d22a904d6088859501f61d3c2d3813509fe044407f81351cd20fdc07d874f0b4e165403084e7092609b45a183891d8e1cec5668fa91b8606948878a0887131d3c0308e6907ee16541c4816f244201846738395872a3ea46e344e787da044407f81351cd20fdc07d874f0b4e165403083890b2a01847638d650a4605bc380896e87db03fc7394395834a222c8ed9180826b03fc08880fb0e9e169c09a8061072a0fb439d8595155e2bfa1f6c59500c23b1c29188630a4605a4bdd9468872b16543a78e931d6a0ff41c4c73b0b6504d607d874f0b4e04442ca80ff00c209ac1b7873b1d8e3ad41c48d650926488409a43898a461654b57436f8e9e16cc57f83e71e7e4f9c5e7970105a9052e7f68bb6826b0a8c49080611d8e3174673852302d251bc7739469108211742db8ee92aea222c2748f7d1b8d044607d8e1f01ff03ec3a78061015603fc1518135092604441fe814b0e760fb42d3836f31062a54b58830b062e10bc56b436f885a0e220a5c0ff022204d4151859101f61d3c0a5839506de129c249860504ce157c31e436f86de13fa1cac0ff02220ff409a84930546164407d874f00c2169c46088c309fe2b241378f69072a2f5c4168fe31fda27c4503819f28de38421cac4990b223aec291943b02d23e320a5c0ff02220ff409a82a30b2203ec3a780610296169c43f842d129203640188bd7106a1f7cbe7819f034a36046db818304fb059c4e9414b80c213fc4ad8ac901b23da438c931f140e067c0d28d80822316440a5811104f90dceb5887450dde121a13ec14b0e7603ec09a80ff05461644055874f00c209f41b985a710fe0e541fa8d8904f224bc655846d26920fee419882b10de208c7e74395854610b4249838995ae099c5a1437389261d3c2d98aff151a0fd45a1827904de362213ec2a301f61d3c0308d8b17d609e454685a7152a10b47488ad727ce2a2a0a5c0fb026a03fc15184990b2202ac3a780611c822fe40a5827d152a10b471c83f5129202fc5278cb484fb01842d38e4f093212c44ad882d017e204432a8cb4829701845fc8493054612642c880ab0e9e052c54a842d1c720fd4564894901b200c43028267237e158431e414b80c2364c03f82a30e9e169c727895b0a460364018814b085a073e4e38e388297124c137979f2bf104d607f82a301f61d3c0308135091e052c1fe827d039e1ceca09842d06e3201456b41cf97ae20d43ef882d0f4a0a8c1fe81cf091e16443a7806106e6129c1c49413085a35544a494bb01b6347423685311efa2b0424384f709da0dc4b5886271e4d0e263a785b309fe2b2439c872b2b12291468e833b033e10bc1ea8a0686e70e245d5427d81f603fc151813500c2052c1fe81cf04fa0c462938bd684fb4e446ae41cf8b221d3c0308c1b01ae25247b4842d29aa59cc395896512d2241c27b857d12ad052e24c85910296073c13e81111a5d09f696489fc839f16440888e4082970a8c24c85910e9e035c0a584b1105a1e944fe8d2f19f21cec13c896927ce24c20a5cd271b16390417f827906224d2209ac0ff0546164407d874f00c2169c60d813517ae0fb4416873b0f4a3f8c0a58f8b28de35aa0a5cd5d231e3aea09ac5911c4a0446293934881ff03ec055874f00c204d40e7848f01fe04440a5827d072a1cec1b98c0115290e561ca827d091e12642c880ab0e9e018461c8a9510710e5613e848f0e9e018436d887f0e760dce72c842d2f922b5c3a591412d623cfc182863723220dca13ec3fb00c238c46c3887f1cb2099c39d848f0e9e2d0c5798a8882971d3c0308d4d0e761b146918cfd01ae347a088c1111f52052a0e6c0c7094e2b94443829905124a44184823505b9052e07d8135039e03fc088814b0d8a1aaa0a5c0610d8a34ba088c0ff039e123c07d80ab0e9e01840a5922104da2d0c1ca873b0222280c13e83f7107a2b5c0cf81a514da266c0e689eb0306044c641427d8b221cec57f827d191611840898aeb0a1e266a13ec591034a09f49328b308223164439d8aff119209b45449221086602ac5018ac315e62e545cc8c85005e118460b8aeb105a20ac286850f0a0213d440885291626266c5788af5087e1a7c2dc8111099620ec2734af38b221264258873b106620ac426882307024b7c4f581831ba92b0e24c8d89195600a423092652dde4afcb9880eb030627aa501d8832f122a54241801513910e5691084990b223894258882d105620d44088ee90fbe280c56183f715e60e546494af3834a0d32561cdb71116335a501c26d2f1206340118b96829703fc0e7813501f6052a1b9c3f706e50fb62c8874f07d9052e130874f00c2052c2478b430e763af20a5c4990b2234bc68484b12cce06944168835000220443ef814b1aaa0d360b39180829710cc1358bb1172e17cc0c2834c81ff073c09a859101f602ac3a7806102961cec07f8d451c5230ac54a842d2f922b5c8a0879f140651b40cf8dea952b620c0c6826f24fa52a243fcaef031a09bcb6f80d881ff018407d8591026a073c0a586c500c203ec2c88135039e052c39d848f01561d3c43f922104da2d0c57f80ff152a2b0c1fb883d03364fcc5a34ac39b66334c0d281131426266ca969544952b09b4c41978917ce0634a5484830c06180400a90370a02) (ReplayFast.packedGroup 6 0x184077873b05ea169c26d81190aa61584b0080610e9e3cfc07f8969212a034cb8d84a72979046607f874f0b4e4254245806102321d2cb5894d527ce2d0c1898f290c6e09b489f84c305b5046607f874f091601841b7896908263c9a077c1ef023218440e980ff0e9e018413d8f3f03aa169c2a985610ab64254b0082cb05ba0bdc1b3895511ee03bc49b436781a6385c392848b178656741c98f050b7e007c7f480af0c610b7607f9095123e479406942cb89163d24b2682dd064a034c31994bd01620b520eac59112b607541b38afb22de0b2c52185ed08d22b6a1b3c74f10ea3cc4550834109b6263c0768aec83ab16444ad86f90c22074c3a781d522de0b2453e82f7154239bc7438387205d07566248f470df21b1c43a86a91e62593434c8aa106822b24375898f15660d9c71c81d51d5d09ee03080ff03de1644245874f04f6169c84a8407096a1d2cb5894d516860c4c31b8a1f04da44fc261c67901a512d63a7859104f6101c793848b12ca104e1649450880f136c245832509ee14342e084471ea60054183913f08b109ee3a782f504b61ce4522833b04f619521cfd6fb16c217045d0436981ee25a20f7c1ef0e7616441b442dd89163d24b2682dd0c660c9217ac74f05e90da6151874f00c20da42038f3f12d2168407bc1ff15ae07dc4f5874f01ee0df41b58aa9157a1ad41cf440780c20da437480ff09161d3c1b784070e965ac41898f290c6e44fc2348a50880f25a40ff8f2686df430443a85110a062aa44cd80ed15e10da63a7836f101209ea192c5030a1a111218fc0ff0e9e0184793874b27ce0c4c18282db22a608d212dc74f04b507be13081ee857f12642c88061156a2b9a13dc74f12b60b2412dc27b152507be07f81190b2218440e9806103de1684245874f1686071439282a30c2229f457f895b178616fc12d82f703ea2a844ee83870d9d096e4ad874f09b21b1c43a8f5320e2501c7f38305063e2d4c2f841ef80c203fc08c914b09161d3c5a181c50df20b945e1848b0b22072c0e2874f04b61be42e0859b1e7a07bc24086eb057d0b966b58ae31aa90afe2be814f029230f20f7c74f03da07bc5dc891e84b70a8c3a7861114fa256c5e18f3d0dd62accb5182bf05762b245218369064a096a0e2c48b28a104662c8861103a603fc24584370e9e01841b2826b16860464172873b06de169c29c872b17622f9c26d8edd162a1704a5484c315e21a8c79381c507322aa455e86e10e16224440180ed09a6266c25a84f915e90b9608c80ff09161d3c030826b1686164430881d30d3e1cac5d88be705ca3b745cd85c1212a136ca549155031a130c7938965080e104c15f80d31c2e46948f38bb513e1130e36384f70a1a469426180172c251a7e08c80ff09161d3c030826b1686169c2c8895b04d61d3c1ff8413057e1954522839b2d4519565b08f310b8218e21ffc59115fe1d3c5648a9309b21d543938f530682263c7128e8703ab0754817411981fe018432a82a306ca122c3a7826b1686106439d859106de25a407bcad7039607dc0fe81ed13d6266c5098327079603dc1ff88070f8a046407480eb15522bc419a850105f21d6402d83a48cab12642c880ff00c2452c69f80610e6221122aec55d0afb40bc743455f8b822d822aec0fd1ad6057468e438982d60e221b8c02906e1139e2ce819d11de56ba1c4c02d2ec50dc6230947885cb1cac52286c702690736b2292ba826b123c395826b17623b7480b411188be2b6a07fc0fb0e9e03fc0888135039a0dc4172842d07120fb61338395830614c424796df01323e3c06c8737015e47a21c4c74f2f9239a4133848f0e9e01845a194710b2a3a7c70594e90e8d0b9639582e5152a1b1c3a7830b062e1b242178f2686e303fc07d8111026a07341f6838928261d3cbe4842d0e76123c0308370871316543a780611d3e316c62e8d6507fa0e24705853109ce0e541278bab0abe1ea4734842d0fba05ac8c981e1033615f42ae91412d624f9cb3d455d8e9e253c4eb86af0aba3c9c56293d901da2a7a2becacd2d623cfc4144395891e01845a183951cd210b41288a7489cf018474f83891c160ff462e8c5b0b2a1d3c273824f17561ea43ee855f1cd210b40b591930afa19544a489d3158e1abc27b96248cab1d3c27f455fa2aa49f4c3e44e787fa1d3c1ca8e69085a09445384395891e1cac8aa81851fe218e4a4386b723490e2696c8f391f2d073609a848f0222165407f80fb0e9e0184a098e6907ee0e24910826d072a1cec27380c3243e026400a81830399139e247806104da2d0c73484e70a62060c7c798890e6e54b49ed89d714ea0e1c54f44e79cd201840b38bb7038219542af439599ce059c1ca4389826a03ec07f811107121a7c27386ab8a624792273c26109cd16ce44f888689cf504c0308e6909ce1cec1fb848f0b2a1d3c35580610b651aae0308b43159a4a44aa3469f80c203fc0888135071203eca098e6909ce1cec1fb874f04c2123c0308b43107a06946ce4655891e2d0c4d4856128a1189e27285cf08b1157e5db81c10abe53544ff455f976e070450444e787ee16546b2816b0d66371c0638ce725761ea43ee904c8713044407f874f01f6165409a80611d6a1cec1c48e6907ee139c2af85b3aef219e22afcdb9034a20fa273c0ff02221d3c2ca813500c23ad439d83891cd2)) (q (ReplayFast.packedGroup 6 0x182c1ff98011f290ffe3058f950536215c00e804f0c5e48e47e643c7849e094cb708e68866700cc849844b08f6432c7d542f986660be403b43ab93ce2ae4afb8349078e2b4a1cfc2551a710e2e3c3847b0a0d0e1e23784a50c162f444b68fab2e0e3e6a1bdc03124650de623483759db24c6c468836f8b5643c21b4c243047a57d4243434189da13cc4c74331893a4d7a196c46d0e46240420b840b12d90ca62348ae5064b243cb8d431f88d25022172c02b2b6d0b7637384ed0efa1bb425c848685570eb43c3425b8bea09e425188671e2e177c32441fb894a02347ee41f988d23df20e7c46b276104660f780ef01fe122c21b874f00c2169c0e581cf0e76046479f81f9057e0164019846f0246111c575899b0a0613b45898af5065a03e43e3881d08cd07e6151874f03de04640308f3f039e1cec1b485a6823303bc07f848b0e9e018408c81f91cd207ec3a591412d625354182863723222ff446f87e51d3507e6030874f023207bc07f85a701de07ec3a594d521820c34189830503f208c47a8986306e907ee3a78119039e1cec0f780ff0b4e03bc24582bf006611bc22381498a06075208cc1cf03de1d3c2d381cb01fe03bc24580610c22452c3cc8e6902321d2c8a096b129aa1d143cf90c10dde0c1431b831f232207dc1948149138104663a785a7023207520f7c0ef01fe1d3c03081fb04b607bc39d82ab1e7e425415fc23330c62962155c0610e9e0bd407f848b05561d14377893483df096c030874f03f603bc07f8c5b18ba3a7c15f85951c92425426d8ce7121a07bc11382331cd23cfc52c83f505971d5c517964d14a90afe0308e9f0e9e03fc165872b1cd20fd4564909519ce3c7c1138a4283f703fc0fd82bf244209b48a580351a8641e40a782dd0ac62f9216ec0ef0e9e01842f782dd0e760bd216ec0611d8e339c7248dc700764c4215fc0ef139e1cec15f85951c3e03bc0fd825b01fe01843a78f3f139e1cec39589690dd2032416e8e6918f2340ca0397851a2d0b7607780ff1b3a32fca0389c31bc50afe03082f483f703fc151869100c2073c39d825b05ea0aac36481fa85571d3c58a87610eba2b5c1cf8b1284b7073c39d80ef00c21f8c17a41fb89b607be24593351741073e07789ce82331cec3a7836e81ef122c89140ef823203fc3a781cf01de03dc31982391f0607dc60e40f7806a5b542808ed881df073c030874f02323cfc07780ff091603dc2d3872b212a10b411980db1292247c48c97c910ea0c9450a863306f503de0e780610e9e046479f80ef01fe07bc0fd873b12d207dc0fe89eb1336168407b8a6101d22aa207bc0610e9e3cfc0ff8ad701ee08cc1b783f52cc60e920fdc1ef039e046437c80ef0b4212642c88061057e0b949af981e83df073c030874f02323cfc37c80ef01fe122c395871503de1cec4b4836f01ee07fc0fb81fd21ce2b5c4cd80e915520ed41c582a705562a3c1d28217066107be30881d3091601842ae817d03f608cc0f7891911ee5fdcb4f81731a9907ee1b3846f0d9a1b2ca9741ef81aa19e402984a708d218b422a8f1b09da11120e7c0610e9e046479f80ef0b2203fc17a895b0e7607bc0fd81cf006a1cacafc83b107fd07ee03080cb0466290cbfb8e6283df01842c882f50e76256c3a781191e7e03bc07f81ef01b6306c02381fb039f13fc21681cf1c6107ee3a7872b03f645bc1d889dd1c4a3a1c0b68d3e83f73d2479883412df907be030859105ea1cec4ad874f02323cfc07780ff05ba07ec84a874f03de0de457d916f0b7e3c7c57b85e9148507ee03080ff0b2203bc08c874f1e7e256c17a873b05ba31241bc838722de07d40fd82f704b50e1e0198f490f1d0de63a781ef15f645bc78e8f1f0bb2290c2f18af885bb18440e9874f0e2a0b7436381ef06cf625c90b983485bb45bc1d883ab03f6096e4ee8aa101d2263a0f7cf49148611a4bfb82dd15b50466030859102321cec17a80ef01fe122c3a781ef04b60de421685a706ce136c13d8f2716860dcc04795e086f303fc030827b09161d3c0ea874b22825ac4a6a8b4306260c1431b8367011e464411880cb06f2598c1baca2f14aa1d7c52b425b81fe1d3c030825b085a169c1b3909501b5096e07f874f00c20dbc0ea94d527ce1e7c7b589c483df01842c881190e760bd407f874f03de00d4bf293410b4d07be030859102321cec17a80ef01fe1d3c0f785a7212a0dbc06d85c883df01842c881190e760bd43a7836f155e07520e2c74f05ea096c39c91a714890466077859101fe1d3c03081ef0232071421685a7212a0d9cb2b80da86cf1d3c50f90c1148d071603080ff0b2203bc0f78119038a168407f874f00c209ec0ea93e713b509ee281850d2635071603080ff0b2203bc0f78119038a093c2d082be82331d3c12d8119085907be2c880ff09161d3c03081ef006a09bcbf29341168618e42d38a930abe29120f7c0ef01fe01840f7827b212a036c11984691232254cbfb82dd88ca3342165c74f15fa0bd412d8751073e2bea13dc0ff0b2201842d0811883df03bc2c880ff0e9e01840f785a715fa0bd412d895b0ea2036c8d38afa83df164430881d301fe122c3a7806103f204642348f7d094e13dc1b981d59e4e07fc4b2411989161d3c57e82f504b6256c3a8873903d62bec1ba96fb16c213ec2e0844481df07bc2c880ff0e9e) (ReplayFast.packedGroup 6 0x13042434413a9e62ca47af41cf82d2582a07cc4130066484407c81cf1a7503e60e780f90826038c29c84b50ab7035c2ad9118896b148c071858b082611ac02681cf09325d6c46884e50b9e4d644158823096a5f8469f45c9aeb613ac1398e17055e088c91696648ab7035c019862f0807156c60d41cf882600cc90880e301f209547718f5b105a2f5c710410b8b260b9207cc0e308263d440e780590932048c08584b110563ba407c8253156235042f68cfa81f300cc3c78223093212c441987ed055e0ad41e4882b1046048c84a81cb00b2100c07c8d3a880716946a040f9931e29f4193827106ca100c2aa8807289a1f1407c410b80661e3c091909508d6073c24c85890b1658ac5be8d6d0b920c14211951b0dae13a428f87870f0a451c5e8810a8bdb10742d28ac9131e0a9c2aa8d528b933d4421b983300fe42545be80330f1e088c1c38d6b0bea2e8c13c800f055e49543f485730fe90e2e24c82e4839f1264172858b212a3a24237860d00660954877858b0b121e3c1118f5100b23d543d587ed055e0ad413983e7039e0e2c78b95ba839f1624026812308de073a1c5c04d212a09546e68f55005617d43d58fa710ca1fb437c9207056a16dc1f3900507163dfa209c0e30b9217b406d8413063e3202209c0db114e22a424c8469063e31bc2c98bd712b620b4415859f104631ec291841325d64e8463f85f318d612940d288e08c5f164cbc345f18a6212248e645ed81c6172406d85ed04aa1264234895308ca32dc2c994192b6e33bc01192108bdb095449480ab08d209c418f85ed2e36167cc1187230b6e256c0a783ad2762164c8f68cb48bdb12646539419198104762c5811c8b9317246a085c901c6331c2bbc4990aed177e7be95191ed5172607184690b4a08cc2e4940709b65c6c3b98271156224a450d80d5044e61c44688df921963ec44dd45c988d216942e4823330e228ec521858b08ca31ea2e4c2331dc616beb4f8a3b08ca330208fc29d023d166e0ba960a8afb1c0c571457784aa150225dc465191d12de3c391450f09008602684bb096e3d0401045758226406a2b1c5a303161074233917f0ee5038e0718e7e8abf042c3c241cf870e073c2528bd120661b5c33084e90abb042c28f455b8a0a2b7423d90928aa71b5c53f42dd9c2e2dac16e436fa2820ef215fc7112761047e08f93b0824f05f447b411f9efa4d34274871081c7038cc318233023e11a41b793f91db24c6c87886890d2a16ac2ad8a510b4a1b5c2788127148211642bb857523b227d41f182be86df038cc318233023e0e7c50d827106de136ca03818b0ee626c407e8d6686df047c0718e8330c608cc234839f143609c42d281271cfa154c51f9189094e014c468850706de2f4a2adcec922ca39a4399870314ad154e2a2854313620edc52b449782ee125a26cc0cb0755125e9b0907688cf168c3919758820b1a0c7a240e3823e4bcc2338bd10066047c3c7804d1ea2125c26b846f073e0414802847b08fa1154283938109d6008407184d914ee2a142f38a82820b11bc3068bd100661e3c0268f51214616bc2d5952f1f56041424091c909b309c41ab8fff2c4e45a2233c39f0066047c3c7804d212a11bc0918497098a13649fd8059086e43c4802847b1f3e3eac2838ed505f2154c5328a8314ee262454286a508ce5874b9b455384e23a0c26b912d083a1c44bd6450baa364f2226cc5890b4a359ca108ec8892f125c08f44c394fa27e42bc8a88892f11bc09183330a3e169474141278466618c521411f823e049c234931b09be3b6424684971c9632bc5f98bef044e0b7406c84c285bb129c0298f7d11a2141c27684f30b560b7428e449788d24c6c76c848d006a125c06c8c36892f137c90884691c2e129c0298b6b1efa234428384f30b5644b416e8ce90bde044c1a0411f824e0eac08f8e1e8757123484990051de659ba09cc48d08d600d45e890f2823f049c246909308d6401401a811f02725994279952f0b5643ca09cc127091a4014235804d2d8a049c2468f83212613c4235848d2126401443c804d006a3fac6ce85ab2146069409c8a0514221784507411f891a424c26b846b200a1adc0268973006a023c1d59665023e13cc7a0952f2066008436585ab1e365fe407143ab849e11ac84a848d2126401443c82231fd62f442d5952f1f5613b424b8d9d034a495413c8ec702d2163c4ee42ab834a210a112c1c1140d049e09380db186d049e69c9095024e131412a82251c962fbc722852302e63d5497887a90b123c1ca0083210df239a41d580d7223224a447b850b05550eae235804d094e5d6c468850709e613aca558787291a5992112c127098a095425c8e7c824f09541d580d7044a392c722846b009a424c23d845509ca3eac019844b0b6e3e7c0b98f5510da1e8c23985f5104639241c397e12196049c91d43aba12611ec019846b08963bcc96a422581ae11ac026909308f611542728fab0066112c2db825500b210dc0b28f5510da1eac3d184730bea21943f68ee51046188411287470b561714865869b0756119c56c8e7d1d02150cbf043ab9036207c3fc88830d7e2a144f3827107420d941d544d3844e130e11989188973148c0b6858f25dd12d624f8823104a16048699650882717d445491fc8817009499744078bde256a1ffc3ff1f2a203414d89f287ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126422f8d3d005a0ecc95f95252e751c2e642819f19051bb618b93fb1a4a0a721b7c33506dd1ba613c8ed68dcf00ecb3346e180024572352cf4f10160c3491489be8d47056c44e4633a9ee052a282c273278901ee09185a102fe01ec6298f4f1fea49421eec271156224a21e3c0e914c90e160748aa486fb0e141be8a8714ca1c6c17d43ab8336314c1d58f35151215e42d08a7c8757066c629817f1776168c53e857915120f748a08f4f08da108c4b6414b9cfe052c1e383aa89c312449188183002e026493987372a5a141418c822f223a4124270455f9f66141408192b88a0b071c98f96950a090f1e07180f902960f1c741450587be0aa2270c23d05510f1e03384310b76157c1e385051cd213844f281671c3d13860c181c1176e13844824505892216ec218859f0e464a1c0e08bb71415052e319806701f241f40a58d671b9200b499b87ab10ca09542dd86211ec21be426285a10ad221a481c414b81c603e42dd843120fa0e7c54182710ee613147b08d3881f3038c0a585051d723b0475986a30d4a36f43708e3f01f23372370ceb30b4a33742c5846512b603049b68d5a8db71194b3646a59d661a8c35246cfa1b2498c9a446a5986a3372351ceb30d4a36f4759846d1d72162c24c8523096220ac41193a1017e1a8a352ceb90b16126429186a51c7e06943098ebf094a12c441586cf2ca51a9675c858b09324bcc351d35f1ab514160a585051d0918563d280eb2575184ebb393488a0b14142aac4992f49143e9dc85548a0b39fc0a5c0e30d4a39d40a586a501c6141430986a326b220cc3f6882d0b1608cc2188cbd044e246445888b3149a290c06c92eb2d2e185450d82b5011e2c9c27cc50f09f23df2367c5f311c11a8e01892331b364d64415852309323cbc73c846d26b220ac25293fd1c39184e0a586a501c6141430986a30d7f08cc2188cbd044e246452680c10ed51a8e06588a9114e319c01893650d45184e0a586a50a0a4bcc07193591056148c24c8f2f1dd2162c1198e790862182c2528cbd044e00ec5268a431166028c2a382730c26198473d876d14ad1a8e2c5895b0862258c30986a312cd1a96a7b814a8d471694399469f89325af21f0d2d71bd1052e071814b1ce50eae07183e130c608cc21883aa8d131fbc42391508297052c319c0e330c608cc21885bb1499052e0718e73029639f2155c1512625052e033850501c64bcc155814b25e60aac21885bb1c3e3fb40d281c114150aae6ce8e690556387a0a5cd8d0b1e3fb40a592cf1af918c60718e728a0b18cc318850501c61a0e2368431263118ce0718d370a0a038c7718e748c63038c31893552a2118c60718d3701c6141424c862f0b1639d2317d5b7004a32f22f6c58b0932256c2d28b811901141669c80e30a0a39ca2afd6e92a21141673e839f0b762c3225ac4b51e5d13062dd8894875716ec48b412782e6049a11fc4c5039d03e6260935881c703e4071855f047e00d4908846b0756032c2e4848d212641d43188fea847f157c01a921101c603e411f85c90abe11a498d8ed90d6e00d424685051efa0b741a08e55022633ca282c5c92636131406c8f2312a6256c0a782330a0a582c48c88e300b633aa11fc55f01f2038c234823f19e6089c232802712a649740608dd2847f16941198b91047e290a2afc55f212a17b407c80db0d3d17b607c855f09b65c6c23485a10d3e035446885ab219647fc28f81f10ad117262c585931c99157e2f680f901c6157c319855b1a5a35a49ac882b104620cc3f685230c5e11ac0268c5509325d6c25388d10bbe139432c94751a361724127973b06ae04bcb0b46338abe038c07c863327223932319c0e301f2162c24c86548abf17b407180f918aa157c6b4935910563ba42c58f511a0e35c4235803302461e3c2d2898f0c6639b40ba960b098a03b49a993dd154118ce6b885a50246263c5c1805906ca107415f8ac91ade155491a455f9dc63a121c3c1230b1211ac02684a520662f441c38fab09d2108c36b844f0abe4ec215fc04d20662f4427482be8bdb038c07c85ed093218cc736868301aa1a2435286a3096220b441587a51dd24ee435f468381f2038c31985ed0d0639b424c84b1105a1e943678d6919d609447e446cf9cda4ee463e8d710d931194362c4690b4a2b6a319c0f90c66035434f46bf9a5a31f44458d068d5f45cc07a82068d4b35a467593731b951a8e2d2895a8d3f08cc5c889188d1335c467993731ba518ce2f680f901c618cc341c0db093212c4415846910464e844a9852308ca33aa32ad35f1d0918ce07184990bda12c441588231c2e03e462a846911a23df427284eb0c66177ca26821f06ca0a5c82b9271082a08cc5c88a3b130e28bc23285548c6703e474245ed81c603e411fc58b1d0903e607c8035242203e4246823f200a424c35b846b01c617b42e286318b5654bc27684f115b62be42f08afa8bdb0eac065858b0b263882260c82f1ede1302001c003000e319a260c22708ca4e6211fc0f9006a484411f44b5911a15ec91a423f81f2038c11f84c101b23c8c0a7846926361314b0584b4898303e426080e28b5f094cba844c1a2ca11a476c931b0b6e131425a858b09821c0ca798fa30a9113061199663307639c225ac2330b5d08fe1bc80f88477014c2538035091a030404a823915ca221c11f81b70476) (q (ReplayFast.packedGroup 6 0x38ea7b80e284fb00bc0ad80dd179a408c369425b88c2423a071c0491a8e4c2473280e317561e9c409825b1e1e332a12dce5900ce36ac6a386311bda05fc98485a3009a2eac3d58865186624842dd885d07d63d8422e8e9f098a40cc2b484e917a24e8a0a5d4eb1755038e02480e3025a3964a658d231a9205bc07c412d9cb23a6c6a38e2b0a464c242c7849681c7019c0248e6501c6052c0968e59299633f46a48d110b1619ec4209502846f4c240e4c5230b16125a0a5c04901c64d540a585ed1a91052e24c8e5926122f7c0978ccc825b038c21b849500ce3964490812d02965cf46d68ea919f9052e03f84331cb204b40a585f518ce4c146a4414b9d463534097c70313b104b630584a5214e04b42998535009a1694091846d17a240cc790838f09d63e8436a8ffb0aba1e1a07cc703205d038e72c8e9b1a8e05dc016930901161ea478387ee8093038c0a580491ced027e0159494812f05c412d4049829603e40718049012e027c1a3812f0392390c6708fed23c238120e4ce1d17ae20b42c9849904c61c8cbaa859f0a4223044618afd14fa185c3fa412f813e0124071814b068e03e404b81c9178208dc0978e431c0a39c42c997d317ad04be70e8593025e5d5c2cf8a7d011e256a097c49117ae20d43ef882b1046164c70b84990b3e08f446084a700a64084290812f06da3aaca5d8e02847b167c5704237813e025c024814b01f2038c0c182371c8610b4b1e827d1ce108de11b81c8843314c410c42378a62385c10cc491094e4084a3041c981b213841a7409f81f2025c0a580e3013e39ec2d18723083a1e0c24893df0312098c046914116d9027e071814b1cf6038c024814b01f2025c2489757197a07ec35f90311cf1025e024814b01f2038c1a3809701b6027c6af8d270b260fe204fc0e3029601241a3809701f2095404f80db1152126431783ff2b4a164c7208bc90ae211742e788d0813f036c1a7855f0432027c0e48d271a9e2f5c1f9850515c90726454849903922674044845d0f4a20b45eb8cad00a623440128f950b9e15c472041c992522b94139823d12823d543d587a50fda20b41588bd706d638ca04fc09f1a4e31dc3738d00813f3d541c587a50b2620b465693af1b15025e1a384990092052c07c80e3013e025c11b8ce11abe009412a81c8846f1dcc23384a700a6141a04bc347093201240a580e30432025c6708d5f004a07261e08bc8812f0724071814b013e0d1c02480f90b460c5c63b8d15010214ac04b8d5d065a014c253914305260a5c6ae8b7116ea49c411b914714d2079c999423798ee08dc2328227116642da196d72d06590db646188e4865b345429580811156119485b431781f20724071814b013e0d1c02485a30432126404b8317029e2674044845d0f561fb4437832d110e2b9446881e304e6173c47182af21ca5c8a196c45d1c2e29a40f284a711a23dac2e7821f096e09cc14b90e51896154a18bc2192e5a096e13889ba8393027c1a384990092052c07c80e302fe14c40d98c4d039233846af8e711e6a00940b889eb2b6e15e44d241c9a9f2006c298817f189a06cc10c85a306c20d74828874d098608f47b5409f868e01240a580f901c6035412d8317013e33846af8e051b82503c82a409f8316168c391841d040e027c3c183e303910c5e06a84990ac633846af8dc120aa1e8c77492231f65096e02480d507b9090e437825a812f0a6ca7e880c80e3054c5838df480930d1c0a580f901c6012412180bf092241f4b06907b012e053c0c6824f2c7202fc45388a9062e164c5eb8833106a1fb43ef84a700e10c5e24c8dd51c8214acb4b923e848701241a3814b01f2038c12184992b4a38742c995b71a6d090e06283dd23620dba024c32d006203e49de834701f20cb483e84910296038cbab804903822d1c1a789f9011e269412183171b1636cc0aa8d7a862f5d5c83e8499062e12c441588351dd21f7c91a8e411c0652c47554317a0fa164c5b342438c16129485384310a42282c3b596970b262f5c470882a80930d1c19680f920fa052c071836d0092390c6e087271d85012601893bb0a62060c856804920fa02ac1219049038e0c5c1f183db07be49cc12680e1203e1c6c84286ad0efd090e83e8031277614c40c1836d01561244a36873706c20d74121801b01c2121c2cf837c875748d42bd8f2e86fb00c49b481830a6212442b5871b08da10c437686990b6a175422893b50a1601da1b6c60b24ad0cb61a3814b01f214e4071836d065a02ac06b83dd12520d941a7812b0a6206148568fb306ae4ae447b894101c2037c0e38317078a0f7c1a48fff208a1ff438b869b11263ccc4b3434f83822d1c483432d869e0cb41b7ce7b0316168c391841d08ce0dbc3c1432d869e39ec44b832c86db095469b434f9a6e0f74138975700b20df41a78a7d0b4639ea1a7d757069e36cc4348df4869f5d5c45b88b509325cb404489bb0f561e8c0f281f503e221944fc8a71131215cc2bc83cb07de4abc3cb8a890f8617dc83287f914d60db41a7862103521daa1bec3dd04e25d5c0bf83ab137627e40f5970b2eae09c45388e6702fe0df44dd4631a61e1e8c5e343478c62052e03386331b42052c3198715068d1cc6b9d97fe868f0d1c66147158c663a340a5863301f21c54236859f0222164c71147278b26184a38ace8d20fa) (ReplayFast.packedGroup 6 0x3e602480971d3a39946a580f91c5e047c09c8ccf01b6235c6f8823d0b3e136c7868730847b3a742c996e306de3a5a09cce9d1c5e164c84a8e972dd2167c236845f12a103e604b80491cca047c49080f9212a0df4b9d823c81f33a742d18d4b09325b8c74b80f9199e4d541be8139138637c209cce591a9600b40bf949904b503e674b85a3009a117c07c8e59027247dc6f8413988da048c0bf8e5912ee4c8208fc049012e3a747508ee31a95025e09c809706f2047a112c19f0e8e40647764139812e047cb2b8049044a0d3c6d682371c5a2a6404b811f0272333406c803b02263c8c0a791dc8273012411b8e2d1532025c08f84691db216dc0d281391d462f5cb3385f50dc620b44158835001e2c5c1278f6d0fbe37bc7c187890302053c72c838303b90d3e08f8097009208dc112834f023e025c1e7c469078308fc98d434f878203641a743c1953211a498d84c51db216dc09c8e3106db1b8c1b6960a844b047c11b8097009230c46168e2b1d3636ac16e8e691b561284291858f08d24c6c26281690a964854420800f27fa0f042528e9e84333fb472c411f8092399404b8237023e39741ee83e31d2a167c1128cc9079e08648f08dea843330ac10c43cf8b2603644ad42258b260dec6d481a506f6167c1e7822487c70124a7b8e5c879f12442cf81830a622f8c72c816713b9047e11b80970092047c1e780671c52019c1bd8cc90932148c9d2882b105e3dbc1f18e99001226021f1c499274a20ac41180532f610f3e0248097046e047c1e78e5907ba0f8c1f88da92cce003c1f743f188661a7cb9e8e511fda35da1f7c5230b1601fc47292d729c90f8e1f183ef1b52395c66443ef89321a7ca698c8887c7129424c846d07c636a49fe88ce87c71a7c6cb43dda9ee38a21e7c703079e361c0b7902e879f1c0c2c584990a460f3c99e8fe325310f3e03f8e290866239471883cf170232a21e7ce2908da2f4422f85bb15d2547c56f411f9c563a4c0338dab09423a4c2198c2d1862148c16e8e69079e13941e08e9f2eba047c66543c19b560bb43db87d307810f3e0d284a1185e213c42a87cb0f6e0f0644794f085bb12842c78523267a0b7442085f52ca50b760d28523267a05bc420884b1dd2208cb2987df23aa068405285850bee0774021873f079e0fc211bc0970092399416e823687174a544168f6d1fc6162c291854d1402053c2628f83261a093c841436d849e5a2a16ec03505ba484472f42dd9cba162c36482dc863f5a7480642dd806a11a498d848d1db2137c16e84d9191201fc234931b1db2162c29185a506da3344362823321e2290c2e985e515f1026e0c4809a846f08dc0248e5b1cba537c65c42bf8182221c8b98f88846f4bcc04b411f952e00eca898ee922ba53c204bc0491cca08dc08f80971a460afc06d8c7307160c7c6a2438b80ce1184196c9af19f90afe6918593093212c44158823106621bc4168fe308da0afc6a2982f212a148c2ad975b0bbe234427282730b9e15fc8728739101a353215fcd230b26019c60d859f28de352204bc11f046e025c0248e65065a0afa1b7c1a524c90afe06d82bf0e46167c1b7848909b611a4908971b23d60054240845708aa432c275844f0f0e105c094436f89320dbc2c9895a857f0afc1a7846900065024666434f88d2502465442bf857e1264001834e857f38a47168ca9005a118415f432d823e08dc0248e6509320cb41c59095153247ec9c68e2c8717019c1c3c499271e38a2001c16d0b261264a0c9495205e185c001432d81ae0cb4019909522322a64201432d89320cb42cf836f0b26306a1b7d12f1c510cb624c8a9923f652e474a42bf8b76520a08fc2bf046e126404b80491cca0df41968d490b160e1c6a2846906fa35242c585230b4a1074490838b023e23041b7438b8b165c3a1c3cb8118e50df63b9846701c6141c2b1805301a90cb6024832d046d0dae32b8e94869f44bc74a42bf846e025c02489211cca0d3c1b590951ea211ac6a48cfd0a46162c03f8b69083a169415f836f918623946a6436b869e24846a2806719fa01fc0268b69083a169423682bf1a9a17d41b580f98ee603e4233436b9a8a10cc6a4845f2bbd0d3e19680e308ce1dcc0268506865b3b8c72f42378092397207cc50701c711ec24093de812f012473280e301f2397404b823701b634cc98497fe846f396484a8d45068e38a204bc09701f2397411b8d3312424c2411ec4890b46136c234971b0a2a41b4138892901aa23442d590cb047a07c428e42378932351466493090a81025e07c9095012d04b63658458812f35149848097018a5ffa04bcd4501f239646d486311bd605fc6a29309012e396207cc32d025a08dc6918e591a9205bc07c8e58846f396411b8e2d068f4f5cba9432d865a248472c83470afa35221a3c4991cb24c2411b8e950a8233347a88dad1cb208dc984804d093200ac7aa8bc9285a1eac1c388651d46481c2db85dd0bce40147bf857108f6141c462432d9d26351c9848e591d3605dc04487a31dca148c24b8589186624841968f511996009423484a700a623447be84eb26a23a7c7908fa1068e45c47b591671bd90d1e8fc86d7096d0cb66a38e591d3605dc381930901121ea47839401098a1eac432831719960354138985d22750c5e8418f7e81c7012403380e31cba532c691869f19f9))) (q (ReplayFast.packedGroup 6 0x95412d8277047a019c55d8eb11bfa1bf40a0423d9b72370c6be9357047a1bf42928f09218909de091825b02fa09dc03380c51d620f1caa04277898236e20bcd7411a0501ee12d8e690dfe094c1fa80a502f201ec13b8067018a221cada8dfc84ef1bfc6dc881707ae1eaa0bcc25b0e9e1ccc1388a868257031493540a59cfe01fc04e812304b60d2c0528b7716f2355c21984a1065616840c5812b1a2e14ac0bc86f9212e135413b8d6504f217d4a84427783161684236804d094a40cc5e88f210d4a13ac1ee417988da0134091839f1a2e14ac94282f71aca081425290330c1626fc405412b8316168429c80a50942355c1b2846d009a072c095839f06921be484b946708f6141c68981790faa1fe40918fb3257209dc0f590fe869304ac0c585a10a7212846ab83650246072c17b820b073605e43ea87f904ef062c09185a1040a066c095836506ae4ae4928822324aa586c218827706922ada195cd570e9e199c6b096dd1a2e05f41c240a5824601641d785390b42062c052840906560e9a052c46d024616840c5804d0a62029437c909728ce11fc1ce83571f664ae4b6881eb002e0be4a7a40a58a62062c2d08255024650dc01582f70f463e9c7e282051dd217cc0cd8357076a02921d7c3af0dfa39f21d7c255286e00ac3d58fa710ca11dc31085bb15763c2c758434b84b61d3c73483f504a61bfc1a58d57075e01ec68b80dd0352056c8f787d107af2194a61407b8b4211b4091825b0e9e05fc03d89ef20c601e203dc46d04b61d3c03d81eb204d0ebe399892d0cce2b544f48f6715f90d2e12d8e690dfe0fd404e874f075e168401583d70dfe094c1fa874f02e20e6c1a543c78dfa0bda1d7c733125a0fc44b343a7a86e03f43d188f71dca062c8ce8e06873b05f412a88e3125223dc07580e912aa24dc35d839d074e59dcaa1820a85ef0fbc1d782f713120f1c4dd43ef93322a1c4f480e9074e2a9a1a5c171129224a44b388f702fe4d3a195c6fb0dfe0954a1b80fd0f5625e44ee89bb0fda1d844e982b1056a07ac1cb8277065626944e683ef069510263a7825501fa27744f489bb075e1a844e98a350eb627aa1ebca491cd20fd404e943717661a7407e87ab0f460f8c13988011fca0d1482043b584e65b420a5c5bb02950e6e0bf874f13ba0e6c4f487610ea6274c4f581eb1e6a518a1cdc17f0e9e0ed473494650dca27ac3ad89d303d60e6ca3143b582fe1d3c1fa825313a626ec0f583d728c61ddc8ab43858dfa10c41cf840915062c2c4f28993076a0e12204c539073e16ec55d962d1aad0fe64f481f715f90fc63c989e887df1fec3e292ae862f13142a1831687bb1054204831c879b30646dd437d88aa4e044b5436f82fa081a121c2430f55096e04b825b0196421a1b5d46701f9096e04b825b212a00ccc1a846f0b7e1704b0984c506d60dbc6b38b8d171635b4b05814f051e2a8c1c792c286df3a0c09e8e8886d7018423781230b4a4fec0199613306a17042df98971ea25994026944108b24dfc27584f1090656e434c870d0f0e1df415c8fa12282559a12dc25b06d611b409185a127f6025c73286111d06074c1b784a7018a2b944438f7d2da63c1403c8293036e5884a0991152cea0cdc2e18e7086df123c03088051cf61684747845f02222bac6d2857904f241fa1b5c25b06d6357c6b385551ad90dae12d846d012e3a0c0308e7b00560dac7478589093652540b98e8886d704442c58e8884b716942368123012e018430883dd03a60dac1b78d4508be2b6c2c58d49091e1c7c12d8c0328ce0fbc72c85b707f2344467e802f098a06a406e815b178a11021b7c61107ba074c09185a500c20dbc247871f04b6300ca3383ef07f213141be8d5d1a025cb4a0b8d1486fb12642db845f0876204c41789b686df18441ee81d308da048c2d2806106de0df46ac8d5d1a02162c13c898f27ca34541e68d4f02ea582c26280ed0a3e4f64550436f8b4a11b409180c515ca221c7be836f2da601e4b10841d067e451a1bec46d0222162c69d436b812e18441ee81d308da048c2d293fb00c20fc41b5848f0e3e300ca3383ef0b6e0fe426284d509ba469431e824f1ec236a44348dea86d71694030837d07ba114424c836a88a339641ee8061293a5b1c75143f1812e1694030837d012e0f7430881d308da048c2d293fb00c20fc4247871f1806519c1f785b707f2131426a84dd234a18f41278f6109325cb404487a5105a100c9a492971b36105e04487a31dd21eac4378279246a4dbc2bc85e50c99100e6df88691c050fe638f848f08da4fec2b2851f090214b436a937f0b562eb21f8c09707ba169404b83f12d92048c02c8e750b160fe44ad43ff8932195c75d43f98b164d644c789dd105a07d40f287a51592143c50343f188da01841f8849b08da04441d9858b303d0fc624c81110766162c1288eae87bb397469c8e730b4a048c03083dd091e1c7c12d94671cd24eac1f7c46d018a2b944688f1b0e090f8e6e3930f1c150f762d28061069e0df620e87210f0e1e0c36a914104ca466c31c434f80c239a4496834f06df11b402684a7018a2b9444388d11efa06cc63282930d1650c40cb9172869f01847408e7d22be094458685eb26de367212dc48f0b4a4f7c20e818b0a5e4facac6423d899a370a09ccdab035237b204bc049012e398208fc4c52f45) (q (ReplayFast.packedGroup 6 0x2a409e8e6a8153169412880a9141a04aa12dc04108de048c03d81410b4a4fec17486711e425d7425284eb1f563e8432984a51f5611bc790909525e600cc3c785a5024609c411886d70a3e578c26f8735207d046602080330f1e11bc091807b028216949fd82e91cd2046403098352c263434530862b0c5251040dbd52f09e206be054842305723be2054c781228202a208cc11925e634e2095c1230b4a4fec1f38f99155904660209095010624b473482510082425473e85231cfe02243d48f070f562194190831720ed010602080c5110e06dc03d82e90282129c5728e1702320184091812b08da169482b8f051efa234436b91730aae113a08cc1190081032ea4d8c408083010472d80cb008206bc83e8d32835f096c8ad81af0082032c22f825b00c224eca088d4884b706bc02080cb25e633f4b738d4a835f010406592f31a8d032e06580411cb505860908bc90297126c6d840cb829601ec0a0804105d205840d78277019506be22f8d97005a048498586050655032e065867082c301040a581af005a01ec0a0825b0ce21c84302826508be365c620849d105a51e43d285b7010a18fc72f816125f6377212dc07b022205020d7c14b00823964016845f1b2e0484620981f105a05dc332414b9cba0106020807b05d2052c06280471f2a5b4c70b8ae5094e0a4c0a086711e0a44e42d1871f0a5e108c3a69034829701ec020907d029606bc12d82e9028219c42d1871f091e519c13b8d370a26366c24c907d2b4a5cb42018121082e50b212dc041029606bc178825b00f60ba40a082770e3e168c83e8cfb091e519c49d89b71a6a343c351882a866705fc1b0832fa5824612178c04105e218140d7814b00f60ba40a08277005a117c1958da3315a4522195c02d093a0484a3c824f0b6e37fa178c14b04b506be739804100f6052c338814120fa0ba40d78d031aca1c7c83e85a3091e519c68b80dd04f209dc61d41af8e3e168c247946704ee06bc73442778246168c23693fb091e1c7c0c597db01c64fd408341af84a203f45d587a31dd23b941f18d9d1dfa002c3698de282970184020807b0282032e83e811104e2168c02684a51392182c174975d08da2f442758f2126fe3e843288653048e00643c78231067e336c387878080834bcc02080c500f62b9406580610255032e338865308da2342020c14b1cea01ec065814b04ee34041958d5d028209e403f8b6f16e6048c2d2846d0b164d6429193e5106620ac68a87ed1dd23bf491a800f008601040cd81af0a8e14a417885f91a9e05d4b05902f098a133c264851f10b21dec9ec8791065e4efa198c49d26b2148c797882a8657032c0a582771a0201ec0308d5b0282129424e8b7505d2048c2d2975d08da13942758f2126fe3e842c593590c9e194c4158823289a066c0d482051a2a053ca539733205d0c0624d865684ef3b8c065414b860234ec065830100f609dc3388d9f093a11b41d989b7303e20b40a587a52342379213bc3010196018413b849d2c560eca180c30101960cac030893b2f490cae18080cb065653dc683432b893a5e92187c2550486021a180d6c701950bde775923482230ba4252846d26fe1944329811084ef0f347e9425b8ce201ea11ec2512291032e979807b01961d3c0a041b5887246d20a5d26f30ee60fc0da8481279e4dfa0a0c67700c219d208cd4b300f5032e73980cb00c20464095c0c5024601ec2368ae51efa234403c92b1256a13a433a86d70d021694a6d41199a72032c030807b0cea0d3c6ce806100f619d439080450232093c7408e7d04f246ecb2e85b71bc631a4c3b411986ca072c5d587ab0f461fb47748e8104f23bf491a82b1277e0f2c51e880718260c02065c07b0ce201ec5e8804d094a11b422b92b50ca219dc17481111a72032c7394111809a11b481986cd09d63c847d085a509d2129422b8bd102461c44af186d50dae1a6452e823106aa01e41f2833503ca0ef2065c5a91cd22eac3d588651cfa543c73f407b819601ec12d9095023103ee128830e819701ec07d825a80f701ec84a825b022201ec06584d90b223d4469e8da1093a1952088ce7f019701ec26c807b212a01ec2358f5104b604440658033024642ac54d812b1a92126437e84b10a4620b44158fe3104615242628f7f21260ccc28d847b0a3e13949bf81ff0afe16ac8ff96248257397c1988d9682233974065c0cb04b601ec0198f5108de42540888cfb1a7612742cb86fd21da50ec1278ab1105604ac291902f17a2129430588e1029e43cc0d492c51a1d0446065814b04b5032e03d90951cfa096c03d86fd073e34e47aa80a51c1200ac0b987ab08ee219418b912480f74bcc0658e610196396c0658d33170a01ec06593051b2d032e0658e77019634f403d80cb04b65f0c236849d0b2204442d086548197032c0a08d3682f309e41fd414b805657520a0c0cb00f6096cad295d48257126469f859104f20fec25840cb8d0601ee03d8e5c814b05cc37e90c51c121ea423b953280f701ec01880cb26ca01ec83e80a51d8a096c3a78e690e0241f4399812a814b01ec06580a500624d92095c0cb12cd029603d80cb04b641f43a78e690e66323203dc0a500f65ce46e2407b814a05e412a807b0282062c0a585a10246019c062812b1bfa56d48d6414b84aa36e40c585a102950506052817900f6) (ReplayFast.packedGroup 6 0x20ac7f180092f6a376c65595031ba900262c585230a72152c2a684c526361174ba587030012599c6554533afe6162c24d8539096220b47f18469263613142cd8cab2be205a4a194525806a0e146a144d9834a13641d3443b88d214921dcd7310e150cbe0be841904ba0d5c21d83b90d6a1cb4307832e8a4b18141ab9877049612041088f868a1f0c04638400780fa126c47280072929142e302957689b34fb46a944c1a5c6105211ac887094e014c285415d8142057426c823485731bcc15c44b788d23df427588d1094e09ac26081df88d223440ef8f6b051212da18cc3192abe070a285c31905311416245933089c313941e544d988d23df427295470336130c59b44c99a36478469644c39056208c1e544c183860c4c2ec94cd2d3a462a20ac48b0b82105225bc48b227e533431d43198632042422d85d9299a61ba24bc393222a572a228c3930287050cae54385829e11a44d0931a846b0e1411a43b5829e582a1c2c035091a483c0a784692636131424d8465035d08d611a838501a611a429c83a903320ed21c2c23509360e1432b845088cf084412344518afa34d21c2c235060234f469a84650b16148c0ba97931a8219ac36242f188d258ea11ac38505f208d467c8b5506ca2d441784235893600ec69093a5105e3dbc4c04217842e08d221dc17d28710e1621d85f508d20be4233846504ba162c94a84511a16169445d838488cf17d4308864300fe319c2328385217e22fa228c83310de20b47b68fe30bea4714ae2909b098a16dc13990ce8877248423482f91a7a33ec24d803b166e2d9441586051db50d4e20c80c903665504b66927117da006c1a94439819e250a20bd329032d10568d2986688133dc459b440389364d7a0aec15d08060d7cad044078f4a20b42329404880702840ae84691efa13941488f6b03360f2c42888312cb10fee37e902e87e320ac41184690bbd0a562c584990f461e94411882d052a177a1f7c0c9050a09747b143d7850a567400e80b4832b12642c5852303290f2e24c858b28990c5e777930c82bb02840ae83cb062e0f3469f40ef81de39c218bc35f062e05741eb43e38e861d043b4912d22210f5e24e8465095e20b4415858b1fc63ba44d98d0f288634d43318d410cd21b221c2c58b252a22f41c243cb814205741af8cfa862f057418b83cb079b592c8c743cb9cae348218bc15d062e33ec1e68fd8862f0f2c68483171b250f2e1e58cf7062e37521e5c53907960d9467d8d8f07ad0f2e29c83e30796510c6c743e387960f5e85d83cd8f4a20b4b468d848797510c67f43b588ca23ca0aed0df02b90c7e252848d08d23b6498d92e3020a1adc18f90f082bb0ed40ae83cc876b0ed41e58dd51cae36040308d7e87974e1424683d71cae0f2c0ba83cc87af1f046c880611b250f36232846925264c6a1dac3b50f8237521e3c48d078d0ed69c2848d076a15f41e5ce39078f097c30596b321fa04fc85343b592420d540899385091a11a476c931b0d6e135c5968db71752403412f8f0121f90d562cc968d065720b47f18f6d1321028665e835506560ed47d483c70796033c0508e77092644a21e5c3c701420f5c0508d9b00fe033c0e584751bc2301c6058525004e5e4c73d842508ca267c85b925d254654a445243c78142033cb0f932504d2061c00a8019253a11ec23f8e770bea126c1e383cb0076091c13983cd163d0f1e2fa83c687af05746f043cb82ba35ea050c17b237a3fb473b85f502f6033c24d825f253a024c23d847d08fe005c00a8019028e091c0cd8273078e0f2c01d80a1079b4a843da845d10de532422b43cb82ea36ca1e3c8a11146319a1e1c4a700a613ac14c43b586560d547d48e1d09364e944178f6f136a366a178c16905e10d561aa8cbc875f088c29d43a78a46594a1cfd61f073b124cc3091bc86ab0cac7d483551b360e6e01d86db1c390e16975882c86ab3ea473c835506cf05ec882435584be5acc8828d9b1bc20d140a7849d00764342195cd37065632f21a5c2612d450cae1aa834b0656399a1aac34b1cf2399c0308e772b4e07221a5ccbd05f20d2c73c834f2886601c416434fa75e366a1a5c317216238721a4c82b12550cae0bb8321aef642ea18bd27b0f4a5dc217cd77b231d0bc60898599166e1194416882f106a1e747b787df244e472c0318eed03c2133c005803f007a08a41e58ef1285d0ae637a848684ef124c13286051dfe096e31f8721028108c62dd84310462268c0478904846310c42dd89f6822305042d38406815305bc2c781a52e2a5ad203dc07b028202a408886710e420104245841d00660134235968905f2401431585bf0b4a1e3c1dd8ed52282401ca97411180f6050408880a8836f0cd41e140a981523d4402041af8b16313a054c041212a010423580a91cb200cc03d8141035e19c42459689200a18ac2df86230c5229842d2878f1daa06da0d7c07b0282010403082e908d63c8402684a5139240cc2758fa100661e3c2d281231f56194c32884d904621b5c28f878109be1cd47f2411982ee094404487ab0f522194783811882573e9423b8496823305dca79904f064102a6020909508de048c019807b05d205042d293fb25e61e3c08c825b00c260d4b0983671a1a2984315862928821314a9784f1015204ac6a8960b029e294c8e4801f230904ae2d281ae8153)))) (q (q (ReplayFast.packedGroup 6 0x45d481e921704e62d5c5c48b5b036a2e32097c25d025e00940af832b06923ecc95c937b07be040e08181c68693372c3738e4c8657501c12e817d26f209cc24c8dcb27523ee20afc35704ba126424597d90c0a557c9ea824b003e0064108911f02be17bca4a814f2586221418d838e82bf0d5c302824b003a10ecc3b8481139104be0978d692572005c908412fafb234ea087c499025e0d241e6815f021e1a5a0afc48b04c21814195815e879b132424582610c0a34ec195c4db2422063c00c832a869304bc1a484992be603f485d415f893257cc0af90ba8717009424c980e82bf39ac0af8de486930e2c1a48d1b1cda5e1468343498b12122c13086051a76136c1a4921087170e2c68d8d0713663ba44158fd08717122c13086051a76136c90885a10693006484890610ac90cae1c690912bb904be24c812f01a60cac1a4838b263a1a5a1c5c38b0a6246641e3c5930b22389a1c5c59100ca0ea43358f588693009424c9495263a1264258882d0f4a3f241278025292a053c24583490a62136c90895152e3615b400b80190b8216fc38987371d5a5c2434c43499cd605ac71043418b261644698432b865634b43738d06865709843028d3b09b64844a8a84692e36005400c9175049614141b084590d9a485a097c12f280e126469d82dda74e058e41687a52efd04bea038e6a81e305c4a4a4005800a03c465c40f980120d22078c0f1000a396a078c0050a7203c407c806108d22344097837500c2036c572865302c504be07c84691e424d347be88d1065608ec4908e171f1206cc0cd84e909d6139403082dd025e0f741a081ed03ca0d5404b859713b90d560a086510dae4f8a1a0c06115ca194c32d80970b2e247c27b895a825f04bc42783ca8657541407c42f98a4e353216ec539298904bea638e590f4a3f8c85d8d111a96162ca8140f981f204bc14ac4a700a611a47be83c301b600d41be412f81f214e454c812f052a19c404b874f0b4e11a44688f7d1db24c6c56d94410682016c52142b7882a3b6214ac9211c2e129c097821f806a46fc133860523d2447c780412f81f2129c29c80db0c5a0754245812f08d223440f4c265029507563388163812e1d3c088412f894e18b407c80db0a722a6423488d11efa06641d4850509da23d207cc23b025e058c3088671094e014c70b8539124203e43a785970dfa07540f493e708d223447be92b3043e13ac340868d07ba1cb457e90a91e4d07a6253805322864d6ca6289dc83ab14e4a63873315fa07a44f44163825e129c02991710c2219c429c80f90e9e165c37e93e702c61ccc253805322e25ddc29a872d22661a049594163894e014c57e90a903a904be09781631a963a942048df0846f09940a585b48437122c3019195306d058e253853908d223447be938109d20576ae5969d0a6e4acc37a9774825f04bc6a582f91d4904beb8b812e8297196478d97ea825f129c02991711c2e248423488d11efa4acc78d8505043e13ac27884f304661a045e982fb0cea3e841a1905681e300140a580f100c204bc6d7815d01b2361c11c83552ed10576030812f1b5e052c0ae8d7708ca459472c81630e06086a0aec0611b5e3fb40ae412f829604bc030853912420c7a0efd799136504be097814a82bb39643818465071504be030803b094a00d4246892108d20bc476c931b25c61adc8788607201a08842e9852109ca12742c59359025e20aa078c00501e205740a580d903be08e20aec14b01b2500a078c00501e2052c0ae8295046e35dc0408db11b5e17d4338809708ca1d3c37e873b2bbe232c79f88c6846f36bc6d88517049e21843388236852b052c46a8d77006a5f9472c816308ca3c0c0d7415d800a052c0ae867103be4d6404b8f83105a061c7f186631cb1077e338809708ca077c75286fd0715077e12788611cc105760a580352fca39640ae8ddd02c61194bf1415d91aa052e69983cd1b2d04be7748823014615fc13994ce81e312740a540a18cd603c204fc16f07f60b72004cee909b100160ae80a100123ea4050815d000a0024148858b09320fc49ac40058142057404f8009025e42c40028c7f196a002429c84b7000633c2003cdd503763282002c12f216214e425b81950a72325c291858b000e3284659819f235e001497a87cf106224aa0cacc7d037631ba09ec4a7092e551a097d0b1025e31fc65198051969027e050815d0012065400490b1013e31fc65a813d1f16131414a846911a2000c2828cf0813f42c424d858b050a097417393791986053c0dd809f18dd06561958cd7216232d463f8f8b0f4a20b43d188230a660a540ca82b7015a077a195d0b1025f04bc0dd8cab1d5231ba097c4a7050a551c24b8c7d052a463a004c921001204bc19580610a720f1c18f432b99261274287832b19ae10e4be08cb525ae328a195d0df196a166419593a48a1f1494678412f801204bc287853b190e4d64415957d2886326229dcd791925143e004812f18fe31ac2919359105a20ac3e58ee904ba510cb598c6d068a06a4bb9412f8a1e14ec6358c8b025e324229dc49d0a76195c63a453b8cae15f463e453398fe04bc678450f80c2324c6bc8c7e8013143c00482691f06053c291858b093612c44168fe31e06152a004c50f0a4a14cc0048c8b190632443818163205d002629990df0b16126c29c84b1105a) (q (ReplayFast.packedGroup 6 0x43e00280711a6e043c69d831989120a447b582dda422006414897df27d23f343b7917885a3122429897de821f043c1d78cfa82c759b4690410f9242129469d8061242211a4b8d85a1002a3c8497184570b9a174c86591ff0a3a5bfc0f9927125b607c4af1908d0ca2252c6a04071800a2484087816305a20b7470b84a700e211948588e4106323afc24788d7280a380c41685312a2a1e9424391a521761c9426e814f21090c668588e4106323aac46b98568633095c90040719c2e0c641e68071026a0c8446b84432b1e5624b1f915488870c44702443b894e014caa3959d05ce557c21cc21d2b16070a190c49b1c86149c9d341358cd6167c09a4071891e126c2538e17004a387403885312a2a121c3008603234a3d3439290852d32053ca4b407180e20c821fdc4a72a8e0e4c88a8f04879b0fec24d93a7105a1e94af583cc87f7126c01283fb037639b4202c59302d652521fdce3f1c66095c2a043cdadee42ea18cc0c9188e596c2d081251f7e5cb419042dd9d76126c9d3882d0f4a42ec8588e3d1e7606ec0b598131d710b466ac8d5d2162349c0dd8d5b091e11942c984b30a4e357c101c71f0cd6142a0b1c10f1a6e058c10182d109fa362a168c1ad1c39080e6df81ad1c81058e002810f1a6e39d40b18dbf093a11942d082031d5610649c142039b7e127416e4163800a043c73a8d370b420c640b18b37105a1e9485d80fd02e256246d94163891e16840b1826b0e56062c2b58edd08ca00ec24d8025252e4a8c9c1882b021a0b4477491df0405058e7338163166d0c662328d9b252e20ac774802509362f24127925d04462f2c139831908324e0c16a85a30cd90b5e20c82d6863339dcad39148821f043c002892106320f341fd813d004a122424c90b108d25c6c26d832511a23df486585ab1ed644fc27591ff060e0c4caa281c30a3e48bc2c4931d29290fee490813d07f50eee8a083ba827b385c2538f05027a09845d243fb891235bc23290b11a5a164c25985271ae211a4b8d84db0b3e132446885ab23fe5a621e6c319079a42c42028e2508ca009424c859311ae3dd41fd95eb1bd1101685881bb08ca579494b8257105a386c3d295eb234237521e6d0b10c2212241429547242211a4b8d84db003223447be85b70b9a16ac86591ff227e04249478307062604a40e1851f0a6257ac2c4859f2bde28e4215866d048a3c9c12786e31ae50c96234832486330f3420290b10632102220dc66b2bcd102672685c908ca4e5a202cd690633122c25380532a8e42c409e845106310f3674381bb216238820e3ce21035b11948e88c40821f0014490810f124206b424483cd09b64844234971b002e0054b8683f1080a368c2db8025185246a46c281c7235e35d2202d71b2422005423484db0912126419591a90a810fc624c83f1081200ec2349211002a136cb8680172e3600942448499080a071cb9880fd23a510261f8846924220054b8d84db09120cac202c54107f7095c73743f1ae3616dc90880170bea3b8412b83f10076599c70d92b9138637521f8d211002a11a4b8d84db0912501c19589c31bbd0f7e9cb8d8482073ecc95c828302050f3649081ad19f60e2e1c583af8076599c690438ba4220054b8d846909b61224a03832b07163554bc28d1c8717501c59b882b1dd226cc68742d784ba40720d6cd9f05ae11a40d6861109320e2c1e683af049e1064308866d08ca00ec012925d2542560c9c143af804a3f24a1687a31dd218442c889b3065e384a1c5c2d708d206b4012849908364804127838b01a611944cf83af24b90e2e20d85a508ca4e0a0d6c611093234146b5803b2cce34ac0d68d6d0b2212ac1978d18835b00ec6b596671a5610642fa874f03590d261ab8de485af11a41a4802507160b5c6da8dcd1b9e57ea16bc3490c22126416b83cd81a617bc2d3866d12b50b5e308866d08ca00ec01292a11f6a2f241398223049e095c16b8df715b50e2e1a4838b1b6a373412b84bb2bc90e2e1a4849908ca0e2a1dfc2571cd50e2e01284af25462f24416882b23a2043412b87a51dd238d485d8bdb084a16940a79102869312646a88d051ad617d41a48d6d0b221bfc39d84b1105a20cc7b6886f109a186c32385db0ec90d2601d96671a5617d43a78425035b1694232803b2cce01fc5bd8b7f095e4a844158ee917b606b4013925d080a22e47e08abe8683136c90884692e361684b86812e825b1b34096432b8316168428a91b921424eca0e3c531030a48bc0a3927307b6071c18d81090e2e16ac22c41b588d2122c222863f29224b8c8ca415fa2823c4c39083be81431c84050412f8b7e170426d848b0a2a4a6c90b410f821e04bc0af81b50656034c1a484890716162426d921108d25c6c00a8019285217343a683410cda50221a0c72308361e048f590cb0902115a195c32b03160e2c2c4815909b64844234971b0a2a428400a93b329410cae6e589c31c1d06d668d8d691a0e26cc774882b0992062c2328c17304635c20afc25d0932122c30293d502be00940da832b2fb61cac1a08589079a053c85d87a5105a12bc22e84db0a2a484c2b243cd891615ac2b484812426110c9714341891652540a784db0ada2ef4909432b8bde3764a4a41b5891618149ea989109320e2c555869682bf122c30293d51a765f6cc48834109b6484423480192e1a) (ReplayFast.packedGroup 6 0x1419282d124ea09b4248802908c20ca4298818327763fb48cc8f8f0132006439b8c232a5a4f6c160955d231a041a194d275093a00a42308dd52dde12bc95f882b01d62272192c00505a2058c12f800500e2058c19096491c450c86248818925390b4608996ee82c701c4002846102c6307c030849906420b441928d93280a164c4168f770f4a093c95d8c2502d61cac6db432588c2307c24c802928ae513c2db882d10662f7c3d2884d049e4aecae88c250e560c8c0b28d951b121cec1c043238b265e0a168c06100521184591824f28fe10f421f85b72ba20c8c5df82d124ed0c8ea27882d0c2a5bba190c461183e12642478029095e4afc41684c50f4a517495d416382c633ea16dc73b0ec9058e00282db007611840b142db80e2001416d848f0076126401484610b4212bc95f882b098a3ba4940915d1a1d0c66247820285b7001419082db06310c86a688d3c863334f40bbc0611a7d01c60388fa902ed0b76029888707860a6422d821d2225085e334926722e6085c16c4177800a11847ed817685b7537c002417782ee00146cf80612c923a120bbc17704b3496400241779b3e01c4002817700761184b368e2082ef033c21b8177073e3a120bbd4d3093a126c6e64071800a01c40bb964708c2018460f95c12a76126416e4177800a11847ed849900e201840028029248a35a2038c17700e20014230892104b2457c16d8e87216200a425380530936385caa383932b3a10ec130944707b608749c0845b09d613ec27a841b0bde0ea4a4a42db9da242c472682db289d0b7672685c914e60b6e41687a52bb509660bb8071000a34ec12c8d3f094e014c24d858b14e620ac41195472b3a066c10e938907950b5618383090b4a1b5c20d425988c242c44ba8d2c82ef00140bb825905a7591c74342d181d60c8a12cc177000a35ac49d96a482ef126c03880050052118421982d100fa307c022944f28ae16e42de882d17be4afc3d292bb05a605dc26385450a7e1fd42fd82590fc21b0441042d388c2513c41687a52576126c01492bf1b3e03acb7742d1800a34ec0d6c49b2d49041e01d879b0f622e4caac8b1e80e3001403895c108c234fc21981bb1a763484109965b1a1d01c600295c11276534a002c071197201c472d800500c2041c1bc81ac800b041cb2b8107035a01c400284a700a600d4246892103c63a8423482f11db20a2e260837c83c718441bc41258622025a083c071035a0494083808d8912014c305829b1f2a5f7c82880db011a05048144107824a06b40388e17094e1224490971b064a11a43168ae51ed6234414a81ed03ca16ac1a091ff020d06b60d69657024906b60388125035a365c0308d3308ca009401d849d179212bc950824f261620ac1398ee926f628da0d6c0711b2e0494038828b03c624847308341035a3862145c0711a65078e0f1892107e1078e490838a824b01c40028e5e80e301c40928cbc832b164cb338001285904f6858843b07f504960388005024a00d49088cc0824b01c40028921198204f418c8cc1024a06546438061094a1224234921109b65c6c00a801908ae174c8ff82d10b125a642b493e9031d0656635849d18de1294244846924220054819859309ca56ccbeb412580c23304244812518d63244234921109b65c6ca03801500320cac64191a90a5655342844125894a01846608489093a31c4234921109b65c6c2d094071e424b8c00a8023065637e4819845709d6174c865844f23fe049493892db0ad20a2c20681f12bc60b6c32894950da237dc6798631194904f6490800500e233040f182d305aa04f4169819519262c84642802b02ca5d8cae98c9485ab0d04169c48908d2136cb8d85b705a6321c4688f7d288213ac192913f0b56432c2e68f6b060e0c4cbb091ff038614c4917969923d610ac2c4866d05aa3c9c1278cf50dc633ca169cc8701920ca20cacc6b032a04f463e419598fe18448588194826303740d481312b624b7a0f1c071000a33040f18c7105a2164c65342d180561274a4a8165194d078e4908c71280e122464c84692422136cb8d801500460cac6fc93230109071e635819518fd043e2e6872e80e301c47d48071000a043c73a8d9b21160e6a087c0352422367c01a921121be1b9c710407180e2043c0f181c700c254ec1688e3f08ca235ca028e01105a1e9416990ba85a354ec70e82d108ca54ec70e859305ba510cad342d188ca164c24c82d085bb3ebc7e442d1895a20b43d290bb02a637820f1c00500e2043c0e390b100c20b740f182d10811078e16890b1093238842c98465004a078a16ec2911ed60c8424482dc86430a447b584691efa13ac0e18a9d1c42101c5fa8fc883c7078c7ba42d382d660820f1d443077d071e0878071038e0b4c6cd81e32df10b4e0308e7683c7569c1a7944310561fcc6f041c7821e01c40028921038e12240f180d300c21294234971b2422173400a801908ae174c86585c523fe1a6c35c8643050e3f749f48fcd0a6245e40c79065255203f41e288f111da23ec47e88f906fe1b720e3c1e3038e367a0f1c321280e168403084a508d25c6c9088f2125c6173400a84572066174c86584eb23fe14743dd96ff024a49c496d81f3090a14840f181f105165544af182d30ca2093c36883e5068a5be46c143219b3e018474296f9049e5acc1df89c30691))) (q (q (ReplayFast.packedGroup 6 0x126416d80f1105a20ac4088c251dd2561c3708c6a81e3513c256859119e9026606484a700a62b94632828905a1020600381e900e2001421b825d010201849f484a52d66125400e8fdd06b25bac22e9609206502060f490b100e20014040832508be10cc60f82db18fe084c63e408183d2001c038800508be0204049cc7f22be33b2040c2db005e513ca2b882d0b6e1e9499491a118f64a346404007800a01c40f4838b000e0204248818304be483c04c80230032024c24c92451985024e2988437233245d416080ff198d020604081e900e20ee400240818716001c298809303d201c4002808101e2164c66b849b18ea00b4ac2949481e3001403881e901260e2c0038531010204cc078814702aa1a7c63e4155800a01c40f480930716001c2988081026603c45994147893231ac016840481e302740e3802d02d64aec3d3881301e22f3467841338a620fec8cc813302aa31fc64081a5028d055609980f10d6633d2099cc6b19260e2464a408198de32d4016950b196632d424d8cab07f646646428cb70b221cec31a40078716024c0f48071000a001c0408061026632acbf3869f1cd904ce0308fa9026637540cf8c8282673ea4248827d02aa321c0ce84a5050e182c12f8fdd049214841a281330f9e20c45eb427d80c23214b738cb281032484002807103d2024c1c58007010232ac5988b3519365f9c08a8cd681033ea40408dd51946320cb98827d194a051e0b3814684fb5f140cfc69f1941051ead7900f230102067d4849104be02040aa814702c6067c1b594ac833f055424c8433033e03742c9947326261914acd419fa8f632420a3c1550932051c649836b19ea06743eb9180828f067c0a38b4d169e04520a3c155028d067e64a859309c5020624c8433190a32d4b98815b226217d46598fef02c632da003c09303d201c40028007010201840cf8c6f18fa1a7c635419f80c22cca040c093000e0e2c0f48071000a10cc0cf8081073e09f49808c9a810331b46378c7f18fa0204295859311c909f6219839f02e24f5c95d419f833e0e6c655419f84c212640e080d3078a31b46378c6b02aa14ac0cf859304fa1f6448188ff03ba15841c18908878b05c495d87a3078a4c040788ca2878b321444e8dd4800f07a40388005000e0ee603082d4875f0184b7540078716024c0f48071000a027421983fb038e0e7c0038ca319e23e5caa484990b261e8c22e882316563df21cfc07d196a32ac6ea8cb3093617d42959197178d0e6e64d930118e903c62c9849b005a03c21c5c0711982024c03880051eba329a140cc8319223944649427d81a607041dc88e6800f4c04003414787ee139a049c093028e14c40f48071000a10dc845827d073e31d4030848f19ae17fc2d0837e84fb001403881e90126051c22f928918e205c41404147812607a484581e900e2001421b8147073e326c63a838b303a322a0a3c1e900e2001413e81e900e2001422f8146871703241c5414798e2051c21b8281013a03241c597f08503307c03081cd198909f602f8c70828f37e40ad8c6c812707a41cd847507360a040f48071000a09f4660825f0a46162c0bd80cf0126026400b801508f611f40ba8bfb2f36051c22e88410336115441184e084fb0ebc64f8ceb1f5209f464743af875e117c34443af9942162c7d496dd19210e7e8128c748737001403881e905020b52192cc7b00be33aa16ac45f2dd50a060f48325019e001421b839c83630984212866b0b4a0a7416c8281050649c416a81b10411081e9339269053a0b645ac8206871709841c9959d07ae00741b1d1b306c65a8477b432580e2001422f832518f65e4463a432580c24fc4192436b913a324a196d2bb0f523c1c89394270a9d0c9643b81cd23e50b6e6368ca301fa07320f4c0711971041e016871f095e2c045e44071800a01c408381e884b319c404b41e989320dc42dd8e6082c3209c9404107820e01840388005086e0b6a083c0050932096408383710b6e118401492bf098a1c7c2fe928a820f01c4030849904b20014230843703d2041c192816105b50c961968d2282c31c7c030802908c212bc5808160820f018421b82db0932123c2d1871f28ce041c67e8a6f1a21041e192814f020d0c9601484610b461c7ca15856883d301c424c8259000a00a4230836b01b60c94a15859f0e3e2b9402984a7091e0184b4c96a705320f0c0c781e91da50dae0388061093209640028437071635342d0836b05b70b6c732436b891e1c7c1b58106871701c4030849904b2001401484610716399494b92bf06e220b417c84c50b6e1e945d592bb11a6093c0a795531cb10e2e24c802908c250ac24c96a7029e041c699437fa16656b21a7c0c128160d3a12cc25900e2397a1a7c4a70653590c44343259cca10dc190c06105b719d407f4107a5761e94416943480e3041c7d4807082c719ac38f95d10b3e18f476e8b0f0aca16b4c294071820e01c40b1813d80c204f20b1c00500e2041c0b184612c06586c8444163a9be118421b90b11a5a5a5c0b1900885a3062c2538e1728b1058ec14931c820f01c40028163020e0b44190826d00c212442309089280a164c2db8833105e57444268f6f0226018c2db86050c7e1be42f48da305b63692190d2751b090b46002807102c6041c16886bd21110b4612f832129be3642083c16300e2) (ReplayFast.packedGroup 6 0x24c00382a300ce047c64880010e4e32ca000c093023e001c1518067192200bc262845f000100be08f809301e232840178a6701a503c608f8093000e0a8c0338c9104f246d477497a68003126cbd48001257d00be049811f020e33aa003c1150936001c06981e904d200bc3208023248900be00380d31fda117c01780f102be01fc08a811f09364a5c4158ee902c232c464f968324c1058608a9297105a126c29e415f823e190c0498433190a0a04647411581e2001c069811f012604547f68ca0822b024c08f8c91168a2d240178115196503c607880d2823f01c4049892f29a203ae151980c81a703ac638809301020a8c03380eb01a6126c016811f266e56dc12185931909047e016809301020a8c03380eb01a6126c6598c91301609e4675811f1942117c5e4907f2b0216a208fcf97033a0bda075c0d30936024c2308071125e4a5c151882d00ce1e9407594d31a0d04262cf895081d73e2c4fe40d3812600bc15180d301d6019c08f40eb893600b40758109028f024c661411f98fa1ba46354109a66e56dc3d587a310de3ba44468579246903ae04982a300ce126c8978c9081a70a8c0338461125e4a5c416881101a624bc01484610546019c24d97fb1b41034e7878d068127024c06980611989024e049849b021203ac9a08019004600540c6872b09265f6ca098c230b6e58d4a3c845d08ae116424095ee81d70424049811f000e0a8c0a380d9086e181413380eb22b20e54a47838c828f129c08f80070546042424d809300c2099c0a38f05072a16dc830938108ba5c7a08fc0930212062424d84930c0a099c8df88531f1e008c00c824b18460f648bc811f02c21314bd0411fa122442a084c0d31982041e22f827e80af099c02b40f19f5207a2049c0d300c2024c0838c7f196a042408f8cd70e5612642c980f108ba084c64996812fb2328a078c02d255603c208fc06101a6041c63f808104a228a2084c06101a6041c63f8093196a5bd4676410781020a8c04980db01a6018424d815f091e041c637819f1056047c4118c750e56164c3098c6b094e014c44381c708b6066c27281090b020a6429081852bdd067e0698093020e2f5c637411f810220d43ef85930c2652ec63586ab18d9041e0af81070e56117c0d640938126067c3958499023e425a0cfc06101a6067c63f808119ae0944030819f01a628a463f409388be01840698093033f117c069815f033e085c040849b252e20ac774823d18d609e4bd491b5000231b4c4292be847b4a5c069815f033e085c03084a70a4e32043b981c71271085e0af819f0e5601840d6845d042611740af818b0e56123c04082a300c210dc13297d900ae16842b5803709020df2109c8d1038f0994bed9447227d06b60169297160245220cfc0d318e2041e0af808108be041a0aac03706f9041e24d82a3020e05540a080ee82bf117c069815f04fe31ea02bc605003a015c12591c727fd057e069830119810556016823c8267124cb2040eb891e1814133915901d60e5484840eb8c0a593a069c0d3026601c4151802908c20bf40a340d381a605dc075807102aa04ca075c0eb00e224bc0698cfa81d701c409980eb02ab0a8c24d83710b6e051e30282671bfd03ae038849b06e216dc09982a3028e093c075414780a6129c2308071252e20cc3f6802909364afc262813301a605542938d410b461c7c2b48227028e450a099c13302be067a099c061035a04cc03882a309360dc42db8277038d04ce0308133035b4964743413380e206b40e3813308c24a5c4178f6f2c6e38820e3c1ad01a634ea0cfc19f08c201846d18c2722a1067e0308e8682bf01c449781ad1b3d055615180db1e222b920a3c2731f8d04ce25380c1065103ae3028dfe81a701c4230806101a604cc0aa814704a203ac6db97d925a65f6a0aac2a30052118494b892f229220b41278c250e5662b2099c0d300e201842538133028e094424c815f02aa0bfa0afc2510052118403085a1257e13144868e6e82ab422446b85b72fb63c142988dfa828f12645ef413381a601c4151802908c24a5c8a4882d049e3094395871f0a4e2c12075c461093a31045ce882b054a555a069c0d300c20b4a069c46100e24a5c41687a5217620bc7b7802909364afc075906a810300bc00381e900e20014490808105aa034c637813318d6117cb3680012fba2d02099c0d318de018463f848f04d60c440b18c8081a71cac13580d308be03c661293f681a71cac135845f00c232d461295ac810300bc00381e900e2001416a8c7108be00b4030813301a60204a718ced01e2323c3a785a712c102060408cb0826700b4030814729c604ca0a3ccb1252a20b43d282e7187d04ce676831101e333bcab18b408103457c4ba8c6e805f001c0f48071000a00bc22f932504d2061c25f961f08323fb401180cf010204cc07882170b7610fc409882f2af21264256413384fe3302078cca30f7e33b2040cca10f7e33aa017c00703d201c40028081077200bc078832502662c7416b413380be2d2c16b40f1acb610ccb638c6b18fe31f403f80998bea319a017c45f04d605f404c872b30561264078882d102200bcac34099a9f609ac0be84190932057c050957901e220b4408933b23e6100c6604081800a117c490800500e207a40038081075e117c04c96eb03161cac135960508be)) (q (ReplayFast.packedGroup 6 0x1404d833119ad03b68b280ec81d7001c6498c8f08d2038a04cc099010331c4003c02f000200142bb8081000e020400080050546089c23280eb01aa45f2075c465000200141138081005e0a8c30884691efa234427580f11e424d347be84e909d6234470b82a3046603ac48982e90282194c06d85a51f423dac50e8a2b037250c4153835504e2285a078c6710d16025c51d874f2d2a3b7c3a58337067e1d62049c96d06123fca040c081000230d40024081812602040008d9a810300d490880f108ca00040028227010200bc3088107054608cc25284691db24c6c075919f21e20ba451185ab063e114c0bd84f3135a03a44c1410780020014151823308ca089c04980d91ee503c68b28001000a0a8c04980ed81b25dba049c093013211940008005044e00bcbab80ed09323f1c1398a211c39024e0498099000202040768c091c3a03040d18fc305a103b6000800508ca5152049c09900a603b400080810126543470e409380020014017809310661fb4bf78e6681db00040028e1701020a8c07680c1030e3f0c06982e9057e0502076c0990002387404c846500020014113939b01270004b468e74810300bc3088001000a0a8c33880ed010203c40178001000a0a8c3088233044e10c452680930ed503c604080011cf10206b2b808081db026401786110002001415186710466089c06984311cf2030452684652d2e4e6c94b409983c600ba040c0ed01320202076c099006a1234234844709be00bc3088001000a0a8c33880970e9e123401a8449088e08cc11380d30b9a03643a2872d0b2205245214099805e1844000800505460de43388233044e22cc4588e75013239e2075c2a31f6d020600080810009038e98d84c51db216dc017858b06d9026e0178001000a12c44168fe31eda104a017c09b005e330a04dc02f00c233140e9802f01c603ac0008005190e026c3938341194d03ae076802f01d6330401a8385237d03b60178cc10b160184662840318e1038e017800101c603b466e8035242203b40178ceb00023374071823b079e32ca076c0e303a603ac030803500ad03ae017809a81c700bc0e98cc30136129c70b95cb1f76026c25395cb0c0a122c03080531c2e000400282a308d223447be84eb09d208cc02b93810046057431692191f0e09cc28290570d0208dc28384f305f60d0c1f380e3049e000400282b10fd21fb43d28833010e4d6463d40e3836a4a0c3bc8c488137000465e407189e2116202bc4691efa13a42458053094e0a2c224402f805e01c401a9211005e01c404d805700020014234802721d200d42468447098a000400282a30466089c07184651cda244c8b280d881c7166c6e5409b80ae00bc1bc8070811b129c1b44071800239dc02bc02f00e2000400282a304ce018402b84930c0a03ac046818d1fe22bbc8e1867501b2052c07193b72d5102360008005054659a413386051bfe523c24980610136060c1ca85312356023204dc001000a0a8c87a838d01b2006404d40eb8002001411382a304ce181403080eb04723e0c01a851701b2053c0fb81f126c603b423280f1004e1ebc74340f18076077cbd48de881db000400282a30466089c2328499223e0bec6cf81af0b162894076898481d7000400280610101023624c8d9b1cf239ec2c882e28103366c73a8e790b161b3a038c02f1c2e0d3c253806103a6000400282a300e2087c14a407188ca000424c8005044e0d3c257882f1ede018c0898e1c805f01c40178d3c80e3000400282a3011a0354040807081a70a8c269408d80e200bc00080050546129c02980d305364144316819b01d6000400282a3011903ae232822722d658ac8f88de681a70004002802f054619c4012849900921d3c2c884b1292a20b40a787a51f92093c2d48f130546089c11995551d1501c601780011ced00be0008005054600bc04e80d5254a0004002806100e23574049c465044e009c3d7407180024dcc002402f800200140e982a3005e01c406a92a480e3181470b84a723163eec2538e1700020014030848b0c0a0a8c0388001000a0a8c2538233044e385c030849908ca024c1279447095e11a441788d11efa28ec48993811ede176489f84eb0cea036c9ff80630d0206d47d09057021a0bec3ba83428127000400282a300a61814253918b0466385c030848b08d223447be8a3b1226285c9c084bd09d619d406d862b02ba111431684df0a0e13cc149905705f63e841a140818002001415192a480e3099403880db022208d439098670c7d01c613294470c0a129c8c580612e2e5a742ec9132805f074c003802f0002126400280711b36000400280610546129c0298ae518ca3c1414985310102071c22d82d107850206289854080e3366c73a84a700a602dc0cd8499004a602c2a082ff0366089c6f0846523e100be00080610932009400282a301aa036c038802f07fd01c600080050546035425380db00c201c4a0981c70cea24e43b940718002001415180d5094e3c14298805300c2144c5e4845d02a900be01797172ef600947a18084805f12641af8ea704a21502003cd370003000424e94b9000e051a000c09300020a8c0338007190d000600381e9010200049c38c86800302040f4800700025efa003c02900e243a4a6f809301d601c2000c001000e024c1518067023e321a000c0070dd2) (ReplayFast.packedGroup 6 0x4026846b025a001c81982ef0066027c0764057800211ac00384a500c2013481984e500e6020402b8539000a38dc91b80611c45015e002800700c20004024d0951d090016003800527d2007404f800105de00cc2359033025a03b2002c04900ae020400080c7235201cc0028d84809301240398081093a015cae48e1a809301cc04080570092095c095859701f2019202bc001212a39ac000800700c2425404083bf05de015c1a38e2081f3000400382870c1611ac026812d2066129417780330cd219843a180ed89d603b202bd09508d60134096803301a2046c88c90c7081a4d9c02b8a91058e2472076c88914f5020600380012eba13ac040804d08de04b417780ed013e2222076c0010102001c1778033013e29ea055d53527d1027e12e83512d6502660d28fca81030004906807300920004063800700c211bc0408d691a5a43e468340819a6a00040638073009234ec6908b5f16c6027c67d4073a2a6000202bceef01d9012684a8000800f000484a800680430344019812308de01cc9fd95350c1a046c20f82832e86410a003c00100660264055800700ae02640248e2100923a1c02480210e4e367a010c007000211ac24590750b8216fc04c80ab009a04b4019968901ee020406b80210d32343402484991b5a2a640d280f90fae46fc133814f03b6043438e9441239254bc00f820f09ca0854ad983052a5a37bc150967881f33ba46a98273237e099cb51814f06c222746f740078092026404080071da2393408e8099010201240038ed11d4239346e596b50ce23ba404b882b2b5d01260408099015600040198049010603e407b805701ad03e607c80488137126404d4049813202ac0008033022a012402b8001022a012407b80990102035c01996ad022a012400089a12d11012604c8081000e00042358d2d1c5e394c2e488790ce24d2402481791b21045604c80ab000200cc08a805700020264019968901ee020406b84c5076a46fa08ac599013202040038001022a35bc43c86711ba2025c96b874f1c2a169c7f684fe822b020408a811d8ce2049208ac0990102000423581d50782035a040c0010132001c0558081022a04447264115800202640558111022a020400080c70932026400385c90ece372a08ac11f0103000404c80ab01020446235848b20ea17042df80f72d1201340968d0d0066098401081070d3254bc279871d05760b3c1a586eb0a15020604080f989320264003809b8b924d7a040c001023a026400380811ade5a2426281cf1a5d0206000811d0132162c24c8007015611ac026812d013634b4686968901ee122c2629075096220b47f185490df2142c13082cf020e020204dc001023a0264003809b047e5a22078c0091055026e00080c701f2341a04cc001009a606403d400781321264003861101362a64258882d1fc6075406b8671012e03c43a78ea31b5a38b42d3873b034a281c3cf8afe81e318443388097000211ac98d84c52389026e0788e8701e238840a380ab0c220004235860d0222164c04d824f0229051e078811f8002047469d40f181e2047c0018e24823f3084000811d0932184423580590b1660c46978b87034a027c6aa860d096220ac7748d5304e60444ab8411d88d6033476c966f263503c60558611000211ac3068111022a093c2c580f0822b11ac026812d236e091c14195ab240a0aec38e411188d608449c0847b1fd5041e10e91b7227d03c6000804d08d61b8c2db907526a603b423d84c50e3a446422a82c5059e29e2076c04d08d643aa002d3c10f4a20b42cc84b108e211cc002409b927a4d2204cc0070c2200040638879093219c454c84b1012e0be404c8ea3000638c204cc001018e2a6425886110a4e025a003c6110546001c04d82a301321264308800108d63b6433885b7012e1d3c2c885a7096220b47b687890df2071204cc0070546184404c809b81ae075204cc00709320a8c308800108d63b6498d85b7098a19c404b874f0b22169c04c8dcd1c9e069427f974d140d026688386fd2876093c4168f831fc61542040c71d09e654ba003c4990c220a8c33880970b2212c441687a5286e18441518671012e000443c80071ad60c446954007800211ac46885cf10f2162c2588833105621bc4118d3f0bea192413985de800b000401993c102da4bf2000c0050002001c65e402f8e760962002c499013200040028081005e095404182a30c2211a425292e30136122490884db2e360054011970d2066115cadb84eb0ba6432c2c491ff0b8a147cb7f96990d0a1ae4076832b03e607c413895e3123a37da076c0db0252063c19c8355143e025a04dc09b000e330204dc58b01350266000800501da0a8c0178611013103b624c809b8002001401782e5010102662c882588103026404d808081d711a49fe409b806a484404d40e39dd212d204dc0e3094a123401a8007005e000400282a30c22026c2c4811d2af21d3c23482f1012e3b6498d8f2125c60ba435b80ed05f643c4119831f0ba605ec1108b2509e613c47d08205068603d204dc0070932000400282a301da3304003809b1975038e003802f0002001415180eb08d23b642db80e301da162c67685af19a9038e0038c9301c6323a075c0070932000400282a3005e18442588833105621bc77480eb01da03c467683ab2e9d03c6003802f0002))))) (q (q (q (ReplayFast.packedGroup 6 0x3c208ec00100ee031c03d8d2080ef020408482a300ee0474003800100624d0415180092d7627ea08ec001054601ec08ac0091b0901de000807b001233e406b845f08da254c2c98076821303340008007244203e60048d968103001c00080f9180a020207cc0030012366a078d8431e0903360048cfa819709848ba82bd2f1501de084814080cb1e9495d814f0396001c6128dff2aa61c7c99c97c930910026004849d271e033403280cb001212740038061000234fc7438077006216649d29745034a20d4bdb8e6e80cb002424e811d019a032c004800700c2000469f80312682164c0d28bd7201e0192066c0cb019a001c0308e628197002439380f1019a002424e80cb1cbd03c60788115005a002424e976481e3045406680f101f10456066800900061c9c72d40ef805a001c22f944f28ae2f2441685b7049e1e946128dff25761c7c395862502d603ba07cc0090e4e34ca078c45f019a1274003860504ce516c6ff40cd801212740038061019a03c408a802d30163a1c06680f9022b03c40008007244205da078c0cd0012127408a80f10002001c9108009093a032c69d40f1819a03c407cc02d000e123c00481cb093a080c1e38bdc81e3001c247820300024884004849d1a820134236859d01f103360038061000639e40668009093a001c30881d300060004606804d08da164c0d28bd711b603c40b6816b0e7639d473381351cf503360048001000e488400180cd1abe1674026849d08da03e60d2873b2b5e03c6419882b10de208c02bd59900ad03360018001000e488424e80f91ab2032e07893a480eb123c0b1400980ea032c004849d019a386417f83b2819b002400380611c4a01d4065802d093a117c95f81cd098a5b6c00380611c4a07340a7802d28ae16dcabd81711c35032e00180091c390286212820680834f64499400980ea028406580090002048c003806108be60940168c41105a1e94042814f10563ba4419884d0242000c000804101a2001c06684190402066c6a98273307e03f2066c083051e164439d8381304d032e24e80ca8013000c0008041000e19ac00440cb80060332050c0030002010487d80a1024a001c0308e6f08be032a092c0a10b42001c247845f039a0dfc29880fc8143000c000804121f6028207cc319000d0286001802b000e123c24e8e67040605c4c4f8e7a8013000400180410b4a109414e80090ade001c91080d10c22074c030826103620b641419147066a065c0508721077501d60248075024a03e404d8007000200c48df814f1c421334b0540f981f2001c0008031093a099c8df8395029e375444e905e824b012469040f98006001c0308e411c5209e4000803104ce46fc1ca814f134e375203ac049000e00049108d208093000c000804101a2048c23690e32a6a0122035d7a51a750126000822b045a0134236812d000e18440e980610c0a09848ba82bd050629fc444913d09d6041ca9740098006000402080070c22074c030866b2bae109486b966b2b19001e004800700d6117cb0140078092000400380032f8501260358075000e01247368fed024901260b380f90091049600380091bce117c6d340f98b262f5c0d2900f201501ae003800100920a8c03d8e22809301ac0008009170a001c02480f92d0a36ba08ac1650b265b0a07cc049000200245c28b328093001c730806b00923d740044049800e00040048b850092341c4bd8dca809303e400380491d0903e6004845f0012586c884406b800200245c2806b166601d407c80071c4501d60038d3c80d7001c000807b1c5d00260018e77000f001c9c8800700d601d40008b850012045460c8d86822b001c3f8806a80eb000c000805f008101ae003939100ea0024011c0031faa0002004c007260a008c24e8007005656dc2c98003004600240004023800e127489780230006396a011c007260a04540038195022a001c03580030002387406890ab21f6008c7bc406b800e00040358115000600046068e671c3a072431880d1024611b473a8de121fe01e408fc17f214a1cda08ac0070006569c24e8003022a387408ec1a52b2a2f5a08ac49d0006000487d80cd8cae39d2002c491000901de1f08e8680cb52d473740058a62001202bc6470c4e161a003d4f7000e0204000803100060dec032807500ee015c6cd80031fda378496b8e748137000c70e4065800200c403a806500ef2f5c41a87df10661fb42c9800108da01341f99343044601dc0868f5680eb00040018009854601ec70e40078102000c04d8e5b000203e4001843108da031c003858b26b220ac03a96970ed64ff400484a51cf101d6018804d019a11b44b1895900ea0b1c9b88adc81f34bcc000409b8006012472d4081800634da032d3bd00af000c733404992f60002003c0031ce900160c1856a8007001c00080490a7201840028065000601ec04d4049800e0184000804900070004003846b0006015c026903309ca53040cd84c326b1000e001806501f20202085c6f92bc503e624c810a81030004002807b212a3882001c00500ca000484a8e5f00060004039c07b1c310196000805700e6162c003846b00c901ce0008057212a21e469d406589324d6441588230536177a02bc007000212947d585d308d6001403d806100663bcc879848d01ad001600080c7000a001c0308da100ae) (q (ReplayFast.packedGroup 6 0x27c019846f2c221314223847b2d0e5d72147c09f050f42540404099850e026404d8b9f01010266143809f094a11a404c8213023a0a3c0928035091a4c6c76c81690942069417884c509be44ac4208ee51046537461784e504410266030809f17a202642468fea81335d74272809f050e0184107823d038e05a425081a50b1e257c103820f038e12840d28c2f109e3f8c89584c5212611fc99e826b10aa1edc04e809924a6043413991192b86035a143c09f08d24fe403b410f89b6425484e97c124fe5204358859f021d09a612a8e5e84334b944fe4187864a09aa0b0cf0f047900a60148328813f018404f80f8814f2fdc25f815501435e14135409f83c60284053809f02c2017c3dc96930399028604f969302c2029c04f82eb014200240e684630d120bdc10c40a1805200ec7878463102a3c1c14384cd0d120bdc8e2826b2886081c0a380cf030e09a433485a501410a1e0e38367050d0bde0d48be8850f10cc0e3814901ba14ac305828704be44140a7878a82c3029c04f969308c60584b9880292f7a5df40ae416180525ef40b0815d0d120bda053c323013e5a4c041805906620cac02f9355094216847878463239e20440a780a6866300ec2319162865757b40b04323813e5a4c04f832301e10ca623197bc864701dc845802908c65ef404d415b82b609aa18fc6d70a3d08c60cc83a9085a274a09cc747029103b606e815114c5027e06680f903c610c402680ed010611b4bae8f2109d6027c03d96e91dea005c00c85bb23760204041807b2dd216ec04e813900e6095443489251baa09c41ab93272a4d04e6041807b2dd203c412a9681124a04e40a5409f81da0a8c490975d09d613a45e8846d094a01344e4809f046216ec8dd8080813f017c04d8f8b0f521f740b282a3124203bc0d29181013e09aa118cf210cd2167c42d93a3276103b606680f903c610c4076975d09d611b4790804d064600c403d84a5046201ec04d84a5063e0202118c09d0922182c9de82f904d6070419297492e6208c2192c25301e10c8e2dd807b013a5ba41078ef5034a0064993890481db5d74252804d139225fc191809f00ee00c412f941501da5acc1ae92f303250c8e4bd8076813f5d74252804d13924fa404f801901d90c7e9fe90e085ab174c16a4311af0a04aa187c6ff0e0606d2184c5bb01f10c160e6904103690c063818257057e3e743d484771e0e41da17ec07b02290bee12b82f685f314c424342c995020b2456542f7a88609aa10cc2190255038e41280e282af055c0b682068207040caf4411185461a4408842ef820a1132172c11d013a5f042e5813485c75b7409a40a7804a423a007c1a908f2467400780a685bb1814133915907190b6e25382dc81c7128c07140d380b2034a163c837058d0b6646e8352834f16540d342d78c1e0cca16ac4850cb90886971822085a73cfc3a286ef0ac90b4629a835a859f045418781e8858f181413093ff236e4352162c14f26f203f215fc25701150af601484632e3904e695c82708003000409c42b1800224b2153c00130c50a9600094ec85430004afe4299800255a2072c00101c90a560008b38851f000459d428b80022c62144c00118ad0a0e0008eca8503000459f427f80022f5213ec00118b109de0008c5084d70004734424380022dda11fc0011ac908f60008d628477000472442378002316a11ac001181d08ae0008c12843f00045f842178002317a10ac00118c1084e0008c78841f000469442078002345a101c0011acd08060008c6283e3000462e41e9800233920f1c0011cfd077e0008ecc83b7000472341d580023a720e9c0011d25073e0008e9e839b000474d41c9800230ca0e3c0011ac107160008ec4836b000476441b1800233620d7c0011d6506b60008eb08347000475b419f800238ea0cec001188506560008eb482f30004673417780023b1a0b1c0011d9d05860008e2a82bf0004725415d800239120aac0011bf9052e0008de28293000470341478002383209ac001193904ae0008dec824b00046714121800233a208ec001195d04560008cca8213000459e40f9800239ca078c0011cb903be0008e82819b000465f409b8002387a040c0011cf901de0008d3880d70004740406580023042024c0011829008e0008d56801300046a3400780022de2001cd9d0003000c00080230012031c0249391000201ec0038061160638c2024c0010012031c03d8049004700040048003000e01841bd8d3e8013000c004800700c2368a001c06b0936000401180c700f6000c03283b3289e480c17f406580d6000401180c700f601269c8809a80070004001845f00d6008c063807b0092397ca718e18809300040018023018e01ec035849b01de3862001c0010046031c03d806b00060e1a011c06b0106126c004800100460a8c03d80d7009200b422f83b3289e515c95f824f05fe20b42db84c529c601946cf40498012000c9c78d8a8047012403580092a56008a024c06b0046012407c845f000e123c004820306460f7a011c009004501ae0358001000e301400080cd054601ec03b808100120454a708d9e80d7020403b849b00d503360038001019a301408440cd80ee020400080cd018e01ec6a494e11a4501de003800100ee301403b80810936001c000811d289e20ac23684a710463df42c984e528ea) (ReplayFast.packedGroup 6 0x3dc17e8175007600040bd810d1dd25ae4075410d8e06217c42087ef03a653fc28b40eb8392248402a84a30a7201fc77491fd014610cc4568273023e03ac0e940f780aa5364008c0e310bd0006291812b000244c400884331082074c781854e81db59740a540d983021c6406c934481af03c47f6814b00aa09e4b2e40d5a03e119c34c40cb8e6619b44b34057801a01da026c03b04f2192a007c59509c5003602a800d001e026c7c587a31dd25ad2006c00900d6003c04d800d009a3e2c3d48f0700ae032ca378080819703c413583190d6603ba02bcf8b0f463ba400680f124a63e2c3d18ee504e60d2c02b834501d9015ec1f814a809b013407c400d809a03e47c587ab10ca078c006825707d500360f185bb1f161eac43287a710265adc00681e308661eb417685f50072128c3d1882310de00ac8dd84412e0a132c268845d0f121b0c36f80cb034a015c11a87088197174421a40578e76165402b404d809a032c004800f0106027406a80d70239035602680d501cf425406640d781ee044406b40d58056013402a80e708de032c0199613098a0352073c4a3024a49e43d18ee91046163c29181a5074e512c92940d5ac220202026c00f009a026a065c1e3001201ac065800f01363e2c3d185f5074d032e040800f01364254066804d9f161e8c774888a801f0024035804d0196003c135802b03c617d4acf93510b6e5c6c040400f81ce09e400480e704e6013406a800f01e2097412283570219035600c80f100920974234938108f6120c37b84468197039c139804d04f2248400780f100920d2c8ba846900320844b09912d13860d840a5404d81f2039c026805516ba09e41398433001e00ec03f846322be02040788049091e16848ba820d0422605c135817111a6032c43b404d81ce0024007803b009a0a0c0ca805f248e073a026c00f013a09e402680d52cbe06ba06ac05f01f10136251800f00b200ac041809d03aa03540e9804d1e1e16ec23185a110224d2c84740e7801e0154251812301ce03e2091c00f00aa128c7dc87b10f4a463c015808505ee03f204fc09f0329047e33f868d06c21a1a08dc43305d90136251802b08c6457c0268ea104e653bc8e7824f058a4c22065c7a301961e9a073c463009903461ab9523294d032e7b780e6809b00ac7dc89270f621e94408957f257500860b9941e801f033403d80d1001e018407b804d01f1003e02680550056190c0a181e3019a03e484a80810bea128c29181730246034423795350c1a00cc1518921005600842c485a5175e09ac11094292ae2046c139800f04fd0156004806a809b033403d804d08da438a026c04d0196017c041843703c6015421282cd01fe03ba02ac0810296048c06896dd035216242c69101041603bc2db8416809b017c0f1812305462484068846d009a438ca9a90ff025a08b48528055058d032e23690fb0b42048c068805f21c654d487f93fb023e078c24780ca823f0a8c490811e828701ec1678178824f083c11e81bb047d030e25383930286551a055c0c904c20e4cace83d7003a06cc1b1409984de6162049c0c325b9002603081e30012026413586310125026604980990012270c06640998132027c091807b01a211bc05540938126052a086c9c3029503d647b83b712cd002607a8009013201ec049809f2cae049c1358187021a148c14c870308d23f7a093c09922ca027a086c1492f0a0492004c09901ea024c04f8207001201ec10989b30f621f2c0d4809d01aa5e1488b826b038e0564391828e81eb026404f90df00ed02860e38149024a00d499280a08127027407a808301320b5403d80d5013e501c030812704fa31540e281d503d212840158173231e089c01d92ff0f461e9c3d491f503363ba47b78f0708ba460c02e8273021a3c8430594a704d63f94331835d0126077a093c09d01ea020c04c82d500f6035404f940700c20c1410281270e9e169404b82e9054e11cc7d2846904d209aa153c60b013a020c03d918f0f4e3dbc3d18ee90f562004012803b01aa01847dc90b504e6066ca53826b26120ac47f28703068a0e441f38209021a0a9c02e4269894a4b8c79085a502fa10743574127810601ec06a8141012e1bf44b381270e65081607a8305004a00ec04e808301320b5403d80d5013e501c0e68269040a50dc82e82270b4a1e8c3d383e71dd23dbc5ed902d00b90c1604c82d500f60332102c07b0106081403081cd04d21284a1b88810f561e8c13988011dd2182c85a819b294e09ac1588fe5068a0c12102c02b04090b5604f846900c2078c04f809905aa16942128669053a0a8c348940700c2129479093b128863f847fe83e285ab027c07a8099280e00ac0418081288609ac15882bf0f523c1c30480ee8443501c1974205824a048429181730dfa43da07ac09f062e01dc234806105aa1d3c04b82e90132169404f848d02f601ec98d8ed909ae137c11984a51e424b8c11084eb09e213cc7d0820501ea0d0c8b2919e85ab027c234809f091a018498d8ed909ae137c25292e305aa1a5487842d5a01a0e3c0a082d4862f026404f97f300ed0bdea038080851f050406940eb8b8e0c5a04cc09b01320a3c0759731094205947c592ff0f463b94a6e40eb8132027c17b918f0f46129407542f781320a3c0d284a1013e059497f85f102490a3e04d8099051e))) (q (ReplayFast.packedGroup 6 0x3bc3a78320801b00b40a78057006201c4039818501f24aec3d18ee500ea061400640758002031c03d92bb0f463b945c28045086601f41b2821f04760bfc6ea97db01ba16dc29587ff23de14a4acb85090bf206ac26584d1217901ce01880f9010200040638071005a053c03d809b12e24aea038c04d00ed00b6026807700d6015c039826b04a201c40168001018e01ec072808b0f463b943d5884d170a01fc0408075013501fe04d8f2b237617ac8af4075891e1d1c0a585310ada1be438f81a701dd01ce01880f900ae0004063807b170a01d4040817300e601d404080570002031c03d8971043101d60008b85018e504cb53814080e70bfc13289b880e300c407c40578002031c0784055980a2e12007c49f001e0962026c37b000100ee2c7820e80634cfc0008033018e01ec143803b1efe11bc2db961300ee03c40f18255006100ee03b846f0002031c078806103c609541438033089616dc03d809b02da02243d588650c3a11dc23987a31046046413594c10336182c9c9829b2bfe00ec026814b06ae3ffcab3858f0b02171490284e5202a146a026c001018e01ec04d819b10e500ee00080c700f6026c023829f10e6052a018c09b03c601ac0b691ec8007000c07e820e800703f40a8820680030004001402f818e0184017959d019a129c061938108ba48ac07c402f8396567400e839300c2129caa383db087100a600e90c88027009c051401180a6129c234837c800b001489588411dca00363a3814a801313340d1400582d205440a44001800a0004040400580ea004c02b8491001a00240148031007608ec2fa97cd04d600bc0c193bb2faa093c03980e300220a9437c859f000900ee02b802900624ef4004806b04d6015c014803b12f603c201dc07507e603aa014c0cd0052003404d402f88661284b988dd52e9244c2014c0290027004c006805700ea595c04f819f03a609e406796b501e6068c3da81550fda14c482380ec8027015c009965712f606c2009c02700ae003400997bd08ba4fe407c401380ea184404e819f006a5e24135810f2f0a3752006c057005e0034009803b009a3c94053404dacae074a01dc057005e0034009803b009a01d4004843300aa073c926812a80ab015c845800c802741f48458114801b015c000800d25e60492006c001005e0734026800d00b2004c05081ac8027009c01d804d0002052406e852b035201d400481770bea015c01781cd094201fc219913105da097c0a787d300264a7409b820d08fe4002017c2a300ea1844004804d00aa00bc03a82a3111a21c43db80a8809b015c03a80090c22040c06a867300e2025c035807b00ea17d439d804d0199035607b805680e301c417580750942184400082fd039a399401d84910b424a04a3384d509ba1be406a81071f02477c6294107a776005cb2a8bda81ab01d400481cf0bea00040e681c90f621ed47b6886f0c3e010c127827305ae0352038c0750012184400081070ce6025c03881d3280e0732038c001020e01ec03a8009021205dc09285f500e10426a0380f8820f2fdcbf981ac8207015c3a780750012184407b8258802301d400894d681ef00045fb808081e7037415540edaeaa09aa075c25301c701d49d680e30fcd036624286010c06189499640cfad6a09e406740d786360c2c0949302819f1ecc42887b510de128c39d8595034a566484d407580020034004807700d6078c04080750b4249d40c4907d01e20334067814b280e0af407c40cf89225e1406e826b23c61cac13783450ad60acc634407580020204004806b001a01dc04e809b034a01d407896b50f621ecc3e587dd01361d1c0a581830a620364809826b069a03ba03ac09b034a00240358001010201940068077013a488413680cd00ea222c07787b30b2a12ac3ee814b069a040c13540a3822603ca038c73b0099010e2fa909a8003015c03880430002028c0f1914b01f1028e21b8001008601c405180cf073a078a051d61f03c501c602a807f0bea01c4051843723fa203c18490cc8147000402180cf21ba03e2038c0010086437c21980f8808701c4b98852300aa128c0218dd5222e1f3c3e987b3014642d408e40a380e2000402a8539244225f40ed811b033d010e0388169013a0704b98800100aa128c29c804312fa48842c780a3259e052a051c155035e17d48988309086222ba021cb9f0b1e01c40b497310a4600041518055094614e4a6e813502120a54171825f0f9e3b94098959b01d63e0c3d987d70e7a064c93081a103ba0d941728043064e4872038c00101ae48347f6826b0136015403880ed0bea028a038c001241a00240388b9f050101c601a825f0c0a437424682a3124211a4178931b1db2485c08383610696092c16082bb2cc2007403840d79fda09ac04d800101ae03dc91081e281ef026c5cf80cc81db2e7c0f440eb973e06c206bc70300aa0c2499e884910ca1e22054c27921b248d48da813500f65cc2000c0f10002035c13580550152026a051d33d074e2102000c00103c601ec051803b0199028e02a80a304f203b4051849300f6035c135809d04ce145c02a8efd0f62128c03f852302ea492c07c40a3800201ec06b826b00aa128c03f809d05fa07540ba803b0926148c188817b30f6028c3d882670a2e492c0e9400180f6035c13580550946027430885f50e06) (q (ReplayFast.packedGroup 6 0x9ac06380cd050a5f7c2538f6b01860be40cd8127007e17cc01e80e5171e272c0ed87a90fba0d3206ec001018600ac2f78001012601f4135802b018e03340f180ef01ba06d4079820281bb00ac03e809301ba078c3998077000201f413580c7019a00ac04980ef07ee0c3c12b85a70591037603e802b0e6609ac049810301ee077c0e2870101b9040e01585ee81ef00ac2d3802b00fa09ac187889881df03dc10780ef02b903de84f8167041d037615881990b4e17bc4f0407da886024c00080dd00fa0b9c093407da88601f2075c0010a0258fa03ec0012bd601f206ec3ef000101f6000808301ba09dc16c82e700f9037600083ef0002020c01580c7019a169c2f780dd0cda00fc17a85230e7608ec14186fd08150376173800081af077cab781c4807f0004015815f007e058a043cbcf010e1d843ae8ad2810f2b543b18b1080fb04340e24075804a01d201fc1bb03bd00f6000826b049e41e4093825703c500ae00080870b3e024c01580c9036605fc86d402b8002021c2cf80c7007a03e426d80d7000200f407c808700561c6c38782a3124211a4a8a971b2482234201ec001010e00ac38d870f01ee0a8c490803d000e049c33495150d32181c2e99098807b03dc06e402b800203dc0438531018e033408180f9005619a40838127022605947c587a90fba00f420081d8807b00040b280c7019a3e2c3d387bd262e3dbc3d1811300fa10cc07b80870b3e57b42318289050640248b1887700c614a42de85b9007e00f426284cb045219f478687f707d209aa015c001010e14c408180f90b3e03dc1518921018e03340158053020e043c093816105220a7c089881908c63dac120896d0f4255142eb8dd709f6018c11180ea821f03dc0438531020603e406ec1e30002031c06e41078002031c06682a3041e0cac0ed410389b612248f540f7810e14c48cc40878002596c04381e3005f0004040802f0135021e04380930002031c06680f92bda01da043c0010126043c2348107020603dc1488049054624840fc8f211ed61394275824110b6066c36b80770102000417d80c7019a009404387a91e0e1e8c411809b0a4605b42c787950b061be4a5f410f820e040c07b806103c5040e00082a3124203240d984250b4a5b3414e8209020649c207bc001020e024c06380cd01ee049c01284a708d207e49c084eb021e076c11d815d26a2573c135410f8002024c0938f8b0f521f740f1800111a2014c25382a31242031c066810d0b1e3bb40cd8f6b2b9a0a34b7886d72cc103de02482a3124203dc000848b094e11a40fc84e909da105422240f78002041c024848b05462484253846903f2234427584e90436105431d918b088a16cc29a912d037a175407b41078cd2041c00084a71319041e000826b0cd619a404980c7019a0ac40838109024e009415f87a91e0e04349a8933d04750436000815d037605da084d65b0001041e33581e282070004063828d081e5a6a07bc31d10b61b5c8a340f382de03be012830081db1c0437e8e6c81d7265c4c385e31329038e12a8c2881bb57b406640d580fa10cc7e48a2d08c6417478c87a30f4e16f42dc8771079209d42948f6f099641ac33e81172a41033e23485d712ba49c418f40b383660dba058d04b07464322054c29b1f2a182cbc69242814f256c3a98968814706d40b98202814305043c689e8813f03f4150409da57641a4835409982420034039815e80e301c43b0875b14bd022626d812f088901ee4f48ad5278e2a1a039c07300f501e6007807680a3129c000400f80a201e40008fa9011203c41f9800f0aea052a044c00100a2004403c836501360304099948f05b901460088001012a0144044808081273ea4000408980023ea4000809507d9004601a80010926018417884a71c2e11a45b582b7002101e60008079006a09acba28061002101e6000807904d609bc3208aef0032022424180b1048d022603c826b04de190400c80150002024c0c6826b2fb609aca098623048e58d40a0845b11a213bcb53407980f209aa03fc25b0c7501e6000940b01020146028809a80e7031c000407194661d4c51840558e9e165439d880880571b5c210400d801e09ac0668001001a02fc04c8b852ede03e2006c077001e09ac066802b00aa020400684c528450156000909500e100ae0e5802b0102000c03b80cd0002425402a402b80ee055c01580850f4e1ea43de8f070296033400684c500e501d6b078ba680e7475c93681d110e501c607c97d91709015e170853106ae3ecc80f96d101660be202ac00d098a003c13580f9170a012ebee9126801f03340258001001a003c03b84db01f22e14302816b01f24aec3d18ee5091e1d1c0a584a705f1003e00080c72c1a4adc602814b001e01aa025c00d098a000406380f10102012c05f807704a212e2025c001018e03c41f9808102d201940248365039601540cc807711e223ac00080c707a63fe412782c3009601e407c845d17c10156040800100aa21e407c4055886e014600080f900ae0154028405781f21334a11807680a30334027d67f01f1001629c8004809b163c11240318b4a06cc305905110f62f64027805106ba04fca80402d8642068a006c031000200340308b8501f10036026802d001a0004063807b033200b4006804d0002031c03d818f0a6200c407c8b852516) (ReplayFast.packedGroup 6 0x1d4c56a40e781aa1d3c08a81e7023901c62ac8070814f00b404480d50e9e024c01b818d0316035c053896912b6259c3ad83b112910156365808901aa12142d8860f01fa039c38b818b05d208dc02a8bee81cf1b2c24285b10c1e03f4241808901aa1d3c0168fd70e5e039c35480930a3245bc0f980f681fb00b42b284db1e9a019c0ce40e78c1e120c04480d50e9e00b47eb872f0d52024c8b780f703e6113a072c3b101ed0226016806701f2122408780d50e9e043404440d5805a035406380e701fa03940af820303be501c12a8097028e061c04940e5805a03940c040cf819e02fc0b340e581ce12240fd80fd01ce00dc06b80e481fb595c073c02d03110356073803701aa031c0e5802d01f2035c01a93bd04d6089c0bf81130379039e06a80f901cb00b409184692e36025cb1a813281ab00b40334089823201ee4ef8f35022d00de016806701ce03e2016c02d006e167c0864037809200da025c9cb034e3c52022c1a711d100de01b807b001e01dc06c804b008a09aa03dc02d09b65a9c086404b806e1cac2b484c52dfe01ec07c8531001e01dc07e804a806f003c06c807b0a6201842ac85570112035484b80d7006e05ba06ac00f00ee09ac06c8089008b03e40228061018e0944035822b01a9022603d852d005a0ba4234808881b301cc04cc00d013501ee01682e901b2123c038c051090d01061138070805b504c01681cb0082050c04c800f027e123c2cf807b098a136c26a84dd01f2109c60191a50b6e18f41278f6100ed010604c813f005a072c135800f001a035c030958d0b3e45040208786813300b40e580c704d60fcc007800d01ae03dc4a44065843a0232016c02d0b42026a016c00f00ee00b409f848f09b615945d0852f0a5a01240329216805b031c135825103de003c09f81c10b6e00b404c807b01f228b40394099818e09ac12884c501f20394acb402d80c2026410b821502c6035401641c183de018424786371742180c30084d509ba070434c8c030401070616f819d051608dc5f780d500e5018e0d38062827f1c7c063800f04d6070404c8203027e05c44e587ab0fda069c15a82af02ae014c0288273025e02f4ada8146838307bc389871f00c21d142d08157001e031c07b81c1001a032411380d71221070607b8157047651c40af408d8c0a4ffc1268265011900462348010837b009c1f982b50fd21fac3ce8f6f00c6017422e800b26361314a7341bb86060c34079418583ce048206dc0d700b30034107403780b200da06bc05901b5033602c80d681930164064406d80da0332034c069019904b623780cc80e701cc066403380660332062c0c5019902ae05580cc808f011c06640cf821e033a06ac0d5018d02262458088806304b40184057830a015a06cc47f01b1027604e80c683734174063416d9e32031a008c01102d9063e0c780c68367030488d40d1818603420d8c0510a0d06be02893808357030c16841a9820640fa0d3c227018d034e02c93f901b6034a0d2c00d03b5068606680470255067e0838122832709540f1418f85fe083a0bfc17f03c5062603380f88167019c0d7407180e2197a03dd25b0e3e4e2a000c0b3000100ae015807a814300ac050403180620002014c0290001015e02b8000830f21f4000407f805601fa058c0b1000100b6015802c830707e40004181805609620bfc02b030d05ee0158f4a82f300ac11841759f0a0002046c08d000105be16d800082db0dd400040978056025a0b5cf930001059ea57800082c3606c0004159ae4e00020abc02b0549054e597800082a35ddc00040a9815200020a5c02b2e5d050e015973e828341bc000413f80562c1209ec02b1ed104dea238000826b58e4000410182020002099c8d1000104c646e8000825f45c4000412d83ae0002033c0010056019a095cf95000104a689c8000824f3dac0004125989a000204ac0950001048e5728000824300ac9e3411fa6b6000208ec8870001046e8a1800082332034000411790f6000208ac02b1ec904460158f66817302e400040db8056036a05ac0b5000102f605e8000821f12a4000410d80560502084c02b0ce1041e149800082070a6c00040f7805610b2079c02b085d03c6015842881df00ac13840dd852e000206bc02b045d011e0238000819300ac11940c7805603c2062c0c5000103060608000817702ec00040b7816e0002061c1b3000102fe0dc8000815b02b400040af815e0002055c0bf0001014e029800080b723644a2805b1221024e015866e8117415c000408580560c1c189842e80fb412c000403f8f020d0ca0e90c280570004858809b007e00ac0a5403f8002031c066803f02a6009404287a31dca1d1a02fd393000100fe0498076807b13e4000402f80022b94234867901d61412015c09300ee000401e809300fa09ac01580c7019a00940178061007e03e4083816b010a1ea43ee805f033657b48c081de80bf000401782911ed500fe5258000805f000406380cd004a00f4049807d04d600ac01780c903664a24b6682b1007e19b41429489049e022c3d48f0701ae017c0618bb3032900fe000807d007a02ac017c001007a03e403e80e5018e0334012809304d600bc01f810702260fdc04287a90fba16540f0402f805e04f4000403d821200f2061c1b526a2058a01ec00101ba1224298809300fa)))) (q (q (ReplayFast.packedGroup 6 0x5ac04f4059800201bc0d3805900021d3c06b8089021a28ba044c003001e031c3a783fd02ba076c37e810d14ad0166001805900f61d3c07b80410002023c06b800f03123e0c1cc81170126169c2f794d5148901ee037800080b3000402c806f8156015202cc74f07aa03dc09e80591fda070a02cc0d700010106000874f00b201040f580888083000c0008059015a031c3a7804101820794061809f021a2532020c00300de000402c80af018e1d3c0c480550b4e02ac246807b008101be030809100b200043a781ed0f3e029a02cc74f00de3cd408b874f218201ba02ac091018e000406b805900aa09540d240918002003c06b809080ab000c000800d018a01540ae8173041d01be3a7806f012b043408c406f80021d3c048806f012a028c0fb80a7821a01c2051c0030002030405180c7014e09ac1fa89d50e020202053c0010182028c063874f014e25340498265036d029e3a7887529e9028e001814f0562027c068833529e90256001809100021d3c06b85a7001e024c038409180060004006808100e602ac107818f02e60152037c05100060cec36380010e9e024403780f1018207d404a809f02620d5c0a080df0289025619d874f00de03c400081f5029602543028265021a03fc245863c812b1d3c04989dd13d21d4c4f5409180061b1c000874f062a0c3418980dd07a202f400d801d049a5dd41228485012657dc0a6808f01820f7404f826b27b24c52047c0010e9e035c13180f681130cec0bd407b80f60dca037c33b01e501ae4a389e2808f040419e96e48003011c03080010e9e26f4035810d12d101ae030873b00d5016e39d823e808f000c03781c5018e011c0e3825500021d3c494805b012501be03780010e9e016c04982830e7625a479a93e72d620922037c6fd008e01bc0018001018e1d3c2c685230b4e248c0c78169001a0ff40898f3680df011c000805700b6010e021860880b701f400e812a8087010c03940578006053c1588057013d010e2c686fd018e2124425886510de21343d69055047e01bc021873b3089011e0008239031100060008047001e3c8c0c44047808e000447b874f0219011e001804700020ac404f805b02d2083c02bc0c306ae617c02b405b82e6011e0018001018e011c030800f04ca09ac15883f511e2000c0bb874f0e76535447e4047800600043a78067038a06b479181c7008e09ac02d809302ee23dc04f816502ba06ac39d874512d1016e000874f0006019c0d681c51e46071c023826b049e000c00a81870691011e001836502e20c3c39988fa800300ac0008047029e031c132826b07ea016c13980fb00ed016e0018047000209940cc8197018600a602880ba8003000c0238001021e00a40cb8199018600b608180ba805300041d08015805204aa000c74f000206240a7809300b603b41d680150059016e3a78093029e03d4001874f0195011e00180c70e9e003c0488263026a09ac399809307ea00ac0768ad5030a0472015c00301010006001824f018e1d3c0238001001e0624131812b1e4609ac39980930102053c1fa870100e600aa000c74f006e093c000814f00e60156001874f00aa003402c815d218a148c3d48f0b2c5e3c1c37e80f90a960694019812d3029000600180c70e9e0154000826b05620fd44e8807301ed00063a7805504ca011c3a780010256024a000c003001a011c3a789dd013e00049a7839715fa005cb6c8057824a030c24080b680ab000c03985ee8003000c006809f00025b6402c4037800601cc2d34015802a1be407a4015943e000c063874f0b4e14342818511002a0aa402d81030e9e4f9cbe380f4802b0cfc9e6844b088a005423d80cd020e047a016c94901ea1d844ad40178006071c37e823c8013000c23e847b02a2027c4e980090206046408d8f3500510026004848b012e031c23f801714e2054c3a58ad7005a095439d8282805b51c411f4017800611f40a8809f13a600242458097076e0e844a4847f08f607940fb807127ce400c05e40098006125407f80a3036a080c0d180090a4609941964003805a000c24481888007031c04480d50e9e00dc01680550b420624049808f00063e0c13180c9044e03dc0ab8a2e800700b404480d50e9e015404985a1006e035c00180f702ae2522001c08f005a01542d0818909b6022406a874f012600dc06b88f7000614c42b680c725721ca400b80e1089a015c2db827d03e2038c003408f811e00b402a85a10312136c04480d50e9e024c01b8561012a035c4b4896712ca1d54363850d1292111c0888121067604f40dd80190732022c122409580aa1584047802d011203543a780930312063413d81111e4d023e01680550b42062426d808901aa1d3c01b96b106e645043cf8f3f27ce5784124824d003a02d404780d680ab022406a874f005a015416984db0311015602a8133005a11a40c44071822a2a4c3b0875b1629015606a874f005a1b2c02a868f0d2614b426a80fd0ace029cad440558b9e031c04480d5006e00b402a807100ce034c09180b3032a17d439d849f13d6191c43587a520aa008c04a81b302b60552091c0c701aa00dcb7f80c9044e039e52c8a430eb60b2a069c02d0312031c01b846901a501c604480d50e9e00b4049405580aa031c04480d50e9e00b404980a704d60fd4038811501ce03da08aca9315ae) (q (ReplayFast.packedGroup 5 0x20401fc073006f463c3d38813143203e201ac001013601cc0c0848b003611a401a816c806718142458469030606bc09984eb0192023434585052566022c06e84f109e61a343a6803e8037181424580c7049e094409b826b00fe11a489f8132802f041429b4009801e083a000c0030012020c00b80010e9e031c13582b1021a0fd4128817900960312004c00300121d3c00b87330df20004063806104d6003c0e382b101b601ac02d93c32102226a00bc017021e00243a780b10206007405e8a350129005e0008017018a026200bc003002e00243a780c70036024c01985ef0b4e01540c482631f06039452d40338006000406080770102078c0b980428037006c00b8091018e00043a7810d044e00cc0ff81fd03ee0e944c389b110ea03a4513403584e60194099403381ce002200dc0090e9e3cfa00bc001006e032403d40098002002406280c9008100263a78009010a010419b80cd00f50026004800f0082000401b80548013005c0418055000600243a7810d002e020c01a80410002031400d80a3013e0222004c74f021a005c063800907fa01040008f2700e24f342868033006f032406240338006020c0c4800101ae05740ed818f00d23eb405240178082000401b80410e9e005c9e6803300ed005e3a7810d001201040009629010e162400b80c90155005e001803500021d3c00b80db07f2006c04f40098e9e043400440339db20622004c00900660164063804104461d3c04393cd1db22b545648acf002e01b4001858d03890026075800880db186482d94368067000c03380b320ce06b2004c18900da016401a80010e9e4c6c047844b088a00cc00480d6811f000c01a804100021d3c9e693dd1e4e023c37883bd03ee169a047c74f279a2b4c047865b0bc22b42047c003021e1d3c029811f0b4d01b656080598082000401bc0c900d900d600180350082088c000874f018e09ac2d3803707ea03040fb82b113aa1c040e38251011d00d6001805900821d3c0508f3500aa003c13585ef0312262c01a848d2e06453a051c33f0db2033433f83130e9102863a780a680b31d3c02c8f35014d0166001800101820ac413580c700b201ac128806b0002031406383f50082088c047d05b139501ae0018001018216340e3405980060004063826b07ea0304158804113a22b2c4c5837705e64f644f6401b818605f40d5801a80831d3c086808f0006000402c80c5018e0304020874f029e0ac404f80c30356006c79381ff044e01aa00dcf350e8a1d240a2801b02c1023e00080590e9e0434020808f03ee07fc050408f80b20104000808703ea344a044c0a103ee021a037c003029e) (ReplayFast.packedGroup 4 0xfcc1358fed04c60014262930d0212043c0d491cd0572005a005c003005a0054030800f004200341f3800b038e001c009804e8017000c010800d0016044c13b802d002a003c029806107ce027407c8013805e00ca005c021001a49ec3d387bd1ede009400a800f00a6044c01e80130016012201ec021001a031c1f9826b002a00b439082270192246c0df8543007a2452016c0030002005400786110042031c1f9826b001a072c0da820324f61ea478385a70bde013403a902b028e133c3838357127d00560008015021e060200ac0010302000c01081cb018e0fcc13581892ede01140c8802d02760052022c021018e0fcc13581892ede014c022804680a7000c010816502d2071a023c021119a0032022c021001a072c02380448093069c02e402181360084024404b8006071c23187bf040e030c08e404987ce01e4021c00100ce025c0c082e9021a00d401181030006071c2918007021e014c093811f025e066c05f809f040e445c772846912da210409986d7019e1a9caf14035818205d2010c09b006a01040108043024e0474139816d0189010e001819b018642e40a440218136008401a404180c2064c06340218002018404b810d07ce010417485230b4a014c02484690266033c26281b102160082020c061031100d6001809b006a))) (q (q (ReplayFast.packedGroup 3 0x14008800d00160604087802b0026083c01d8103034e009c089816903c202e43ed803927a5004e00080050016060402081b8802300440c4400d83120034008c001000a060408180350016043c04b810d018e03241138011035201f400f801d0032046c0ac801300de26aa009c00300be043c23e8031057241cc1778536802300140638227049e03bc15a841d0fd24584021400d8016004406b400b801a002c062809a801700040d08180800b000c01081cb018e00341f9826b0016035c0078fed0312001409c814902261f343e48f6f098a4c6c22e8062800b00040018021001a072c00580d7001e025c0c4848d018e) (ReplayFast.packedGroup 2 0x6c7e487ab0fda00240078057000a032411388e903ce0ab413980288013031c00280c920a5001e03c800a80030004005800f0056004412180070046080c2318ee70012012c208842300a2067c0944011806e00aa006c00b001e01dc00281b90016018400d400b800206040c4800d00161234054400b8002)) (q (ReplayFast.packedGroup 1 0x2c007800101ae003401f802a8003000c005800f00c200ac0638001000e002400d800502e6032411388e912160eb40cc4005818e001c00580610002) (ReplayFast.packedGroup 0 0x364005800f00ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42063 : (runProg 6 (evenMask 217) (s42063,get4 s42063 0) p42063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 49] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h47 h52 h56 h74 h82 h85 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s42063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z824,Z5262,Z824,Z824⟩,⟨Z1628,(R (R Z6356 u18 18) u82 82),Z1628,Z1628⟩,⟨(R u101 Z2732 101),Z7359,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3861,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1175 85),Z5492,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1895 101),Z6730,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2932 121),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4774 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),Z5851,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2260 108),Z6891,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3174⟩,⟨⟨Z705,(R Z4933 u56 56),Z705,Z705⟩,⟨Z1514,Z6090,Z1514,Z1514⟩,⟨(R u47 Z2404 47),Z7066,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3313⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3661,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z982 91),Z5341,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1650,(R (R Z6393 u18 18) u82 82),Z1650,Z1650⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7405 u18 18) u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z322 u8 8),(R Z3977 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1199,(R Z5634 u56 56),Z1199,Z1199⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6776,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 Z2950 57),Z7675,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z608,(R Z4804 u8 8),Z608,Z608⟩,⟨(R u27 Z1395 27),Z5960,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,(R (R Z6932 u18 18) u82 82),Z2276,Z2276⟩,Z3199⟩,⟨⟨Z729,Z5066,Z729,Z729⟩,⟨Z1534,Z6121,Z1534,Z1534⟩,⟨(R u108 Z2474 108),(R (R Z7092 u18 18) u82 82),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3742,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1073 85),(R Z5393 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1737 u38 38),Z6522,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2805,Z7451,Z2805,Z2805⟩⟩,⟨⟨Z381,(R Z4657 u56 56),Z381,Z381⟩,⟨Z1237,(R Z5713 u56 56),Z1237,Z1237⟩,⟨(R u121 Z2109 121),(R (R Z6800 u18 18) u82 82),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7767,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z656,(R (R Z4845 u8 8) u56 56),Z656,Z656⟩,⟨(R u91 Z1430 91),Z6005,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2339,(R (R Z6958 u18 18) u82 82),Z2339,Z2339⟩,Z3239⟩,⟨⟨(R Z772 u111 111),Z5116,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1551,(R (R Z6238 u18 18) u82 82),Z1551,Z1551⟩,⟨Z2584,Z7136,Z2584,Z2584⟩,Z3420⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3811,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1125 85),Z5431,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1831,(R Z6627 u104 104),Z1831,Z1831⟩,⟨Z2856,(R (R Z7509 u18 18) u82 82),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z450 65),(R Z4744 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5776,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2160,Z6847,Z2160,Z2160⟩,(R u57 Z3112 57)⟩,⟨⟨Z680,(R Z4888 u8 8),Z680,Z680⟩,⟨(R u85 Z1493 85),(R (R Z6046 u18 18) u82 82),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2371,(R Z7010 u104 104),Z2371,Z2371⟩,Z3280⟩,⟨⟨(R Z803 u8 8),Z5176,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),(R (R Z6293 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2655 52),(R (R Z7310 u18 18) u82 82),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z828,Z5297,Z828,Z828⟩,⟨Z1635,(R (R Z6362 u18 18) u82 82),Z1635,Z1635⟩,⟨(R u101 Z2740 101),(R Z7374 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3868,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1180,(R Z5505 u56 56),Z1180,Z1180⟩,⟨(R u101 Z1936 101),Z6736,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2936 121),(R (R Z7556 u18 18) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4782 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),(R Z5857 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2264 108),Z6899,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3181⟩,⟨⟨Z712,(R Z4962 u56 56),Z712,Z712⟩,⟨Z1518,Z6096,Z1518,Z1518⟩,⟨Z2435,Z7071,Z2435,Z2435⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z1009 52),Z5352,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1654,Z6454,Z1654,Z1654⟩,⟨Z2790,Z7424,Z2790,Z2790⟩⟩,⟨⟨Z331,(R (R Z4035 u8 8) u56 56),Z331,Z331⟩,⟨Z1206,(R Z5649 u56 56),Z1206,Z1206⟩,⟨(R u101 Z2000 101),Z6781,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2973 121),Z7694,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4809 u8 8) u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1401 27),(R (R Z5974 u18 18) u82 82),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z6938 u104 104),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3203⟩,⟨⟨(R u47 Z739 47),Z5072,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1538,Z6128,Z1538,Z1538⟩,⟨Z2511,Z7108,Z2511,Z2511⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5402,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1761 u97 97),Z6558,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2829 u56 56),(R Z7466 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z387,(R Z4717 u56 56),Z387,Z387⟩,⟨Z1241,(R Z5734 u56 56),Z1241,Z1241⟩,⟨(R u10 Z2124 10),Z6819,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7807 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4855 u8 8) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1468 u21 21),Z6019,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R Z2350 u38 38),Z6976,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3260 u111 111)⟩,⟨⟨(R Z776 u111 111),Z5125,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u27 Z1558 27),Z6249,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2591 u82 82) u116 116),(R Z7151 u104 104),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3441⟩⟩,⟨⟨⟨Z179,Z3818,Z179,Z179⟩,⟨Z1135,Z5443,Z1135,Z1135⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6669,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2894,(R (R (R Z7514 u18 18) u82 82) u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u10 Z471 10),(R Z4752 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5784 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z6862 u104 104),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z684 10),(R (R Z4900 u8 8) u56 56),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1502,Z6056,Z1502,Z1502⟩,⟨Z2378,Z7024,Z2378,Z2378⟩,Z3291⟩,⟨⟨Z807,(R Z5188 u56 56),Z807,Z807⟩,⟨Z1609,Z6305,Z1609,Z1609⟩,⟨(R u52 Z2662 52),(R (R Z7318 u18 18) u82 82),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5307 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1642,(R (R (R Z6370 u18 18) u82 82) u104 104),Z1642,Z1642⟩,⟨Z2753,Z7386,Z2753,Z2753⟩⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,⟨Z1184,Z5587,Z1184,Z1184⟩,⟨(R u101 Z1940 101),Z6745,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2941 121),Z7633,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4788 u8 8),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1385 91),(R Z5869 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2268 108),Z6920,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3188⟩,⟨⟨(R Z719 u74 74),Z5039,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1524,Z6106,Z1524,Z1524⟩,⟨(R u47 Z2443 47),Z7079,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3692,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z5371,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1658,(R Z6463 u104 104),Z1658,Z1658⟩,⟨Z2796,Z7432,Z2796,Z2796⟩⟩,⟨⟨Z336,(R Z4297 u56 56),Z336,Z336⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5668 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6787,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2977 121),(R Z7742 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z640,(R (R Z4822 u8 8) u56 56),Z640,Z640⟩,⟨(R u91 Z1422 91),Z5985,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),Z6945,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3207⟩,⟨⟨Z751,(R Z5084 u56 56),Z751,Z751⟩,⟨Z1542,Z6145,Z1542,Z1542⟩,⟨(R u121 Z2525 121),Z7116,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3754,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,(R Z5408 u56 56),Z1109,Z1109⟩,⟨(R u99 Z1808 99),(R Z6608 u104 104),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2837,Z7478,Z2837,Z2837⟩⟩,⟨⟨Z396,(R Z4735 u8 8),Z396,Z396⟩,⟨Z1247,(R Z5743 u56 56),Z1247,Z1247⟩,⟨(R u10 Z2137 10),Z6827,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u52 Z3070 52),Z7840,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4861 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u85 Z1475 85),Z6029,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2355 u38 38),Z6986,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3265⟩,⟨⟨Z784,Z5141,Z784,Z784⟩,⟨(R u91 Z1580 91),Z6256,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2595 52),Z7170,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3447⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,⟨(R Z1147 u82 82),(R Z5460 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1879 37),(R (R Z6717 u18 18) u82 82),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7521 u18 18) u82 82),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4757 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1329 u18 18),(R Z5813 u56 56),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2252 108),Z6881,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z688 10),Z4904,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1506,Z6062,Z1506,Z1506⟩,⟨(R u47 Z2385 47),Z7035,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3297⟩,⟨⟨Z814,Z5192,Z814,Z814⟩,⟨Z1618,(R Z6319 u104 104),Z1618,Z1618⟩,⟨(R (R u52 Z2673 52) u56 56),Z7340,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z5320,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1646,(R (R Z6378 u18 18) u82 82),Z1646,Z1646⟩,⟨Z2771,(R (R Z7399 u18 18) u82 82),Z2771,Z2771⟩⟩,⟨⟨(R Z297 u69 69),Z3883,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1189 85),Z5601,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z6765 u18 18) u82 82),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z2945 121),Z7650,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4795 u8 8) u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1390 91),(R Z5923 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2272 108),Z6926,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3195⟩,⟨⟨(R Z723 u74 74),(R Z5052 u56 56),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1529,Z6111,Z1529,Z1529⟩,⟨Z2450,(R (R Z7084 u18 18) u82 82),Z2450,Z2450⟩,Z3351⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R (R Z1041 u82 82) u116 116),Z5377,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1726,Z6488,Z1726,Z1726⟩,⟨Z2801,Z7442,Z2801,Z2801⟩⟩,⟨⟨(R Z349 u69 69),Z4515,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1232,(R Z5702 u56 56),Z1232,Z1232⟩,⟨(R u121 Z2096 121),(R (R Z6794 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),Z7756,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z645,(R Z4836 u8 8),Z645,Z645⟩,⟨(R u91 Z1426 91),(R Z5997 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2329,Z2329⟩,Z3211⟩,⟨⟨Z758,Z5093,Z758,Z758⟩,⟨Z1547,Z6233,Z1547,Z1547⟩,⟨(R u52 Z2544 52),(R Z7129 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3412⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z5414 u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6620 u104 104),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2845,(R (R Z7501 u18 18) u82 82),Z2845,Z2845⟩⟩,⟨⟨(R Z404 u104 104),(R Z4740 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1251,(R Z5757 u56 56),Z1251,Z1251⟩,⟨Z2148,(R Z6840 u104 104),Z2148,Z2148⟩,(R Z3100 u116 116)⟩,⟨⟨(R u10 Z676 10),(R Z4883 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1482 85),Z6038,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2365,Z6995,Z2365,Z2365⟩,Z3271⟩,⟨⟨(R Z798 u8 8),(R Z5153 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),Z6270,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2642 u116 116),Z7301,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3470⟩⟩,⟨⟨⟨Z192,Z3837,Z192,Z192⟩,⟨Z1158,(R Z5477 u56 56),Z1158,Z1158⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6723 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2918 57),(R (R Z7529 u18 18) u82 82),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4765 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z5843 u56 56),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2256 108),Z6886,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3158⟩,⟨⟨Z695,(R Z4917 u56 56),Z695,Z695⟩,⟨Z1510,(R Z6072 u104 104),Z1510,Z1510⟩,⟨(R u47 Z2392 47),Z7057,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3305⟩,⟨⟨Z819,(R Z5218 u56 56),Z819,Z819⟩,⟨Z1623,Z6344,Z1623,Z1623⟩,⟨(R u37 Z2712 37),Z7350,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z825,(R Z5264 u56 56),Z825,Z825⟩,⟨Z1629,(R (R Z6357 u18 18) u82 82),Z1629,Z1629⟩,⟨(R u101 Z2734 101),Z7360,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u85 Z1176 85),(R Z5495 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1896 101),Z6732,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2933 121),(R (R (R Z7545 u18 18) u82 82) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4777 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),Z5852,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2261 108),(R Z6893 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3178⟩,⟨⟨Z706,Z4942,Z706,Z706⟩,⟨Z1515,Z6092,Z1515,Z1515⟩,⟨(R u47 Z2405 47),Z7067,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3314⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨Z989,Z5342,Z989,Z989⟩,⟨Z1651,(R (R Z6394 u18 18) u82 82),Z1651,Z1651⟩,⟨Z2780,(R (R Z7408 u18 18) u82 82),Z2780,Z2780⟩⟩,⟨⟨(R Z323 u8 8),(R Z3979 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1201,Z5636,Z1201,Z1201⟩,⟨(R u37 Z1974 37),Z6777,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),Z7676,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4806 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1398 27),Z5966,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6934,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3200⟩,⟨⟨(R u47 Z731 47),Z5067,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1535,Z6122,Z1535,Z1535⟩,⟨Z2477,(R (R Z7093 u18 18) u82 82),Z2477,Z2477⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3743,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1077 85),(R Z5399 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1752,(R Z6538 u104 104),Z1752,Z1752⟩,⟨Z2806,Z7452,Z2806,Z2806⟩⟩,⟨⟨Z382,(R Z4659 u56 56),Z382,Z382⟩,⟨Z1238,(R Z5721 u56 56),Z1238,Z1238⟩,⟨(R Z2112 u97 97),(R (R Z6803 u18 18) u82 82),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7768,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z660,(R Z4847 u8 8),Z660,Z660⟩,⟨Z1446,Z6006,Z1446,Z1446⟩,⟨Z2341,Z6971,Z2341,Z2341⟩,Z3246⟩,⟨⟨(R Z773 u111 111),Z5117,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1552,Z6245,Z1552,Z1552⟩,⟨(R Z2588 u116 116),(R Z7146 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3432⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3813,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1129 85),Z5432,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u52 Z1834 52),(R Z6628 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2858,(R (R Z7510 u18 18) u82 82),Z2858,Z2858⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4747 u8 8) u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5779 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u74 74),(R Z6857 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u57 Z3116 57)⟩,⟨⟨Z681,(R (R Z4890 u8 8) u56 56),Z681,Z681⟩,⟨Z1496,(R (R Z6047 u18 18) u82 82),Z1496,Z1496⟩,⟨Z2374,(R Z7013 u104 104),Z2374,Z2374⟩,Z3283⟩,⟨⟨Z804,Z5177,Z804,Z804⟩,⟨(R u91 Z1598 91),(R (R Z6294 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2656 52),(R (R (R Z7312 u18 18) u82 82) u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z829,(R Z5299 u56 56),Z829,Z829⟩,⟨Z1636,(R (R Z6363 u18 18) u82 82),Z1636,Z1636⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7375 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3873,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1181,(R Z5538 u56 56),Z1181,Z1181⟩,⟨(R u101 Z1937 101),Z6737,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2938 121),(R (R Z7564 u18 18) u82 82),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z560,(R Z4784 u8 8),Z560,Z560⟩,⟨(R u91 Z1382 91),(R Z5858 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2265 108),Z6900,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3183⟩,⟨⟨Z713,Z4981,Z713,Z713⟩,⟨Z1520,Z6098,Z1520,Z1520⟩,⟨(R u47 Z2437 47),Z7072,(R u47 Z2437 47),(R u47 Z2437 47)⟩,Z3321⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3689,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1021,Z5363,Z1021,Z1021⟩,⟨Z1655,Z6456,Z1655,Z1655⟩,⟨Z2792,(R Z7426 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z332,(R Z4175 u56 56),Z332,Z332⟩,⟨Z1212,Z5656,Z1212,Z1212⟩,⟨(R (R Z2032 u38 38) u56 56),Z6782,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2974 121),Z7695,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z618,(R Z4810 u8 8),Z618,Z618⟩,⟨(R u27 Z1402 27),(R (R Z5975 u18 18) u82 82),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6940,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3204⟩,⟨⟨(R u47 Z740 47),Z5077,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨Z1539,Z6130,Z1539,Z1539⟩,⟨(R u121 Z2516 121),(R Z7110 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5403,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1762 u97 97),Z6562,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2830 u56 56),(R Z7467 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z390,(R Z4719 u56 56),Z390,Z390⟩,⟨Z1244,Z5736,Z1244,Z1244⟩,⟨(R u10 Z2126 10),(R Z6821 u104 104),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7815 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4856 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1469 u21 21),Z6020,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2351 u38 38),Z6979,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3262 u111 111)⟩,⟨⟨Z777,Z5127,Z777,Z777⟩,⟨(R u27 Z1559 27),Z6250,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2592 u82 82),Z7160,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3443⟩⟩,⟨⟨⟨Z183,Z3820,Z183,Z183⟩,⟨Z1136,(R Z5450 u56 56),Z1136,Z1136⟩,⟨(R u99 Z1848 99),Z6713,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2900,(R (R Z7516 u18 18) u82 82),Z2900,Z2900⟩⟩,⟨⟨(R u10 Z472 10),(R Z4753 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5785 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6871,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z685,(R Z4901 u8 8),Z685,Z685⟩,⟨Z1503,Z6058,Z1503,Z1503⟩,⟨Z2379,Z7025,Z2379,Z2379⟩,Z3292⟩,⟨⟨Z811,(R Z5189 u56 56),Z811,Z811⟩,⟨Z1614,Z6312,Z1614,Z1614⟩,⟨(R u52 Z2663 52),Z7333,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),(R Z5309 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,(R (R (R Z6371 u18 18) u82 82) u104 104),Z1643,Z1643⟩,⟨Z2758,Z7387,Z2758,Z2758⟩⟩,⟨⟨(R Z294 u69 69),Z3879,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1186 85),Z5591,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1941 101),Z6746,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2942 121),(R Z7644 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4789 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1387 91),(R Z5870 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2269 108),Z6921,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3192⟩,⟨⟨(R Z720 u74 74),(R Z5043 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1525,Z6108,Z1525,Z1525⟩,⟨(R u47 Z2444 47),Z7080,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z5372,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6464 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2797,Z7434,Z2797,Z2797⟩⟩,⟨⟨Z346,(R Z4299 u56 56),Z346,Z346⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5689 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6790,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2978 121),(R Z7745 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z642,(R Z4826 u8 8),Z642,Z642⟩,⟨(R u91 Z1423 91),Z5986,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),(R (R Z6947 u18 18) u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3208⟩,⟨⟨Z752,Z5089,Z752,Z752⟩,⟨Z1543,Z6146,Z1543,Z1543⟩,⟨(R u121 Z2529 121),Z7118,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3756,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1110,Z5409,Z1110,Z1110⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6617 u104 104),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2839,Z7486,Z2839,Z2839⟩⟩,⟨⟨(R Z401 u104 104),(R Z4736 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1248,(R Z5747 u56 56),Z1248,Z1248⟩,⟨(R Z2138 u44 44),Z6829,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R Z3075 u44 44)⟩,⟨⟨Z673,(R (R Z4864 u8 8) u56 56),Z673,Z673⟩,⟨Z1476,Z6030,Z1476,Z1476⟩,⟨Z2358,Z6989,Z2358,Z2358⟩,Z3267⟩,⟨⟨Z787,(R Z5144 u56 56),Z787,Z787⟩,⟨(R u91 Z1584 91),(R Z6262 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u99 Z2632 99),Z7171,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3449⟩⟩,⟨⟨⟨Z189,Z3830,Z189,Z189⟩,⟨Z1148,Z5462,Z1148,Z1148⟩,⟨(R u37 Z1880 37),Z6719,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2909 u104 104),(R (R (R Z7523 u18 18) u82 82) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4758 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z5819 u56 56),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u108 Z2253 108),Z6882,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z689 10),Z4908,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1507,Z6063,Z1507,Z1507⟩,⟨(R u47 Z2386 47),Z7036,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3299⟩,⟨⟨Z815,Z5202,Z815,Z815⟩,⟨Z1620,(R Z6320 u104 104),Z1620,Z1620⟩,⟨Z2700,Z7341,Z2700,Z2700⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),(R Z5323 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,(R (R Z6380 u18 18) u82 82),Z1647,Z1647⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7400 u18 18) u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z298 u69 69),Z3888,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1190 85),(R Z5604 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1961 37),Z6768,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2946,(R Z7661 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z596,(R Z4797 u8 8),Z596,Z596⟩,⟨(R u91 Z1392 91),Z5954,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2273 108),Z6929,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3196⟩,⟨⟨Z724,(R Z5053 u56 56),Z724,Z724⟩,⟨Z1530,(R (R Z6113 u18 18) u82 82),Z1530,Z1530⟩,⟨Z2451,(R (R Z7085 u18 18) u82 82),Z2451,Z2451⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1069 85),(R Z5378 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1733 u38 38),Z6494,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2802,(R Z7445 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z350 u69 69),Z4561,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1233,(R Z5703 u56 56),Z1233,Z1233⟩,⟨(R u121 Z2100 121),(R (R Z6795 u18 18) u82 82),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),Z7757,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z647,(R Z4837 u8 8),Z647,Z647⟩,⟨(R u91 Z1427 91),(R Z5998 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2332,(R (R Z6953 u18 18) u82 82),Z2332,Z2332⟩,(R u47 Z3219 47)⟩,⟨⟨Z761,(R Z5098 u56 56),Z761,Z761⟩,⟨Z1548,Z6234,Z1548,Z1548⟩,⟨(R u52 Z2553 52),Z7131,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3413⟩⟩,⟨⟨⟨Z161,Z3799,Z161,Z161⟩,⟨(R Z1121 u18 18),Z5415,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6622 u104 104),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2850,(R (R Z7502 u18 18) u82 82),Z2850,Z2850⟩⟩,⟨⟨(R Z405 u104 104),(R Z4741 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1252,(R Z5770 u56 56),Z1252,Z1252⟩,⟨(R u108 Z2154 108),Z6842,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3105⟩,⟨⟨(R u10 Z677 10),(R (R Z4885 u8 8) u56 56),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1483,Z6040,Z1483,Z1483⟩,⟨Z2367,Z6998,Z2367,Z2367⟩,Z3274⟩,⟨⟨(R Z799 u8 8),(R Z5161 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),Z6282,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2649 52),Z7304,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3471⟩⟩,⟨⟨⟨Z193,Z3841,Z193,Z193⟩,⟨Z1167,(R Z5484 u56 56),Z1167,Z1167⟩,⟨(R u101 Z1889 101),Z6725,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2925 57),(R (R Z7530 u18 18) u82 82),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4766 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z5847 u56 56),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2257 108),(R (R Z6887 u18 18) u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3160⟩,⟨⟨Z699,Z4922,Z699,Z699⟩,⟨Z1511,Z6077,Z1511,Z1511⟩,⟨(R u47 Z2398 47),Z7058,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3308⟩,⟨⟨Z820,Z5258,Z820,Z820⟩,⟨Z1625,Z6345,Z1625,Z1625⟩,⟨(R u37 Z2714 37),Z7351,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z826,(R Z5273 u56 56),Z826,Z826⟩,⟨Z1631,(R (R Z6358 u18 18) u82 82),Z1631,Z1631⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7361,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3864,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1177 85),(R Z5503 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1901 101),Z6733,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2934 121),(R (R Z7554 u18 18) u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4778 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R Z5853 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2262 108),Z6895,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3179⟩,⟨⟨Z707,Z4945,Z707,Z707⟩,⟨Z1516,Z6094,Z1516,Z1516⟩,⟨(R u47 Z2406 47),(R (R Z7068 u18 18) u82 82),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z1007 52),Z5345,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1652,Z6449,Z1652,Z1652⟩,⟨Z2781,(R (R Z7409 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R Z324 u8 8),(R Z4007 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1202,(R Z5639 u56 56),Z1202,Z1202⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6778,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R u57 Z2955 57),Z7685,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4807 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1399 27),Z5968,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z6935,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3201⟩,⟨⟨(R u47 Z733 47),(R Z5069 u56 56),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1536,Z6124,Z1536,Z1536⟩,⟨(R u108 Z2480 108),(R (R Z7094 u18 18) u82 82),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3373⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3745,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5400,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1759 u97 97),(R Z6540 u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2821,(R Z7462 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z384,(R Z4711 u56 56),Z384,Z384⟩,⟨Z1239,Z5724,Z1239,Z1239⟩,⟨Z2117,(R (R Z6804 u18 18) u82 82),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7805 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4849 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1447,Z6017,Z1447,Z1447⟩,⟨Z2342,Z6972,Z2342,Z2342⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z774 u111 111),(R Z5123 u56 56),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1553,Z6246,Z1553,Z1553⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z7149 u104 104),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3434⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3816,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1130 85),(R Z5439 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u52 Z1837 52),Z6662,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2887,(R (R Z7511 u18 18) u82 82),Z2887,Z2887⟩⟩,⟨⟨(R u10 Z460 10),(R Z4748 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5780,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,(R Z6860 u104 104),Z2170,Z2170⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z682 10),(R (R Z4898 u8 8) u56 56),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1500,(R (R Z6048 u18 18) u82 82),Z1500,Z1500⟩,⟨Z2376,(R Z7014 u104 104),Z2376,Z2376⟩,(R Z3285 u56 56)⟩,⟨⟨Z805,(R Z5179 u56 56),Z805,Z805⟩,⟨Z1603,(R (R Z6296 u18 18) u82 82),Z1603,Z1603⟩,⟨(R u52 Z2657 52),(R (R Z7314 u18 18) u82 82),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,Z5300,Z830,Z830⟩,⟨Z1640,(R (R Z6364 u18 18) u82 82),Z1640,Z1640⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7376 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z285,Z3874,Z285,Z285⟩,⟨Z1182,(R Z5568 u56 56),Z1182,Z1182⟩,⟨(R u101 Z1938 101),(R Z6740 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2939 121),(R (R Z7565 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z565,(R Z4786 u8 8),Z565,Z565⟩,⟨(R u91 Z1383 91),(R Z5859 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2266 108),Z6917,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3186⟩,⟨⟨Z717,(R Z5008 u56 56),Z717,Z717⟩,⟨Z1521,Z6100,Z1521,Z1521⟩,⟨(R u47 Z2438 47),(R Z7074 u104 104),(R u47 Z2438 47),(R u47 Z2438 47)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,Z5366,Z1032,Z1032⟩,⟨Z1656,(R Z6461 u104 104),Z1656,Z1656⟩,⟨Z2793,Z7428,Z2793,Z2793⟩⟩,⟨⟨Z334,Z4183,Z334,Z334⟩,⟨(R Z1222 u8 8),(R Z5659 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6783,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2975 121),Z7720,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z621,(R Z4811 u8 8),Z621,Z621⟩,⟨(R u27 Z1404 27),(R (R Z5976 u18 18) u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),Z6943,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3205⟩,⟨⟨(R u47 Z742 47),Z5078,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1540,(R Z6137 u104 104),Z1540,Z1540⟩,⟨(R u121 Z2519 121),Z7112,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3750,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5404 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1763 u97 97),(R Z6605 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2831 u56 56),Z7476,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z391,(R Z4733 u8 8),Z391,Z391⟩,⟨Z1245,Z5737,Z1245,Z1245⟩,⟨(R u10 Z2135 10),Z6823,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7816 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4857 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1470,Z6025,Z1470,Z1470⟩,⟨(R Z2353 u38 38),Z6980,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3263 u111 111)⟩,⟨⟨Z778,(R Z5134 u56 56),Z778,Z778⟩,⟨(R u27 Z1560 27),Z6252,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7161,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3445⟩⟩,⟨⟨⟨Z186,Z3823,Z186,Z186⟩,⟨Z1137,Z5452,Z1137,Z1137⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6715,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7519 u18 18) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4755 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5798 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2250 108),Z6872,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z686,(R Z4902 u8 8),Z686,Z686⟩,⟨Z1504,Z6060,Z1504,Z1504⟩,⟨Z2380,Z7026,Z2380,Z2380⟩,Z3293⟩,⟨⟨Z812,Z5190,Z812,Z812⟩,⟨Z1616,(R Z6317 u104 104),Z1616,Z1616⟩,⟨(R u52 Z2667 52),(R Z7335 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z5316,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,(R (R (R Z6372 u18 18) u82 82) u104 104),Z1644,Z1644⟩,⟨Z2760,Z7395,Z2760,Z2760⟩⟩,⟨⟨(R Z295 u69 69),Z3881,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1187 85),(R Z5594 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1957 u104 104),Z6747,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2943 121),Z7646,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z577 10),(R Z4792 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1388 91),(R Z5871 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2270 108),Z6922,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3193⟩,⟨⟨Z721,(R Z5047 u56 56),Z721,Z721⟩,⟨Z1527,Z6109,Z1527,Z1527⟩,⟨(R u47 Z2445 47),Z7081,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5375,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6469,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2799,Z7438,Z2799,Z2799⟩⟩,⟨⟨(R Z347 u69 69),(R Z4353 u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5691,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),Z6791,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2979 121),(R Z7746 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z643,(R Z4827 u8 8),Z643,Z643⟩,⟨(R u91 Z1424 91),Z5987,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),(R (R Z6948 u18 18) u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3209⟩,⟨⟨Z753,Z5090,Z753,Z753⟩,⟨Z1544,Z6148,Z1544,Z1544⟩,⟨(R Z2537 u97 97),Z7122,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3388⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3757,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1111,(R Z5412 u56 56),Z1111,Z1111⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6618 u104 104),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2841,Z7487,Z2841,Z2841⟩⟩,⟨⟨(R Z402 u104 104),(R Z4738 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1249,(R Z5748 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2144 108),Z6833,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u108 Z3090 108)⟩,⟨⟨Z674,(R (R Z4872 u8 8) u56 56),Z674,Z674⟩,⟨Z1477,Z6031,Z1477,Z1477⟩,⟨Z2361,Z6990,Z2361,Z2361⟩,Z3268⟩,⟨⟨Z789,Z5146,Z789,Z789⟩,⟨(R u91 Z1585 91),(R Z6264 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u99 Z2636 99),(R (R Z7293 u18 18) u82 82),(R u99 Z2636 99),(R u99 Z2636 99)⟩,Z3451⟩⟩,⟨⟨⟨Z190,Z3833,Z190,Z190⟩,⟨Z1155,Z5463,Z1155,Z1155⟩,⟨(R u37 Z1881 37),Z6720,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7525 u18 18) u82 82),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4761 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1355 u82 82),(R Z5834 u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2254 108),Z6883,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 Z690 10),Z4909,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1508,Z6064,Z1508,Z1508⟩,⟨(R u47 Z2388 47),(R (R Z7054 u18 18) u82 82),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3301⟩,⟨⟨Z817,(R Z5204 u56 56),Z817,Z817⟩,⟨Z1621,Z6325,Z1621,Z1621⟩,⟨(R u37 Z2703 37),Z7343,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z5330,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1648,(R (R Z6390 u18 18) u82 82),Z1648,Z1648⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7401 u18 18) u82 82),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z300,Z3890,Z300,Z300⟩,⟨Z1193,Z5606,Z1193,Z1193⟩,⟨(R u37 Z1962 37),(R Z6771 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2947 57),(R Z7664 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4800 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1393 91),Z5956,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z6930,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3197⟩,⟨⟨Z726,Z5060,Z726,Z726⟩,⟨Z1531,(R (R Z6114 u18 18) u82 82),Z1531,Z1531⟩,⟨Z2455,(R (R (R Z7087 u18 18) u82 82) u104 104),Z2455,Z2455⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1070 85),Z5379,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1734 u38 38),Z6509,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2803,Z7447,Z2803,Z2803⟩⟩,⟨⟨(R Z352 u69 69),Z4563,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1234,(R Z5704 u56 56),Z1234,Z1234⟩,⟨(R u121 Z2102 121),(R (R Z6796 u18 18) u82 82),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2998,Z7758,Z2998,Z2998⟩⟩,⟨⟨Z648,(R Z4838 u8 8),Z648,Z648⟩,⟨(R u91 Z1428 91),(R Z5999 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2335,(R (R Z6956 u18 18) u82 82),Z2335,Z2335⟩,(R u47 Z3231 47)⟩,⟨⟨Z764,(R Z5111 u56 56),Z764,Z764⟩,⟨Z1549,Z6236,Z1549,Z1549⟩,⟨(R u52 Z2555 52),Z7134,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3415⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3805,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1123 85),Z5416,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1818,(R Z6624 u104 104),Z1818,Z1818⟩,⟨Z2853,(R (R (R Z7504 u18 18) u82 82) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4742 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1253,Z5774,Z1253,Z1253⟩,⟨(R u108 Z2155 108),Z6845,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z678 10),(R Z4886 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u85 Z1487 85),Z6042,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2368,Z6999,Z2368,Z2368⟩,Z3276⟩,⟨⟨(R Z801 u8 8),(R Z5174 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z6284,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2650 52),(R (R Z7308 u18 18) u82 82),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3472⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3854,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1168,(R Z5490 u56 56),Z1168,Z1168⟩,⟨(R u101 Z1891 101),Z6728,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z7540 u18 18) u82 82) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4767 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1368 27),(R Z5848 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2258 108),Z6889,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3172⟩,⟨⟨Z700,Z4924,Z700,Z700⟩,⟨Z1512,Z6078,Z1512,Z1512⟩,⟨(R u47 Z2401 47),(R Z7060 u104 104),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3311⟩,⟨⟨Z821,Z5259,Z821,Z821⟩,⟨Z1626,(R (R Z6354 u18 18) u82 82),Z1626,Z1626⟩,⟨(R Z2722 u21 21),(R Z7354 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z827,(R Z5294 u56 56),Z827,Z827⟩,⟨Z1634,(R (R Z6361 u18 18) u82 82),Z1634,Z1634⟩,⟨(R u101 Z2738 101),(R Z7371 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3866,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1178 85),(R Z5504 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z6734 u18 18) u82 82),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R u121 Z2935 121),(R (R Z7555 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4780 u8 8) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z5854,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2263 108),Z6898,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3180⟩,⟨⟨Z711,(R Z4948 u56 56),Z711,Z711⟩,⟨Z1517,Z6095,Z1517,Z1517⟩,⟨(R u47 Z2407 47),Z7070,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3316⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3668,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u52 Z1008 52),(R Z5348 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1653,Z6452,Z1653,Z1653⟩,⟨Z2784,(R (R Z7410 u18 18) u82 82),Z2784,Z2784⟩⟩,⟨⟨Z326,(R (R Z4033 u8 8) u56 56),Z326,Z326⟩,⟨Z1203,(R Z5648 u56 56),Z1203,Z1203⟩,⟨(R u101 (R u99 Z1997 99) 101),(R (R Z6779 u18 18) u82 82),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R u57 Z2956 57),Z7691,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4808 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1400 27),(R (R Z5973 u18 18) u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6936,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3202⟩,⟨⟨(R u47 Z734 47),Z5071,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨Z1537,Z6125,Z1537,Z1537⟩,⟨(R (R Z2485 u104 104) u111 111),Z7107,(R (R Z2485 u104 104) u111 111),(R (R Z2485 u104 104) u111 111)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5401,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1760 u97 97),Z6546,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R Z2827 u56 56),(R Z7465 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z385,(R Z4715 u56 56),Z385,Z385⟩,⟨Z1240,(R Z5728 u56 56),Z1240,Z1240⟩,⟨Z2122,(R (R Z6805 u18 18) u82 82),Z2122,Z2122⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7806 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4852 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1457,Z6018,Z1457,Z1457⟩,⟨Z2345,(R Z6974 u104 104),Z2345,Z2345⟩,Z3259⟩,⟨⟨(R Z775 u111 111),Z5124,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u27 Z1554 27),Z6248,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2590 u82 82) u116 116),(R Z7150 u104 104),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3436⟩⟩,⟨⟨⟨Z178,Z3817,Z178,Z178⟩,⟨(R u85 Z1131 85),Z5441,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1840 u35 35) u44 44),Z6665,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨Z2889,(R (R Z7512 u18 18) u82 82),Z2889,Z2889⟩⟩,⟨⟨(R u10 Z463 10),(R Z4751 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5783 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z6861 u104 104),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z683 10),(R (R Z4899 u8 8) u56 56),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1501,Z6054,Z1501,Z1501⟩,⟨Z2377,(R Z7015 u104 104),Z2377,Z2377⟩,(R Z3288 u56 56)⟩,⟨⟨Z806,(R Z5187 u56 56),Z806,Z806⟩,⟨Z1606,Z6301,Z1606,Z1606⟩,⟨(R u52 Z2661 52),(R (R Z7317 u18 18) u82 82),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5303 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1641,(R (R (R Z6369 u18 18) u82 82) u104 104),Z1641,Z1641⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7385,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1183,(R Z5583 u56 56),Z1183,Z1183⟩,⟨(R u101 Z1939 101),Z6742,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2940 121),(R (R Z7566 u18 18) u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z566 10),(R Z4787 u8 8),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u91 Z1384 91),(R Z5863 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2267 108),(R (R Z6918 u18 18) u82 82),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3187⟩,⟨⟨(R Z718 u74 74),(R Z5038 u56 56),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1522,Z6105,Z1522,Z1522⟩,⟨(R u47 Z2439 47),Z7076,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3326⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3691,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1036 u82 82),(R Z5369 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1657,(R Z6462 u104 104),Z1657,Z1657⟩,⟨Z2794,Z7431,Z2794,Z2794⟩⟩,⟨⟨Z335,Z4231,Z335,Z335⟩,⟨(R (R Z1224 u8 8) u56 56),Z5661,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6785 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2976 121),Z7721,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z639,(R Z4815 u8 8),Z639,Z639⟩,⟨(R u91 Z1421 91),Z5982,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),Z6944,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3206⟩,⟨⟨(R u47 Z744 47),Z5081,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1541,(R Z6138 u104 104),Z1541,Z1541⟩,⟨(R u121 Z2523 121),Z7115,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3752,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5405,Z1095,Z1095⟩,⟨(R u99 Z1799 99),(R Z6606 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2833,Z7477,Z2833,Z2833⟩⟩,⟨⟨Z393,(R Z4734 u8 8),Z393,Z393⟩,⟨Z1246,(R Z5739 u56 56),Z1246,Z1246⟩,⟨(R u10 Z2136 10),Z6826,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z3052,(R Z7817 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z671,(R Z4858 u8 8),Z671,Z671⟩,⟨(R Z1473 u21 21),Z6027,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2354 u38 38),Z6982,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3264⟩,⟨⟨Z783,Z5136,Z783,Z783⟩,⟨(R u27 Z1571 27),Z6254,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z7162,Z2594,Z2594⟩,Z3446⟩⟩,⟨⟨⟨Z187,Z3824,Z187,Z187⟩,⟨Z1141,Z5457,Z1141,Z1141⟩,⟨(R u108 Z1859 108),Z6716,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2907 u116 116),(R (R Z7520 u18 18) u82 82),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4756 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5805,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2251 108),Z6873,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z687,(R Z4903 u8 8),Z687,Z687⟩,⟨Z1505,Z6061,Z1505,Z1505⟩,⟨Z2381,Z7034,Z2381,Z2381⟩,Z3294⟩,⟨⟨Z813,Z5191,Z813,Z813⟩,⟨Z1617,(R Z6318 u104 104),Z1617,Z1617⟩,⟨(R (R u52 Z2672 52) u56 56),Z7337,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z5317,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1645,(R (R Z6377 u18 18) u82 82),Z1645,Z1645⟩,⟨Z2762,Z7397,Z2762,Z2762⟩⟩,⟨⟨(R Z296 u69 69),Z3882,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1188 85),Z5596,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1958,Z6764,Z1958,Z1958⟩,⟨(R u121 Z2944 121),Z7649,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4793 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1389 91),Z5910,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2271 108),(R Z6924 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3194⟩,⟨⟨(R Z722 u74 74),(R Z5051 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1528,Z6110,Z1528,Z1528⟩,⟨Z2449,(R (R Z7083 u18 18) u82 82),Z2449,Z2449⟩,Z3343⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3708,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z1040 u116 116),Z5376,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1712,Z6484,Z1712,Z1712⟩,⟨Z2800,Z7441,Z2800,Z2800⟩⟩,⟨⟨(R Z348 u69 69),(R Z4355 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1230,(R Z5694 u56 56),Z1230,Z1230⟩,⟨(R u121 Z2093 121),Z6792,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),(R Z7747 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z644,(R (R Z4834 u8 8) u56 56),Z644,Z644⟩,⟨(R u91 Z1425 91),Z5990,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2325 u111 111),(R (R Z6949 u18 18) u82 82),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3210⟩,⟨⟨Z755,Z5091,Z755,Z755⟩,⟨Z1546,Z6158,Z1546,Z1546⟩,⟨Z2541,Z7126,Z2541,Z2541⟩,Z3390⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3763,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1115,(R Z5413 u56 56),Z1115,Z1115⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6619 u104 104),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2842,Z7488,Z2842,Z2842⟩⟩,⟨⟨(R Z403 u104 104),(R Z4739 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1250,(R Z5749 u56 56),Z1250,Z1250⟩,⟨(R u108 Z2145 108),Z6837,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z675,(R (R Z4879 u8 8) u56 56),Z675,Z675⟩,⟨(R u85 Z1481 85),Z6032,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2362,(R Z6993 u104 104),Z2362,Z2362⟩,Z3270⟩,⟨⟨Z793,Z5147,Z793,Z793⟩,⟨(R u91 Z1586 91),Z6269,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u99 Z2639 99),Z7297,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3469⟩⟩,⟨⟨⟨Z191,Z3835,Z191,Z191⟩,⟨Z1156,(R Z5469 u56 56),Z1156,Z1156⟩,⟨(R u37 Z1885 37),Z6721,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7528 u18 18) u82 82),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4764 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1356 u74 74),(R Z5839 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2255 108),Z6885,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3155⟩,⟨⟨Z691,Z4911,Z691,Z691⟩,⟨Z1509,(R Z6070 u104 104),Z1509,Z1509⟩,⟨(R u47 Z2389 47),Z7056,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3303⟩,⟨⟨Z818,Z5216,Z818,Z818⟩,⟨Z1622,Z6326,Z1622,Z1622⟩,⟨(R u37 Z2708 37),Z7347,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z5333,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,(R (R Z6392 u18 18) u82 82),Z1649,Z1649⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7403 u18 18) u82 82) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3891,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1194,Z5607,Z1194,Z1194⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6773,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u57 Z2948 57),(R Z7665 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4802 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨(R u108 Z2275 108),Z6931,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3198⟩,⟨⟨(R u47 Z728 47),Z5061,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1533,(R (R Z6116 u18 18) u82 82),Z1533,Z1533⟩,⟨(R u108 Z2473 108),(R (R Z7089 u18 18) u82 82),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1072 85),(R Z5386 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1735 u38 38),Z6510,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2804,Z7450,Z2804,Z2804⟩⟩,⟨⟨Z380,(R Z4575 u56 56),Z380,Z380⟩,⟨Z1235,Z5710,Z1235,Z1235⟩,⟨(R u121 Z2106 121),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7766,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z654,(R Z4842 u8 8),Z654,Z654⟩,⟨(R u91 Z1429 91),(R Z6000 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2336,(R (R Z6957 u18 18) u82 82),Z2336,Z2336⟩,Z3233⟩,⟨⟨Z771,Z5115,Z771,Z771⟩,⟨Z1550,(R (R Z6237 u18 18) u82 82),Z1550,Z1550⟩,⟨Z2573,Z7135,Z2573,Z2573⟩,Z3417⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3810,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1124 85),Z5417,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u52 Z1830 52),(R Z6625 u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2855,(R (R Z7506 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z443 65),(R Z4743 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1254,(R Z5775 u56 56),Z1254,Z1254⟩,⟨(R u108 Z2157 108),Z6846,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3111 57)⟩,⟨⟨Z679,(R Z4887 u8 8),Z679,Z679⟩,⟨(R u85 Z1488 85),(R (R Z6045 u18 18) u82 82),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2369,Z7000,Z2369,Z2369⟩,Z3277⟩,⟨⟨(R Z802 u8 8),Z5175,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),Z6289,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2651 52),(R (R Z7309 u18 18) u82 82),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3475⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3859,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1174 u21 21),Z5491,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1892 101),Z6729,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2931 121),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4769 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1369 27),(R Z5849 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2259 108),Z6890,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3173⟩,⟨⟨Z701,Z4925,Z701,Z701⟩,⟨Z1513,Z6079,Z1513,Z1513⟩,⟨(R u47 Z2403 47),Z7065,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3312⟩,⟨⟨Z823,Z5261,Z823,Z823⟩,⟨Z1627,(R (R Z6355 u18 18) u82 82),Z1627,Z1627⟩,⟨(R u101 Z2729 101),Z7356,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42063 ok42063)
