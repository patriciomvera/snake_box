import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s40536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902398014) (lf 57349) (lf 57349)) (node (lf 6509797401) (lf 1008893187278503966) (lf 6509797401) (lf 6509797401)) (node (lf 106115557073053) (lf 9298185919634883772444) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843423) (lf 6936714436824497684488) (lf 1843423) (lf 1843423))) (node (node (lf 13356032135) (lf 3277083) (lf 13356032135) (lf 13356032135)) (node (lf 7046766601) (lf 878304193998700596) (lf 7046766601) (lf 7046766601)) (node (lf 47833655336967) (lf 7379562415175108132908) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047274597) (lf 8560172032700990390284) (lf 7047274597) (lf 7047274597))) (node (node (lf 29138736029715) (lf 3408215) (lf 29138736029715) (lf 29138736029715)) (node (lf 1071961176664227982) (lf 1035953271707844708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 846775145632071692) (lf 14966972559) (lf 14966972559)) (node (lf 1957999) (lf 84672327663636) (lf 1957999) (lf 1957999))) (node (node (lf 8043618172539944263818) (lf 94567328669740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 9371657643955939688476) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 891820486345408580) (lf 14967070931) (lf 14967070931)) (node (lf 16980549845) (lf 8117450201319434911804) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1138823) (lf 17114603713) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 954870334661230632) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 9371720695450234617886) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971941) (lf 108860778528776) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 92919001325701) (lf 3244331) (lf 92919001325701) (lf 92919001325701)) (node (lf 1342130966160048162) (lf 954870335869190202) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 40136939708425) (lf 8412580084404233699374) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 6936642382528994508814) (lf 8121032777) (lf 8121032777))) (node (node (lf 117110136316053) (lf 3440993) (lf 117110136316053) (lf 117110136316053)) (node (lf 417811) (lf 6420169582758764707864) (lf 417811) (lf 417811)) (node (lf 46734814781461) (lf 9530433550) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712696787118) (lf 122055723565076) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 6241361941) (lf 1008889888743620632) (lf 6241361941) (lf 6241361941)) (node (lf 67624193450011) (lf 6862963500321660567580) (lf 67624193450011) (lf 67624193450011)) (node (lf 12839492374438441811996) (lf 14764703795) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1693419988264583224) (lf 8781541999571487998020) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130181) (lf 864785695783780396) (lf 125905424130181) (lf 125905424130181)) (node (lf 532543) (lf 7084360464600666636328) (lf 532543) (lf 532543)) (node (lf 130307766132933) (lf 6051171644292049518604) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 774704907278172292) (lf 3440955) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3020201997) (lf 1116999922857476160) (lf 3020201997) (lf 3020201997)) (node (lf 1044945627757707400) (lf 9298059838636526469184) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1049465172316979368) (lf 7305649321597894688782) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671546515) (lf 3375473) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 8264898033328603856920) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 1071938082557026324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 111830139851395718072385586) (lf 107762474844186) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121508719730837) (lf 878300893853155356) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064504349) (lf 8264925057125391384604) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1044956071842349148) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 130855172161606) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1105927) (lf 3211535) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 1135014320024813612) (lf 11342766215) (lf 11342766215)) (node (lf 46734143692805) (lf 8486529186987256873000) (lf 46734143692805) (lf 46734143692805)) (node (lf 61029942616135) (lf 8559982881516640485388) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9530605704) (lf 3227975) (lf 9530605704) (lf 9530605704)) (node (lf 129754989961356) (lf 1117009268907638868) (lf 129754989961356) (lf 129754989961356)) (node (lf 1053962173398139018) (lf 135802302988339) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1126030764565946594) (lf 8707745986390446866446) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 101165338640520) (lf 3473785) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564839) (lf 9298113859841822457880) (lf 1564839) (lf 1564839)) (node (lf 1108003719927611542) (lf 990882084149420068) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 8707709969688055742500) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 1116999920441557020) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919622172) (lf 9371783744745506291740) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862815) (lf 8190993954647226564616) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980598973) (lf 8781695135152958406748) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 155655) (lf 17114816703) (lf 155655) (lf 155655)) (node (lf 1297089471254331416) (lf 1116999920575774750) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 139100905971885) (lf 9298275991627431346204) (lf 139100905971885) (lf 139100905971885)) (node (lf 6778806307) (lf 8117306057544056471560) (lf 6778806307) (lf 6778806307))) (node (node (lf 40133852209159) (lf 3211553) (lf 40133852209159) (lf 40133852209159)) (node (lf 128104447402121) (lf 954870335466537012) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 9298059827641410191404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032807) (lf 122055186694156) (lf 8121032807) (lf 8121032807))) (node (node (lf 46732801187861) (lf 3539287) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362461225) (lf 1144039659006836836) (lf 4362461225) (lf 4362461225)) (node (lf 1728595) (lf 9396215820) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 8117306064141126238228) (lf 7449927727) (lf 7449927727))) (node (node (lf 1946378261) (lf 878294296514854936) (lf 1946378261) (lf 1946378261)) (node (lf 12953526425) (lf 6862945485923151052828) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 16577495108) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 120958896275516) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1204363) (lf 16711950529) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 1026927928699289640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 9298194927933650157598) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 122054918258696) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 110512261243017) (lf 3178801) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 1116999922454822970) (lf 1417261) (lf 1417261)) (node (lf 1477237857281687560) (lf 7084387492795500675124) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136904835916005) (lf 8781316789903305113614) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230220957885309074) (lf 3457381) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466515) (lf 7822122132363240767512) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879364) (lf 1112511163281424398) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 909421) (lf 8560280123490093989908) (lf 909421) (lf 909421))) (node (node (lf 33537050976269) (lf 1116999920173121560) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 7895981168451274506268) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766869) (lf 14899634270) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712016057) (lf 129755526299716) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 954870334929666092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 7896071247040891846696) (lf 12953559225) (lf 12953559225)) (node (lf 128108474179749) (lf 6051198665889813790732) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1216014783430647814) (lf 3309885) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7315234829) (lf 963880284506996808) (lf 7315234829) (lf 7315234829)) (node (lf 876611) (lf 9371954901322555981888) (lf 876611) (lf 876611)) (node (lf 7449976939) (lf 8707601871202370748430) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3482023) (lf 14429642887) (lf 14429642887)) (node (lf 9002839869819446395028) (lf 6420241640352802766872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 12013748250) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007251) (lf 8781532969282489057306) (lf 2007251) (lf 2007251))) (node (node (lf 990895282651873428) (lf 878307490923020316) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570860061) (lf 9297942725255005323292) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 1062971569863491678) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846119099) (lf 122060555403356) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764803079) (lf 3326223) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 878307492130979886) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 9372080988917983051816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777123) (lf 7231862344203410636812) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5570207763) (lf 3457353) (lf 5570207763) (lf 5570207763)) (node (lf 385039) (lf 1008923977362178134) (lf 385039) (lf 385039)) (node (lf 5302181903) (lf 738665109102297096) (lf 5302181903) (lf 5302181903)) (node (lf 68726792478821) (lf 8707754993589701623822) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023591) (lf 9150620972045170425880) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 891816085010481203) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 8191237164420267802660) (lf 8121131061) (lf 8121131061))) (node (node (lf 855771350710796430) (lf 878294296917508126) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187757) (lf 8486403079600620503068) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699579551) (lf 6051198663690790535176) (lf 140202699579551) (lf 140202699579551)) (lf 16980549853)))) (node (node (node (node (lf 548883) (lf 140204578824415) (lf 548883) (lf 548883)) (node (lf 303139) (lf 774711504212951080) (lf 303139) (lf 303139)) (node (lf 9298023808194401697964) (lf 7084306415907579953182) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772475619) (lf 7305757404690416893960) (lf 15772475619) (lf 15772475619))) (node (node (lf 9740205143286557491204) (lf 3195173) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128105521160329) (lf 1026927929504596020) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 9298113870836938735660) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500754985) (lf 8560280119092047478796) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371454885892) (lf 3277149) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 368681) (lf 1144040762276560998) (lf 368681) (lf 368681)) (node (lf 14698586323) (lf 1112516660705427468) (lf 14698586323) (lf 14698586323)) (node (lf 110621361574202983892762670) (lf 7305793440084505690132) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 15944730714125) (lf 878300893584719896) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 8264898035527627112476) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 1062957276212330564) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 130854501072956) (lf 974951) (lf 974951)))) (node (node (node (lf 1597587) (lf 139654621561024) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 1144021519011135528) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 7084324435803647606824) (lf 12819325103) (lf 12819325103)) (node (lf 107598678058756990325784612) (lf 8560280116893024223240) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1269899) (lf 3391797) (lf 1269899) (lf 1269899)) (node (lf 892973) (lf 900827140743299136) (lf 892973) (lf 892973)) (node (lf 110514274869385) (lf 9372062981116543303732) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915945) (lf 7305604285601620901902) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2080579607) (lf 3457383) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337364) (lf 9371648634557661675544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785989) (lf 1112496870032703508) (lf 121510330785989) (lf 121510330785989)) (node (lf 974965) (lf 90170288537626) (lf 974965) (lf 974965))) (node (node (lf 86322065875085) (lf 756690508633669660) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 9150359765465805717532) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890928797) (lf 15838576691) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615723) (lf 8707863109667572662340) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 8486403086197690269736) (lf 581699) (lf 581699)) (node (lf 134705543946405) (lf 8117234002149041668108) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11745222791) (lf 3178821) (lf 11745222791) (lf 11745222791)) (node (lf 59927477723149) (lf 1117002668079775816) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794255) (lf 9372081006510169096264) (lf 1794255) (lf 1794255)) (node (lf 909419) (lf 103363622961166) (lf 909419) (lf 909419))) (node (node (lf 1677893641) (lf 3473779) (lf 1677893641) (lf 1677893641)) (node (lf 1515699) (lf 8264916047727113371672) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248573974) (lf 1044919782925033498) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023635) (lf 127553684439066) (lf 2023635) (lf 2023635))) (node (node (lf 2080595983) (lf 954870333855924252) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311917) (lf 7084387479601361141788) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 8190984947447971807240) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68726792364093) (lf 127558247841886) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9597689991) (lf 3227925) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1008901983371526190) (lf 1384489) (lf 1384489)) (node (lf 1026937276696404162) (lf 7822203208151649861676) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608413863) (lf 8707601870102859120652) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (node (lf 4228243471) (lf 1135024766928781398) (lf 4228243471) (lf 4228243471)) (node (lf 1695943) (lf 9127780360) (lf 1695943) (lf 1695943)) (node (lf 13429788191944845590572) (lf 127552879132686) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10404369013426501156891) (lf 3473789) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639449) (lf 6641539521041959993372) (lf 3825639449) (lf 3825639449)) (node (lf 6376087635) (lf 12617441340) (lf 6376087635) (lf 6376087635)) (node (lf 7852564565) (lf 120957285662756) (lf 7852564565) (lf 7852564565))) (node (node (lf 999903581552427150) (lf 878300893987373086) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399665309) (lf 9150539909450900865052) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161129118) (lf 8559955857719852957704) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16980353213)))) (node (node (node (node (lf 1138821) (lf 17114833121) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 878300894658461736) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 8264916051025648255006) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 107761266884616) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 10268778631) (lf 3326245) (lf 10268778631) (lf 10268778631)) (node (lf 1044936279962468488) (lf 1144021519816441908) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486466154191170060422) (lf 8486529189186280128556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258153) (lf 8707863078881247084556) (lf 7047258153) (lf 7047258153))) (node (node (lf 117110136283283) (lf 3211615) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 891811142040076302) (lf 14698569875) (lf 14698569875)) (node (lf 140203773255855) (lf 8707745989688981749780) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129237069837) (lf 900827138058944536) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638710399003) (lf 9297915703657241051164) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839492374438441861204) (lf 13289021510) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023655) (lf 108864805060676) (lf 2023655) (lf 2023655)))) (node (node (node (lf 872488965) (lf 3195139) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 878300894926897196) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 8412490009113151242280) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 8781650052977196253192) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 147337511141389) (lf 3424567) (lf 147337511141389) (lf 147337511141389)) (node (lf 4094009357) (lf 1008913531800387648) (lf 4094009357) (lf 4094009357)) (node (lf 15638012101) (lf 9298122885732774887482) (lf 15638012101) (lf 15638012101)) (node (lf 128108474212521) (lf 8559982882616152113166) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893331) (lf 3309933) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025301) (lf 8264852997332330070040) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 16577101844) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007715) (lf 8117414153830718210074) (lf 1007715) (lf 1007715))) (node (node (lf 121506572230797) (lf 878296495806578716) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 7084333436405832597532) (lf 35738222026797) (lf 35738222026797)) (node (lf 1008927827197329564) (lf 15973376110) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114833147) (lf 120959567364166) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074183301) (lf 3260685) (lf 11074183301) (lf 11074183301)) (node (lf 6912548903) (lf 1035935128222482476) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 9150539916047970631720) (lf 1728707) (lf 1728707)) (node (lf 9003056068993060733092) (lf 6936669403027247153164) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9597722761) (lf 3293509) (lf 9597722761) (lf 9597722761)) (node (lf 130304812884109) (lf 963886881576763476) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 9298185957018279116896) (lf 1925315) (lf 1925315)) (node (lf 15906726115) (lf 107761669537806) (lf 15906726115) (lf 15906726115))) (node (node (lf 101715094446217) (lf 3375481) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023609) (lf 7822203197156533583896) (lf 2023609) (lf 2023609)) (node (lf 118211661586583) (lf 1112496871106445348) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 8707854079378573721626) (lf 1859795) (lf 1859795))) (node (node (lf 6375596047) (lf 1026906486276390940) (lf 6375596047) (lf 6375596047)) (node (lf 68723570810909) (lf 8412553052910864777244) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025195679) (lf 6936615357632695353352) (lf 123710025195679) (lf 123710025195679)) (node (lf 14020088513050138345532) (lf 130857453863016) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10134610055) (lf 3408153) (lf 10134610055) (lf 10134610055)) (node (lf 2751766537) (lf 1116988374428614702) (lf 2751766537) (lf 2751766537)) (node (lf 1026937276495052932) (lf 7084387488397454164012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266394278) (lf 8707709956493916209164) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 3391829) (lf 14161207443) (lf 14161207443)) (node (lf 104465350049934) (lf 1035951072684589152) (lf 104465350049934) (lf 104465350049934)) (node (lf 14966972615) (lf 1044933528968298504) (lf 14966972615) (lf 14966972615)) (node (lf 130307833233580) (lf 8781641049076476379150) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825541145) (lf 7895918118056491204636) (lf 3825541145) (lf 3825541145)) (node (lf 14967087323) (lf 999902477677985843) (lf 14967087323) (lf 14967087323)) (node (lf 16712114405) (lf 130852890460196) (lf 16712114405) (lf 16712114405))) (node (node (lf 4362330137) (lf 878307491057238046) (lf 4362330137) (lf 4362330137)) (node (lf 139100906021021) (lf 8412724189696705167388) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510338141) (lf 8191047997842755108872) (lf 6510338141) (lf 6510338141)) (lf 9335178535360133824700))))) (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 155653) (lf 155653)) (node (lf 6510092317) (lf 1008913529518686238) (lf 6510092317) (lf 6510092317)) (node (lf 139101174472877) (lf 9371972895929856196636) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843421) (lf 7231862342004387381256) (lf 1843421) (lf 1843421))) (node (node (lf 7305658333200028598407) (lf 3293467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347826474012186542088) (lf 878307492533633076) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 56629748359175) (lf 9150449846254446313516) (lf 56629748359175) (lf 56629748359175)) (node (lf 66527500755045) (lf 8707745985290935238668) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004497941) (lf 3424599) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154485289) (lf 1117018065000661092) (lf 3154485289) (lf 3154485289)) (node (lf 16040714383) (lf 1112492471449255948) (lf 16040714383) (lf 16040714383)) (node (lf 7449960551) (lf 8117261028144852451348) (lf 7449960551) (lf 7449960551))) (node (node (lf 8043618171440365453450) (lf 702645114081869848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 6346436651858344083484) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 1112497972765573188) (lf 16846151899) (lf 16846151899)) (node (lf 16980549813) (lf 8560172059089269456956) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1204359) (lf 16980582625) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 963877533915988008) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 8412499010814847860766) (lf 8523341883) (lf 8523341883)) (node (lf 64328477483077) (lf 8707754990291166740488) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 11342651529) (lf 3260715) (lf 11342651529) (lf 11342651529)) (node (lf 1342130966965370924) (lf 1026922978950807610) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 57729259986953) (lf 9298194936729743179822) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032745) (lf 7305577264003856629774) (lf 8121032745) (lf 8121032745))) (node (node (lf 117110136348821) (lf 3490145) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 6641530511643681980440) (lf 1482931) (lf 1482931)) (node (lf 64327672045637) (lf 16577052686) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144045712428351662) (lf 127553281785876) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 4093878285) (lf 1008913529116033048) (lf 4093878285) (lf 4093878285)) (node (lf 8254873627) (lf 7084324429206577840156) (lf 8254873627) (lf 8254873627)) (node (lf 123709890978005) (lf 14765416540) (lf 123709890978005) (lf 123709890978005)) (node (lf 13872496543863466164280) (lf 120959433146436) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 878307491996762156) (lf 99517413499013) (lf 99517413499013)) (node (lf 532541) (lf 7084387486198430908456) (lf 532541) (lf 532541)) (node (lf 130307766132901) (lf 78074720927756) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1171471) (lf 3178813) (lf 1171471) (lf 1171471)) (node (lf 7315234853) (lf 1135014321366990912) (lf 7315234853) (lf 7315234853)) (node (lf 745551) (lf 9371846814931498893376) (lf 745551) (lf 745551)) (node (lf 1117020816129196200) (lf 90169483231246) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14429642899) (lf 3408241) (lf 14429642899) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 8412471985918548705304) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 738675004706947098) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 8117450182627737239578) (lf 2023669) (lf 2023669))) (node (node (lf 121508719730829) (lf 837755301926486044) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 8412499009715336232988) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034719) (lf 1112516666074136668) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816731) (lf 8560289158177139441734) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 1144008872681259052) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910847266882) (lf 9150611973642008690728) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108203214782563847118798886) (lf 8707556834106585333772) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 1062952877763625100) (lf 1135023663659057236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 806222407751811080) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 8781532962685419290638) (lf 1941613) (lf 1941613))) (node (node (lf 101165338624136) (lf 3506553) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564823) (lf 9150593950447406153752) (lf 1564823) (lf 1564823)) (node (lf 1108007568553853078) (lf 999889283538378788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389599349) (lf 7305793448880598712356) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592731) (lf 1134992877333479452) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714816837451367415836) (lf 7822284264148849655836) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699612375) (lf 8559928836122088685576) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180253) (lf 8781713149551467921500) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 286727) (lf 17114718431) (lf 286727) (lf 286727)) (node (lf 1297089473536049180) (lf 1134993976845107230) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 139100905971869) (lf 9372062967922403770396) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 8191093033839028895752) (lf 15504023779) (lf 15504023779))) (node (node (lf 40133852209157) (lf 3277089) (lf 40133852209157) (lf 40133852209157)) (node (lf 101716168319113) (lf 963877534721294388) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768159698950) (lf 8265096202707324796972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274569) (lf 127552744914956) (lf 7047274569) (lf 7047274569))) (node (node (lf 83417800140907063963435012) (lf 3178845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 385065) (lf 1144039662764933220) (lf 385065) (lf 385065)) (node (lf 5839167571) (lf 16577036300) (lf 5839167571) (lf 5839167571)) (node (lf 8523735119) (lf 103364025614356) (lf 8523735119) (lf 8523735119))) (node (node (lf 1946378253) (lf 774702708119928856) (lf 1946378253) (lf 1946378253)) (node (lf 16711688377) (lf 7084306414808068325404) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 1112511166905303108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298276040562678857908) (lf 122058407919676) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1335435) (lf 139654890193120) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1035935127954047016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 9372080983420424912926) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 127552476479496) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7379454317793297612932) (lf 3244337) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 368677) (lf 1135009370007896122) (lf 368677) (lf 368677)) (node (lf 1477237857281671176) (lf 9297996781644673400884) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 128108608659657) (lf 6051225688587089690638) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 8264843990133075312664) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879316) (lf 738671706172063764) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 909417) (lf 8707854076080038838292) (lf 909417) (lf 909417))) (node (node (lf 51129237020685) (lf 1135014318682636312) (lf 51129237020685) (lf 51129237020685)) (node (lf 855787295844221082) (lf 8264916049926136627228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733455517) (lf 16577708126) (lf 121510733455517) (lf 121510733455517)) (node (lf 1121531563521933496) (lf 130855037943876) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 963864887586111532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624304824) (lf 8265006128515753967656) (lf 106115624304824) (lf 106115624304824)) (node (lf 134706081079493) (lf 6936642381429482881036) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1216014783430770703) (lf 3326269) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 33538124849165) (lf 1008916280780783688) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 8486529204579442917448) (lf 876635) (lf 876635)) (node (lf 8255283307) (lf 8781388847497343172622) (lf 8255283307) (lf 8255283307))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 6641602569237720039448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 10335739930) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 108861986488346) (lf 2007219) (lf 2007219))) (node (node (lf 990895282651873420) (lf 900805696709787676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977645) (lf 9371729701549977747484) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364451359) (lf 1071984262045827123) (lf 69825364451359) (lf 69825364451359)) (node (lf 9372081034554964132026) (lf 127558113624156) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1543626759) (lf 3391763) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 900815592314437678) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 6862972516317008347180) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608643271) (lf 90169349013516) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (node (lf 909359) (lf 1026938375871692886) (lf 909359) (lf 909359)) (node (lf 7449862223) (lf 806234502379896840) (lf 7449862223) (lf 7449862223)) (node (lf 8389501029) (lf 8781541969884674048014) (lf 8389501029) (lf 8389501029))) (node (node (lf 32437673615379) (lf 3391869) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023575) (lf 6198817663272125448220) (lf 2023575) (lf 2023575)) (node (lf 6241869907) (lf 1112497972228702268) (lf 6241869907) (lf 6241869907)) (node (lf 8389566565) (lf 8707745998485074772004) (lf 8389566565) (lf 8389566565))) (node (node (lf 999886538786652302) (lf 774706006654812190) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187741) (lf 9150485866255372320796) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194702) (lf 81372987424776) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 16980549821)))) (node (node (node (node (lf 548899) (lf 140203773386943) (lf 548899) (lf 548899)) (node (lf 319523) (lf 878296496611885096) (lf 319523) (lf 319523)) (node (lf 9298023808194401697948) (lf 6420241643651337650206) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 103363220307976) (lf 15504007331) (lf 15504007331))) (node (node (lf 9740205152082650513412) (lf 3227941) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 828755251310133384) (lf 1035935128759353396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466157489772093634) (lf 9371900847131911159852) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273269289) (lf 8707854071681992327180) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980840616371656237060) (lf 3293533) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 532525) (lf 1135043458626453624) (lf 532525) (lf 532525)) (node (lf 14295916691) (lf 1112518859728715788) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994799) (lf 107762072190996) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537051025429) (lf 837753102903230488) (lf 33537051025429) (lf 33537051025429)) (node (lf 9150449853405299277976) (lf 8412471988117571960860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555767837) (lf 1112518863486812228) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 8560280145480326545468) (lf 974935) (lf 974935)))) (node (node (node (lf 1597603) (lf 138555109933248) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 783720902490964012) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325087) (lf 7822194198753371848744) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 8707854069482969071624) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 4094009381) (lf 954870336271843392) (lf 4094009381) (lf 4094009381)) (node (lf 15638012103) (lf 8265006138411358617658) (lf 15638012103) (lf 15638012103)) (node (lf 128108608430249) (lf 84671925010446) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1677910023) (lf 3506535) (lf 1677910023) (lf 1677910023)) (node (lf 93091568007182266614972436) (lf 6346391613663047041048) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330785941) (lf 9932529684) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007733) (lf 8707601877799440515098) (lf 1007733) (lf 1007733))) (node (node (lf 103914386186389) (lf 878294296783290396) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004372998078618) (lf 9297933718055750565916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 15839158380) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 8707908145663846449220) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855876) (lf 1026915282369413164) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 680003) (lf 9150485872852442087464) (lf 680003) (lf 680003)) (node (lf 9003074085041039229124) (lf 8559955859918876213260) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11745353871) (lf 3195205) (lf 11745353871) (lf 11745353871)) (node (lf 103915460010125) (lf 1117002671837872200) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 8412724220483030745172) (lf 1925327) (lf 1925327)) (node (lf 876643) (lf 8117414147233648443406) (lf 876643) (lf 876643))) (node (node (lf 3825410057) (lf 3506547) (lf 3825410057) (lf 3825410057)) (node (lf 1564857) (lf 8412490000317058220056) (lf 1564857) (lf 1564857)) (node (lf 103367511432038389123694614) (lf 846766893926080548) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 129752707727386) (lf 2023603) (lf 2023603))) (node (node (lf 4228112411) (lf 963877533110681628) (lf 4228112411) (lf 4228112411)) (node (lf 68723839311901) (lf 7379535384781250838556) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664186910) (lf 8559919828922833928200) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 14020088513050675347548) (lf 129757271130206) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 10134560903) (lf 10134560903)) (node (lf 2751782949) (lf 1026916381881040942) (lf 2751782949) (lf 2751782949)) (node (lf 954873085387358340) (lf 6862999537914772619308) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143526599) (lf 103363488743436) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403094675) (lf 3293515) (lf 10403094675) (lf 10403094675)) (node (lf 7449468943) (lf 1144031966183538774) (lf 7449468943) (lf 7449468943)) (node (lf 1827023) (lf 16577003528) (lf 1827023) (lf 1827023)) (node (lf 139104127639781) (lf 129751902421006) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10404369013426366930962) (lf 3539325) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 6862900449926877265948) (lf 8120639541) (lf 8120639541)) (node (lf 8255168603) (lf 16577429564) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 122056797306916) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080612377) (lf 837756401438113822) (lf 2080612377) (lf 2080612377)) (node (lf 139100906021045) (lf 9298113862040845713436) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918370892693662) (lf 8707529810309797806088) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139104664527069)))) (node (node (node (node (lf 1204357) (lf 17114833089) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 878304193193394216) (lf 15235080355) (lf 15235080355)) (node (lf 4362592315) (lf 8412490003615593103390) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 8117450172732132589576) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 11342520455) (lf 3457321) (lf 11342520455) (lf 11342520455)) (node (lf 1044936279962452104) (lf 864793392365174842) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8486466157489704943750) (lf 9150611975841031946284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 8707908114877520871436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516339658901) (lf 3277151) (lf 99516339658901) (lf 99516339658901)) (node (lf 434227) (lf 5829873772398985314328) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 1112497969141694478) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144045712696983758) (lf 108861583835156) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 51131384569883) (lf 954846693215076376) (lf 51131384569883) (lf 51131384569883)) (node (lf 4094124059) (lf 9371702679952213475356) (lf 4094124059) (lf 4094124059)) (node (lf 12839366271999406669852) (lf 16577511494) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023639) (lf 8117459212916736180292) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 837764098019508268) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 9150359772062875484200) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 8707908112678497615880) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1206988891270258692) (lf 3522871) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7315365933) (lf 1026926277485690944) (lf 7315365933) (lf 7315365933)) (node (lf 13490495625) (lf 9298194943326812946490) (lf 13490495625) (lf 13490495625)) (node (lf 136904835670185) (lf 8781343811501069385742) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671562903) (lf 3342701) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 6346436649659320827928) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206549) (lf 990873288056397844) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007699) (lf 8560136011600552755226) (lf 1007699) (lf 1007699))) (node (node (lf 121508719730843) (lf 783712106397941788) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 7379481341585722294300) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 15972884590) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 122059079008326) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 13221666949) (lf 13221666949)) (node (lf 6912598055) (lf 1116987274916986924) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 9298113868637915480104) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 7231817308207136849932) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1171597) (lf 3342661) (lf 1171597) (lf 1171597)) (node (lf 103365704188044) (lf 1008922877850550356) (lf 103365704188044) (lf 103365704188044)) (node (lf 1925339) (lf 9150621013826612281444) (lf 1925339) (lf 1925339)) (node (lf 16846266603) (lf 8117450176030667472910) (lf 16846266603) (lf 16846266603))) (node (node (lf 828746454143238280) (lf 3408249) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 7822284261949826400280) (lf 1564851) (lf 1564851)) (node (lf 122609976533143) (lf 12013830180) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 8707908122574102265882) (lf 1859763) (lf 1859763))) (node (node (lf 52228882915343) (lf 1026927927893983260) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570745373) (lf 8486340029205837201436) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862871) (lf 7231763262812585050120) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088509751603462204) (lf 130857722298476) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11208351879) (lf 3162395) (lf 11208351879) (lf 11208351879)) (node (lf 7046766629) (lf 1116999921649516590) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 7822257251347178405932) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 8781496932788888633356) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3473749) (lf 14161240211) (lf 14161240211)) (node (lf 130854635823270) (lf 1117015865977405536) (lf 130854635823270) (lf 130854635823270)) (node (lf 16040714439) (lf 1112516660436992008) (lf 16040714439) (lf 16040714439)) (node (lf 138554371817644) (lf 8560289127390813863950) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 120409073885339) (lf 3441023) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639529) (lf 8264852999531353325596) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 1044938474622779443) (lf 14832853203) (lf 14832853203)) (node (lf 16712114389) (lf 8707854084876131860516) (lf 16712114389) (lf 16712114389))) (node (node (lf 6509813785) (lf 900827138461597726) (lf 6509813785) (lf 6509813785)) (node (lf 106115557138605) (lf 9150593952646429409308) (lf 106115557138605) (lf 106115557138605)) (node (lf 193520556818524) (lf 8559982879317617229832) (lf 193520556818524) (lf 193520556818524)) (lf 2089087))))) (node (node (node (node (node (lf 286725) (lf 17114816751) (lf 286725) (lf 286725)) (node (lf 6510092313) (lf 1026907585788018718) (lf 6510092313) (lf 6510092313)) (node (lf 139101174472861) (lf 9150620974244193681436) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 7305649318299359805448) (lf 6913040483) (lf 6913040483))) (node (node (lf 1122313) (lf 3326235) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 900827139937992756) (lf 92919941079177) (lf 92919941079177)) (node (lf 98530627489893313900199942) (lf 9298023798844391161900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 108861046964236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46731190542357) (lf 3473751) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362461229) (lf 1135032459752079460) (lf 4362461229) (lf 4362461229)) (node (lf 1843401) (lf 9395658764) (lf 1843401) (lf 1843401)) (node (lf 8523735147) (lf 7231862348601457147924) (lf 8523735147) (lf 8523735147))) (node (node (lf 8043618172539877081226) (lf 878287699444989976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 6420223628153316507676) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 13154803780) (lf 14967070875) (lf 14967070875)) (node (lf 16443547861) (lf 8781532987974186729532) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335431) (lf 16980582593) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 1008913530189774888) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 9297942726354516951070) (lf 8523341871) (lf 8523341871)) (node (lf 57731139018789) (lf 8781541966586139164680) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13490135177) (lf 3309867) (lf 13490135177) (lf 13490135177)) (node (lf 1342130966965354530) (lf 1026927929907249210) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 57729259970569) (lf 9298276001523035996206) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 81373390077966) (lf 7047028777) (lf 7047028777))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1532083) (lf 6862891440528599253016) (lf 1532083) (lf 1532083)) (node (lf 51132995510293) (lf 990890333842407438) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372022478413690945710) (lf 129752305074196) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6241361933) (lf 1026904287253135384) (lf 6241361933) (lf 6241361933)) (node (lf 94905178124558541550665754) (lf 7379472334386467536924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218715) (lf 14764925020) (lf 139103322218715) (lf 139103322218715)) (node (lf 1693419988264484920) (lf 122058944790596) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 900827139401121836) (lf 125906229502117) (lf 125906229502117)) (node (lf 532537) (lf 7822257249148155150376) (lf 532537) (lf 532537)) (node (lf 134705812644037) (lf 8117206980551277395980) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1215997190170861574) (lf 3195197) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4094009357) (lf 1144021520621748288) (lf 4094009357) (lf 4094009357)) (node (lf 876623) (lf 8412724209487914467392) (lf 876623) (lf 876623)) (node (lf 1117020815994978472) (lf 8117306060842591354894) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10671546503) (lf 3441009) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759972) (lf 8486258962213521129496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 846761396367941658) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056437) (lf 8560172040397571784730) (lf 2056437) (lf 2056437))) (node (node (lf 846763051944411276) (lf 878304192388087836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 33539064438813) (lf 8486285986010308657180) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701911) (lf 1071977664975962163) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 8781695123058330501190) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1543577607) (lf 3260687) (lf 1543577607) (lf 1543577607)) (node (lf 11745419427) (lf 1144021519279570988) (lf 11745419427) (lf 11745419427)) (node (lf 11953868501719538221060) (lf 9150620980841263448104) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214755541699262988326) (lf 8781343810401557757964) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1543675923) (lf 3375433) (lf 1543675923) (lf 1543675923)) (node (lf 1062952877763625100) (lf 1135023667417153620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 666607515064238088) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 108861181181966) (lf 7315742821) (lf 7315742821))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 8486529178191163850776) (lf 2023615) (lf 2023615)) (node (lf 9076798001593970114710) (lf 1071946878650048548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 107763145932836) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218043535) (lf 1135014318951071772) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899516968988) (lf 8265006121918684200988) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 122610245099679) (lf 8781289765007005958152) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 8707908159957497610334) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 548871) (lf 17114718399) (lf 548871) (lf 548871)) (node (lf 1297089473536032792) (lf 1135014319085289502) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 139100905906333) (lf 9372080982320913285148) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772459235) (lf 8707601867903835865096) (lf 15772459235) (lf 15772459235))) (node (node (lf 40134926082057) (lf 3326241) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 1008913530995081268) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 8412670155297269645356) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274537) (lf 129751768203276) (lf 7047274537) (lf 7047274537))) (node (node (lf 83418980732527781374738436) (lf 3195229) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532527) (lf 1117019164512288870) (lf 532527) (lf 532527)) (node (lf 102157552558725185994768402) (lf 1112510063635562508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8523735087) (lf 8117414150532183326740) (lf 8523735087) (lf 8523735087))) (node (node (lf 4093878299) (lf 878296495538143256) (lf 4093878299) (lf 4093878299)) (node (lf 12416524441) (lf 7379454319987958022172) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 1044942877702815812) (lf 1810525) (lf 1810525)) (node (lf 991351) (lf 127555966140476) (lf 991351) (lf 991351)))) (node (node (node (lf 1597579) (lf 139654890193088) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1116999921246863400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 6420241649148895789096) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304280644) (lf 129751499767816) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155211) (lf 3309873) (lf 1155211) (lf 1155211)) (node (lf 499757) (lf 1135014320964337722) (lf 499757) (lf 499757)) (node (lf 13490512069) (lf 9298023803242437673012) (lf 13490512069) (lf 13490512069)) (node (lf 128108608659625) (lf 6936669404126758780942) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538661720085) (lf 8412417942723020161048) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 882786895388893204) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 893033) (lf 8707908119275567382548) (lf 893033) (lf 893033))) (node (node (lf 51131384569877) (lf 711654512359882780) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004373065261234) (lf 8412490002516081475612) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103053766813) (lf 15570722920) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056315) (lf 8560280149878373056580) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 963877534184423468) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1597507) (lf 9371810772940340330536) (lf 1597507) (lf 1597507)) (node (lf 134706081079461) (lf 7231790286609372577804) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9961593105864873598982) (lf 3350935) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 59927477723173) (lf 1026930679290298440) (lf 59927477723173) (lf 59927477723173)) (node (lf 1486246157188972610) (lf 9150611991234194735176) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 893035) (lf 7231970431693979353102) (lf 893035) (lf 893035))) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 7084324427007554584600) (lf 516153) (lf 516153)) (node (lf 52232641470535) (lf 16577151002) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056439) (lf 120956614574106) (lf 2056439) (lf 2056439))) (node (node (lf 990895282651824268) (lf 900827138327379996) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35738221977629) (lf 6862999529118679597084) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 76974940848136) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 129757136912476) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3178773) (lf 2617368583) (lf 2617368583)) (node (lf 15503515783) (lf 900827139535339566) (lf 15503515783) (lf 15503515783)) (node (lf 117111478853765) (lf 7084333445201925619756) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777095) (lf 8117306059743079727116) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5570256915) (lf 3195211) (lf 5570256915) (lf 5570256915)) (node (lf 7449468943) (lf 1035945575126450262) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 846751500763291656) (lf 6375989263) (lf 6375989263)) (node (lf 7315693613) (lf 120955809267726) (lf 7315693613) (lf 7315693613))) (node (node (lf 10404224882845128286226) (lf 3416479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9076653869361316282518) (lf 6346391615862070296604) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255152219) (lf 12616958003) (lf 8255152219) (lf 8255152219)) (node (lf 8389566549) (lf 8781532974780047196196) (lf 8389566549) (lf 8389566549))) (node (node (lf 999903581552459926) (lf 878296495940796446) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472891) (lf 8265096193911231774748) (lf 139101174472891) (lf 139101174472891)) (node (lf 8265145767599913156766) (lf 8117233999950018412552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 16980484317)))) (node (node (node (node (lf 9518817198302440767492) (lf 9408965512754617893054) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 811043) (lf 783718703467708456) (lf 811043) (lf 811043)) (node (lf 9298010295745849426076) (lf 7084324430306089467934) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8634112179769926238370) (lf 8560136001704948105224) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9740205152083657170950) (lf 3260709) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1044936279962468516) (lf 1116999922052169780) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7896134315035445444742) (lf 8412679162496524402732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032805) (lf 8781641047976964751372) (lf 8121032805) (lf 8121032805))) (node (node (lf 99516071190675) (lf 3342685) (lf 99516071190675) (lf 99516071190675)) (node (lf 532521) (lf 1144050657881211000) (lf 532521) (lf 532521)) (node (lf 14698602707) (lf 1112519959240359948) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485231) (lf 8117450179329202356244) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129237069845) (lf 878304192119652376) (lf 51129237069845) (lf 51129237069845)) (node (lf 1531963) (lf 8486258964412544385052) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 1071964475467087940) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 8707854098070271393852) (lf 2040055) (lf 2040055)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 878297596391964716) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 7895981175048344272936) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425541) (lf 8560289124092278980616) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 147336437276676) (lf 3359031) (lf 147336437276676) (lf 147336437276676)) (node (lf 3020201997) (lf 963877535526600768) (lf 3020201997) (lf 3020201997)) (node (lf 13490512009) (lf 9298023806540972556346) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899593) (lf 8117261024846317568014) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838675991) (lf 3539303) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025196665124454420) (lf 7084261376612771282968) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 12013699092) (lf 117112149942421) (lf 117112149942421)) (node (lf 958515) (lf 7231970438291049119770) (lf 958515) (lf 958515))) (node (node (lf 121506572230805) (lf 774704907143184412) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 9371720694350722990108) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 15838666860) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833403) (lf 8781695121958818873412) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1026927928967725100) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 8265096200508301541416) (lf 1614019) (lf 1614019)) (node (lf 9003074085041039229092) (lf 8707529812508821061644) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13892837519) (lf 3227973) (lf 13892837519) (lf 13892837519)) (node (lf 130304812884133) (lf 1135017070347386952) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695883) (lf 9298185950421209350228) (lf 1695883) (lf 1695883)) (node (lf 1007723) (lf 8560136005003482988558) (lf 1007723) (lf 1007723))) (node (node (lf 10330428896601853558792) (lf 3539315) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515687) (lf 9150359763266782461976) (lf 1515687) (lf 1515687)) (node (lf 122609976631495) (lf 846775147242684452) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 130852219371546) (lf 2056419) (lf 2056419))) (node (node (lf 6375596059) (lf 1008892087766876188) (lf 6375596059) (lf 6375596059)) (node (lf 33538661785629) (lf 7822257242551085383708) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664121374) (lf 5682236760618164142088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14020088513050675347516) (lf 130856782774366) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208302727) (lf 3326229) (lf 11208302727) (lf 11208302727)) (node (lf 2751782921) (lf 1026927929101942830) (lf 2751782921) (lf 2751782921)) (node (lf 1026930679425286276) (lf 7084360466799689891884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 8117414146134136815628) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3342667) (lf 14161191059) (lf 14161191059)) (node (lf 131403384938639) (lf 1026943869671735392) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958095) (lf 990866690986631176) (lf 1958095) (lf 1958095)) (node (lf 139104127590573) (lf 130851414065166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10404369013426501148690) (lf 3359103) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543129) (lf 7084261378811794538524) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 990895278289027123) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 127554355527716) (lf 7852433461) (lf 7852433461))) (node (node (lf 4362330141) (lf 878304192522305566) (lf 4362330141) (lf 4362330141)) (node (lf 103916399599773) (lf 8265105201110486532124) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371950412022486253726) (lf 8781316786604770230280) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139104664395965)))) (node (node (node (node (lf 1335429) (lf 17114800353) (lf 1335429) (lf 1335429)) (node (lf 1017911383462019235) (lf 878307491728326696) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 8486276979910565527582) (lf 8523358271) (lf 8523358271)) (node (lf 55531981545509) (lf 8560172030501967134728) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 92919001325703) (lf 3162411) (lf 92919001325703) (lf 92919001325703)) (node (lf 3959808045) (lf 878307492936286266) (lf 3959808045) (lf 3959808045)) (node (lf 1646665) (lf 9298185928430976794668) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 5682263785514463297550) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 6198808653873847435288) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 9529876494) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 8117459186528457113620) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1946329101) (lf 954870333587488792) (lf 1946329101) (lf 1946329101)) (node (lf 8254890043) (lf 6420241642551826022428) (lf 8254890043) (lf 8254890043)) (node (lf 12839492374438441861148) (lf 1044943972181000243) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 8560181070686570725444) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 837764093187670060) (lf 125905692598437) (lf 125905692598437)) (node (lf 9371810785588751483038) (lf 7822203205952626606120) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 125909316706469) (lf 8781695088973470040072) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10537246853) (lf 3359035) (lf 10537246853) (lf 10537246853)) (node (lf 7315234829) (lf 1026927930309902400) (lf 7315234829) (lf 7315234829)) (node (lf 128106595131529) (lf 8412616123096857378880) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425608) (lf 6936714440123032567822) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10268893319) (lf 3285391) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 6420223625954293252120) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 1044916484390150164) (lf 134704470204565) (lf 134704470204565)) (node (lf 811091) (lf 8707709964190497603610) (lf 811091) (lf 811091))) (node (node (lf 103914386137229) (lf 878297595318222876) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311931) (lf 7822203199355556839452) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 16577839214) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599003) (lf 127556637229126) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 13221798021) (lf 13221798021)) (node (lf 11342766243) (lf 1116999921515298860) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 84671790792716) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171593) (lf 3162439) (lf 1171593) (lf 1171593)) (node (lf 129754989961380) (lf 1026937276360065108) (lf 129754989961380) (lf 129754989961380)) (node (lf 1794187) (lf 9298276032309361573990) (lf 1794187) (lf 1794187)) (node (lf 16040943843) (lf 8191237152325639897102) (lf 16040943843) (lf 16040943843))) (node (node (lf 84122707067016) (lf 3424633) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466535) (lf 8265006119719660945432) (lf 1466535) (lf 1466535)) (node (lf 1108007568553951430) (lf 11006828580) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1728691) (lf 7231970443788607258660) (lf 1728691) (lf 1728691))) (node (node (lf 87421577519247) (lf 1035935127148740636) (lf 87421577519247) (lf 87421577519247)) (node (lf 95507501207548606221221916) (lf 9150422815860589019164) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025162911) (lf 78074452492296) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599021) (lf 8707863122861712195676) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13355835527) (lf 3195163) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 1135014320159031342) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 8412553061706957799468) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 107761535320076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130853629116558) (lf 1135030264486920288) (lf 130853629116558) (lf 130853629116558)) (node (lf 13893165199) (lf 1062924286098300936) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930598572) (lf 8781695092272004923406) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6862900449933387776138) (lf 3473791) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639513) (lf 9150296715071022415900) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 1044938479656304700) (lf 16846135515) (lf 16846135515)) (node (lf 16712114357) (lf 8781650068370359042084) (lf 16712114357) (lf 16712114357))) (node (node (lf 6510092319) (lf 954870333990141982) (lf 6510092319) (lf 6510092319)) (node (lf 106115557138589) (lf 9371954881531346681884) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321437) (lf 8707556831907562078216) (lf 15101321437) (lf 15101321437)) (lf 14093884496544902529118))))) (node (node (node (node (node (lf 548869) (lf 17114816735) (lf 548869) (lf 548869)) (node (lf 1297071879068287000) (lf 1026927928028200990) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 103915996946589) (lf 9298194926834138529820) (lf 103915996946589) (lf 103915996946589)) (node (lf 7181475939) (lf 90169080578056) (lf 7181475939) (lf 7181475939))) (node (node (lf 22541666164743) (lf 3178785) (lf 22541666164743) (lf 22541666164743)) (node (lf 128104447402149) (lf 954862086377865268) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 8412616112101741101100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 120955675049996) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801155093) (lf 3490135) (lf 46732801155093) (lf 46732801155093)) (node (lf 385069) (lf 1135032463510175844) (lf 385069) (lf 385069)) (node (lf 15034073288) (lf 12013633548) (lf 15034073288) (lf 15034073288)) (node (lf 8523735143) (lf 90169885884436) (lf 8523735143) (lf 8523735143))) (node (node (lf 1286173) (lf 711652313336627224) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 6641584557038233780252) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 13154312260) (lf 14698569883) (lf 14698569883)) (node (lf 16443547829) (lf 108864268189756) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597575) (lf 16980385985) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1026913083346157608) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 8265006123018195828766) (lf 8523341855) (lf 8523341855)) (node (lf 64328745918533) (lf 120955406614536) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 13490266249) (lf 3326251) (lf 13490266249) (lf 13490266249)) (node (lf 1342130966965370914) (lf 1035935129162006586) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1477237857281687620) (lf 9372080992216517935150) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 66527500509225) (lf 8117234003248553295886) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466531) (lf 7084252369413516525592) (lf 1466531) (lf 1466531)) (node (lf 64327135043605) (lf 999897533097164814) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449976937) (lf 130851816718356) (lf 7449976937) (lf 7449976937))) (node (node (lf 6241624093) (lf 1026927927625547800) (lf 6241624093) (lf 6241624093)) (node (lf 105016045559963) (lf 7822194192156302082076) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890977949) (lf 16577691740) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712114409) (lf 127556503011396) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 954857688331354156) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575613) (lf 9297996775047603634216) (lf 12953575613) (lf 12953575613)) (node (lf 134705812644005) (lf 5682263784414951669772) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1216014782356905990) (lf 3277117) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7315365933) (lf 954873085252239432) (lf 7315365933) (lf 7315365933)) (node (lf 745539) (lf 9150593972437638709312) (lf 745539) (lf 745539)) (node (lf 1925227) (lf 8191093037137563779086) (lf 1925227) (lf 1925227))) (node (node (lf 14429708439) (lf 3457393) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 9150341748868272947224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 10335182874) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 8707745992987516633114) (lf 2007267) (lf 2007267))) (node (node (lf 990878240020267148) (lf 864776899690758172) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570860077) (lf 9150368772665060474908) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 1112516666208354398) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846250171) (lf 8781713137456840015942) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3293455) (lf 2617319431) (lf 2617319431)) (node (lf 15503515811) (lf 878300895061114926) (lf 15503515811) (lf 15503515811)) (node (lf 11953940559313576148996) (lf 9298194933431208296488) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118569510) (lf 6936714439023520940044) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1812111379) (lf 3408201) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 1144030866671910996) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 693629112828510216) (lf 7449731143) (lf 7449731143)) (node (lf 8389501035) (lf 8191246159524894654478) (lf 8389501035) (lf 8389501035))) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 9150611964845915668504) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 882808893070671932) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 8117450188125295378468) (lf 8121131093) (lf 8121131093))) (node (node (lf 122608365592719) (lf 1144021518205829148) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187765) (lf 8412616103305648078876) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612319) (lf 5682263782215928414216) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980549869) (lf 8781695136252470034526) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 286739) (lf 17114587327) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1144021518340046878) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 6346436652957855711262) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 8781388844198808289288) (lf 15369789603) (lf 15369789603))) (node (node (lf 9740061028098481635332) (lf 3178789) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 1026919680415924276) (lf 128104447385737) (lf 128104447385737)) (node (lf 127007083520135) (lf 9150539918246993887276) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500755017) (lf 130851279847436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840616371656237074) (lf 3244381) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362444841) (lf 1135033563021803622) (lf 4362444841) (lf 4362444841)) (node (lf 14430150867) (lf 1044933529236733964) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 8707709960891962720276) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6241361947) (lf 878297595049787416) (lf 6241361947) (lf 6241361947)) (node (lf 16711622825) (lf 7822176177757792567324) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 1112516664463523908) (lf 68725718605909) (lf 68725718605909)) (node (lf 1040503) (lf 129754989428796) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335443) (lf 139654889996480) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 1135014319756378152) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114341567) (lf 6641602578033813061672) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280612) (lf 130851011411976) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1171595) (lf 3375413) (lf 1171595) (lf 1171595)) (node (lf 368653) (lf 1144021520219095098) (lf 368653) (lf 368653)) (node (lf 128106595147973) (lf 9371981916323250487348) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 7231817309306648477710) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822230220957885309060) (lf 3424615) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 9150287705672744402968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509764628) (lf 882803943187972116) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 202317522370664) (lf 7231862351899992031258) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 51131384569869) (lf 878288799225069596) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 8486276978811053899804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218709) (lf 16577790056) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 8560289157077627813956) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 1008900883859898412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 8412616109902717845544) (lf 565315) (lf 565315)) (node (lf 130307497435301) (lf 81373255860236) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10671480967) (lf 3547567) (lf 10671480967) (lf 10671480967)) (node (lf 59926403915789) (lf 1035937878545055816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695939) (lf 9150620998433449492552) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 7305757407988951777294) (lf 8255299691) (lf 8255299691))) (node (node (lf 1677910025) (lf 3424627) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123072213014) (lf 7822194189957278826520) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248672278) (lf 990876586591281178) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023651) (lf 122056126218266) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 954848892238331932) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 9297969746852769595420) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664186958) (lf 8117197971152999383048) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68727732019293) (lf 130856648556636) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 954870335063883822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571875973) (lf 7379481350381815316524) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 8560027917512914272268) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 82814444134824463330082835) (lf 3244363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154436111) (lf 1117010368419266646) (lf 3154436111) (lf 3154436111)) (node (lf 7449731087) (lf 12013600776) (lf 7449731087) (lf 7449731087)) (node (lf 8389500973) (lf 122055320911886) (lf 8389500973) (lf 8389500973))) (node (node (lf 10404368998033204142098) (lf 3441021) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 6420178592157042720796) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 12617932860) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 108862657576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 999903581552459918) (lf 783713205909569566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399665325) (lf 8412670146501176623132) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194654) (lf 8191020976244990836744) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 16980484285)))) (node (node (node (node (lf 1106053) (lf 17114833145) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 878297596123529256) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 7822194193255813709854) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 8781496930589865377800) (lf 1876069) (lf 1876069))) (node (node (lf 9740205152083657170948) (lf 3309861) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1044928033423917192) (lf 1135014320561684532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 9298167914032467279916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258185) (lf 8560289126291302236172) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516339626131) (lf 3162463) (lf 99516339626131) (lf 99516339626131)) (node (lf 1369129474180087848) (lf 1144052853146370172) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14430134419) (lf 846775145766289422) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 8560172037099036901396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537051025421) (lf 864774700667502616) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228358203) (lf 9150341751067296202780) (lf 4228358203) (lf 4228358203)) (node (lf 68725718556701) (lf 1112519962998456388) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 8781641074365243818044) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 810742500255236140) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819226783) (lf 8264916056523206393896) (lf 12819226783) (lf 12819226783)) (node (lf 128108474425509) (lf 8707863076682223829000) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 147337511018500) (lf 3408183) (lf 147337511018500) (lf 147337511018500)) (node (lf 7315234853) (lf 1008911878976176192) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 9298059835337991585850) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 8191048001141289992206) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5838725143) (lf 3244397) (lf 5838725143) (lf 5838725143)) (node (lf 101716973625493) (lf 7822131139562495524888) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 9933086740) (lf 134705007206597) (lf 134705007206597)) (node (lf 974931) (lf 103364428267546) (lf 974931) (lf 974931))) (node (node (lf 103914386186381) (lf 774704902311346204) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 6862972507520915324956) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520916) (lf 16577822828) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8255266875) (lf 8781713136357328388164) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 13221601413) (lf 13221601413)) (node (lf 2751782919) (lf 1035922481624170540) (lf 2751782919) (lf 2751782919)) (node (lf 1630403) (lf 8486457129393218813992) (lf 1630403) (lf 1630403)) (node (lf 8707908163813707907236) (lf 6051225687487578062860) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600842271574514024582) (lf 3260741) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130303739076749) (lf 1144024269602144328) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794243) (lf 9372081014206750490710) (lf 1794243) (lf 1794243)) (node (lf 16040960235) (lf 8781496933888400261134) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122774184073) (lf 3252619) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515671) (lf 7084333434206809341976) (lf 1515671) (lf 1515671)) (node (lf 122609976631447) (lf 882803944261713956) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 8560280126788628873242) (lf 2056403) (lf 2056403))) (node (node (lf 2080563215) (lf 1008913529384468508) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810925) (lf 8264979100320919928860) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195735) (lf 6051171642093026263048) (lf 123710025195735) (lf 123710025195735)) (node (lf 14020088513050675216444) (lf 129757942218856) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355786375) (lf 3375385) (lf 13355786375) (lf 13355786375)) (node (lf 3825541157) (lf 1035935128356700206) (lf 3825541157) (lf 3825541157)) (node (lf 8412670170696942895236) (lf 9297969755648862617644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394310) (lf 8560136003903971360780) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3342675) (lf 10403111059) (lf 10403111059)) (node (lf 131404458745999) (lf 1026943873429831776) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695887) (lf 999873890375589896) (lf 1695887) (lf 1695887)) (node (lf 138554371817700) (lf 8560280120191559106574) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 7822131141761518780444) (lf 8120705081) (lf 8120705081)) (node (lf 6107586587) (lf 1112510066856788028) (lf 6107586587) (lf 6107586587)) (node (lf 16980582645) (lf 129753378816036) (lf 16980582645) (lf 16980582645))) (node (node (lf 6509813789) (lf 864777999202385950) (lf 6509813789) (lf 6509813789)) (node (lf 139100906021037) (lf 9371909845535072895004) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 84671522357256) (lf 1843297) (lf 1843297)) (lf 139104127525053)))) (node (node (node (node (lf 1597573) (lf 17114800321) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 900827139132686376) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 9297933719155262193694) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971973) (lf 8707745983091911983112) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 110511187370119) (lf 3195179) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342104577880981538) (lf 900827140340645946) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 57729259987013) (lf 9372080991117006307372) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 6051198666989325418510) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516071190661) (lf 3342687) (lf 99516071190661) (lf 99516071190661)) (node (lf 417827) (lf 6346382606463792283672) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 12013649934) (lf 51132995625029) (lf 51132995625029)) (node (lf 1076488969238724782) (lf 120956211920916) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 4093878293) (lf 963877532842246168) (lf 4093878293) (lf 4093878293)) (node (lf 4228341787) (lf 6641602571436743295004) (lf 4228341787) (lf 4228341787)) (node (lf 12839492372788973043740) (lf 1112518863621029958) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1693419988264583272) (lf 8707755023276515573828) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 878304193461829676) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 9297942731852075089960) (lf 1581121) (lf 1581121)) (node (lf 134706081112293) (lf 8781713103371979554824) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11611119757) (lf 3391803) (lf 11611119757) (lf 11611119757)) (node (lf 4094009381) (lf 1035935129564659776) (lf 4094009381) (lf 4094009381)) (node (lf 15638012041) (lf 9150485886046581620800) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425576) (lf 7231862345302922264590) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14429659287) (lf 3309935) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460757) (lf 7379454317788934766616) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364932) (lf 1044933529773604884) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 679987) (lf 8781496940485470027802) (lf 679987) (lf 679987))) (node (node (lf 121506572181645) (lf 810733704162213916) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504365) (lf 7895990175650529263644) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471708) (lf 1044956066809086003) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980598971) (lf 129755660517446) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745435815) (lf 1135001673426501676) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 9298167911833444024360) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 8117261023746805940236) (lf 1892455) (lf 1892455))) (node (node (lf 1155209) (lf 3211591) (lf 1155209) (lf 1155209)) (node (lf 129753983254668) (lf 1035944475614822484) (lf 129753983254668) (lf 129753983254668)) (node (lf 1925259) (lf 9372081023002843512934) (lf 1925259) (lf 1925259)) (node (lf 16846282987) (lf 8560172033800502018062) (lf 16846282987) (lf 16846282987))) (node (node (lf 101165338640532) (lf 3449251) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466519) (lf 8265096191712208519192) (lf 1466519) (lf 1466519)) (node (lf 1108007568553951382) (lf 16577232932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056518695862450) (lf 103365099356196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014032031887) (lf 1116978478823964700) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899919687724) (lf 9297996768450533867548) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123710025097375) (lf 8117206978352254140424) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980599005) (lf 8707908158857985982556) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13355901063) (lf 3244315) (lf 13355901063) (lf 13355901063)) (node (lf 3825541129) (lf 1144021519413788718) (lf 3825541129) (lf 3825541129)) (node (lf 56630687899719) (lf 9297996777246626889772) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 8117450174931155845132) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (node (lf 130854635823246) (lf 1144037463741677664) (lf 130854635823246) (lf 130854635823246)) (node (lf 16040845519) (lf 1062924286836965384) (lf 16040845519) (lf 16040845519)) (node (lf 138554371768492) (lf 7231817312605183361044) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 8043492070650799079562) (lf 3506559) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 9297870667660967264284) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 1071960072789655603) (lf 14832853147) (lf 14832853147)) (node (lf 16980549861) (lf 107764756545596) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362313753) (lf 963877533244899358) (lf 4362313753) (lf 4362313753)) (node (lf 139101174472885) (lf 9150611967044938924060) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 8781343808202534502408) (lf 15101321437) (lf 15101321437)) (lf 14093884496544902529086))))))
set_option maxRecDepth 524288 in
private def p40536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93c19b836ca28f0b845d15145806213828a1c14d024d450640985f0a27f202c390513d8eee1fe289dc7bf075944e622d875e918b259c46251378712112a89ac32b045d44962629124a1b3130c86c513388aa12ec87d513187360f82463c93d118d2176466885ca25f065c05c512d900a1c82895c93d111544a64b3890ca24f1e6c2b0512587360a8a891c5791016447a890c579223f17fc2f8511d816203cc83c511b81e616140bf5119807202da88bc79b0f2e17aa3adc35d0eb619e288ac28b0155444e05a885310aa25944b3887b109205bc0048092a22300e4049510f824e0ff4095510d831643e407390d4910324f4440510b8fc21fac3af472585f21c92884c6211ec9441e49c8912a20b0ca41938034a20709e4114510188920db287fc66d095e125a456c91d1159433602290cca1fb0a440ac80aaa1f7016c29c8472a1f301040ce80b4a1ef09647f44939923a24e22f9c38d02c117be2f984d10bdd0eae0a1855e868b0c941f78347068a0eac02c823501e600d287ac38f053143ce3d7878f0e1a1ffa878c32302360e0c1a350ed81620c9487650ef8422402a42fc85f12ca211a47ac8f5099943b621983aaa1d702bc85d50e990ae024c873c9571095439687289c3078e26d2872c3c907b628ea871c2f904d61c6a864c9ef13d60a744f950a789ba13542f88a010bd525d68538974a18702c405790c8956f135455b8506a13b071c4d64ab7815a02bc05280e0940302c4057842d1343051c0f44997932e2adc50089a0932f42748618996a13b081484e5061805a00ac00c802109aa04fc83050e1815a006401080af01c2141405543a5863a059c1d250df863a0e9286ec35706a607a24bbc97712e9436e2ba81db02dd4366073816ea1af2184469c96711a543560b790d3a022214a866d0cd016943460a390cf8a1e1582866c4652197217446688daa19310dc17c836703d1431e470895710c543160838330917b25dc45e50c383fa261a500c1f9040a2802860c43705f13bfe0cc8efea17f02c41f99076a17b098c33d50bb885642ca85cc6330ebd42de0f78330a16b19a43af50b384be0be2841c78d06e6420a858c4390e3d42b63c6876720121e8c47fd0a711fd42861a483fb0499391e8568e46916710d48504843908622ca198c31b066142be05780ad01c123e64b688f8a15b02c405690a8a15716c40e350a9833a42960c481a11cbd2a1e19183ff06fe1e0c1a349bf950e42944df50a792ee256244dc949113542960828e46a14702c405785e103d5428605883250f8a0eca84fc1090b26059c781495d92be257284ec1fb13ed0d2e191834aa13702c4846c32521194266191837f068d425e1bd878d06361da411090838f460cbc0f7c8b112b507ae0f5836303dd391e05880ad1c8e420a84ac20910aa424e4b38888a10702c405690929c8f420c7235093a1063c0a848cf5703163a42847c60b0ca5423621483aa92972414498c94912612116422894b0e81422e305867a916325b445848b5908a22d41a7492b92ee24aa810c34f204221da4a3c949128d42263dc875ea10f1e1c1a4508582960db2723c1a51c8d420e0c5818f1ca1199e3c9870908fe199a17fc32505fd420619287970f8a1d7a51bca37044608845474a3794a6089451b507f86460d121a4c323069141f6056802b0032093c126840905c1401619d824e85ff1f1480242fd85fa0d8417f426f842e09ba439c93d10e541ee2878544a0f315fc0bf434386460d0a83bc3250f7e0ec2620c37706e6310283ac79b027e143c2af50738f2a1de4831506f864a0eaa82ec79520dd31363c087f898931e5482e4c118f32099c30986788cbb312460885cd1899195e3a287570a85058e32b87470cb905760b1835702b941c63f688330b6e41be1c7877b0f5541b63c28652a0d70e3414c4937926e23564ab88d48aa31e4c2a8454980ae11d224bc457092d15062a087490a9141a63a287570a7d419e1c69065827e058214dc80b0c021c8426d85ea852f0a5c1aa829aa0c70e3c3d55061827604e42f684dd0069417e0908544a0bb0e443d5505b84d6182c33c502d894640b282cc9651139415e227861f007e119a82ac0b90b3a414e42c9051927a2442827c44f0c52119a826c44f0c52012c23348a5807a09f4049484190822292825c6d709c1412630b86f6a08f119c41ec83d11a94116025844f08ce08b4821c8d9112f247444b50418b021d7a81fc6d70df140f6064903ba01a0a8244fc967113d40e6037903785da032281ad013111d40ce064900da01a227a818c58509c1402e021900b016d40be0258279094240b60348092906f214c41b889d20571b4417582a0a053012c13d86250455409e1c78292a04b153c3a08901204725b44a6483d907a215c05b48dd92ca2372810c9771169407e0a88208a03b22744b28852a03701bc064501990c2032280bc0c9098a0a8280ac8532027259442f501192ca21ea807c87d201b259c430500b8456215c449c9571125248e4928922a013142c2a750078f32098c1b65005886a0eca801c4350f8a0eba800c50301ad0906119824100693ffe1c4815e9ffb0e240b04ffb8f2e1c5c7fcc26b0cf93fde340869918c93fd613186789fe71a04302862e9fe302fc0e64fef817e0b927f6c36f0636089c1e5832e9fd704fc2af4fe98c0a198a3cfc78d0f3d) (ReplayFast.packedGroup 6 0x33290ac2110541484e3ac865aa42319b4249503189fe40c2907c7850ca9483603b8034a417185c115501985d24064904c89f0d9a0ba445c80130541481e8ec8466a40b049c3c38245070641fa819c2e9206644b2901c4a108c947fe8ff82a0a403242c2cd51ff914e23d28fec063206d47ee26d871aa2b708648ad51f985e60a828fbc853017147d62b488f4a3e7085c01a51f18ade05c28f7c5350ebd47b60d58041017547ae02d8478a3d318f4328875ea3cf149423451e58ef21aa43058654a3c7197c35e51e18ade458a8efc661090d4776079817ea39b016c29c8478a34f15d44b651a580c6031a8bcc2c92231456e31b86690c29450603180c8a27f13f403e80d6a27703cc093512d8d9a0ba415151238be243fe3e28435075943f60ed90db21ef002406350d58cda125a492c07d1249420e00580cca0bf032400582a0a08f0c948d250098312456a7f4c045208d25b602090d492d7113c8bc49678ed2420a333c68b0ccd0a6e27f829a92cb113c8e6495f8a06469a4abc6df2259255602690fc92a713fc89f495189fe45024a7c79121ed25363c4905e92931e447f446658f221992331c7910cc51196227846488d3113c2344463889e118a233c44f08cd154e3c985528a9f1e4c2a747a18f2640223c6c78d0f411e963c687a48f471e343d148018f1e20023fec78f0ff9200e3c788028fff1e3c3ff448b88a2122a244c4510911121e2288486866b0c6c19a432f86360cba199c31b06651216228848492530c9489d492589f643fa477c4ff224523364af88ee869f257c1a748cb919a232a453c8cd114d22664668898910b23344424875919a21d2434c8cd10d122e64b388b8802b259c00a489192ce2242483c925120d23f649288fc924f252449448e9929223a248ec96d129903be4b680ee922f25b44b548f792da249a45fc96d117d232648e88c89077255c41d48e192ae2382435c96510d520d64b2883491e7259448b474192aa1d02478c9530e8123be4a7874091db25443a0450d91ee1432266c8f1099923ae47784cc917323b426648b791e61332435c8eb09990d3e45c834e907322dc1a740ef90d603ba00ac839002920fe41f8014907720ec00a4835906a00528edc0b1015e07aa80dc4e9203543ce0288474a17b1094879508b8f3242f21d5c517075541e63cc908aa0c702c483c4c4186f6310282dc79520c5415e3cc905a830302c40c0417d816205f20c1c0b1030506160588184a003129482b449b88ae126a249c45709253fe6057900081af02bc06b43b3864a0eca1d8c325076120563cb881482ff02c40bf451b88b2146a060c0ad01811eae3ca87aa81fb0ca407e434786460d1a33dc7990cf53fb63cc8ff88cfb1e6433e46778f3219da3b9c7731fd93fd63cc8ff48cf31e6433c449988ae126224ac4570929185622d861488e31154238447988aa11e223bc45508ed11d622a8474843b0c9c10e4feb8f363faa2aec79b0ab915963cd85648abf1e6c2af45638f36158a8ebc45523ad1d6e3a9875aa1f7115487d50738d6e41ca2a4c4550a9124f628e85b8923724f448d50d58322039c86a80baa3b3234c42451d780ba14dc3288478a3ab13ec27051bb8afa46ea8e9c4d10b7124fe48e893ea3a318d4322875ea39f016412651cd808a0b3c314904680eb01cc03a836ca397159c2db4851919a21428e4c7d10b39471e0349110a0470d3c3a09023116d228e26188a2a38b0a341b6425385c2092e129801d0495470e5d1830d173947063bf87f8a37f0dfc1c48124a37b14442c541dd83ba0db28ddc57b0ebd441e88386f0a2f70a441b648cf9082220a45dc34f119e22ea89ec82f227a20c243ec96710f9222e8bd888aa37300bc0955093870e112a486c20d212624328dbc6c50d86182c33e4f3985c2094a239c45508e5396679c8e59031e39d279cc18b034a3ce28dac281012946ce424885592ce21528d8c23d052d46be22c84e0a35b115402e8474a35700e48c4511b8162446a801c32520052446488893d11ad457e2bc85b8a22700e4889489da2be22728d4c35305f5469e40682f70e41469689d85baa32f10b48cb81f0a3470e24455815a875f0c9421983aea343112c1ab81eca33f068c0c681a71cbd46765098a43061228d28cdd1270bdd466619283aea32f0d5c22549a18bd610dc4d051958ebe454422d84e0a32744ac103487b90f604344b2886ca3230544793518f810a0382497c95f125d46360b9800f0549462e287875ea3130a04816518792da186c4a6c94d0e81461602981b101e604b28c1c13b086e07a28c0c5f7041545fe80888c2a2630634898517d88aa12f487d517b927a21328bcc0450c3e411a437c10d1092025e4b3886e812b025c0008094a2ef12e428351759ffa0e24455c3630895212e4258957115545ce24e8506a2d311548b485b6a2e314dc2989150a2df04ec7fe516d8f161d7a8b5c859225608328b4c5370a624552868c79b21a1459e415838b089515863cd81470ac14596088887192ae21c28b1c0e702e524864ae8920a2c321ec8afc96511a1240e4af8902a2bb097c17d43ad864a0eb28adc15121b24566103915790f62594443488d919a22328aad15109c1433e3cd90cea2a741bc3e551518dbe1b743af514f8886082a451d1250736228c4408170a29b005c01282e10499452e1bf844aa293)) (q (ReplayFast.packedGroup 6 0x4f4e4058830a7a315e49d353cf8afe16e29e6c7ed10654f2e26d85b8a79317fc90f53c780a606fc06052b780764ada9e2c53d23dd4f0e2c293c1836247729dfc039277b069405a53bb872a4ee62bf8182a43f13fc90f5219a432211a0b4c89f10aa1b3415e88b9017202dc0b480050549166626690510b314ede3ca86bea76b2a1c12553b39076215a9d8c4db0ded4ebe36d86d90a6e14c43af40158422005249dc1d1018d226644c893aa1df0ad487753ad80d2499601c9264a7571fb42db53a9842208aa9d3c5010bd94e962b788b8a747010405b53a1a02622a29cfc4570c1e182c01a8499092e13e41d5511582b244529cec5ff0b754e6e27681d901954e6627c9074a6bb115c9ae53978ce20db244ec04b113a413a9cac4f9092d4e4e1c1815ea723404c9b2538f8b0a07c29c6c84110ce0312819c2b109d240ca9c5c86911e9435e01f84e90942469486b8466a237078488d538989a203548ee520580ae4812951c78725454e1e078836ca70b119c46c88db112e21449c1c22b2703002c0495207894200fc90352ff85ce4bfa9bfc3ad0f8e13829bec7bf23314dee0a6812aa6f3185c2a45377a08608aa93ec4e724f94dd64288092a40f40bc3149206a6e700240475371a51e1be29b7c60b0ebd4db643e889f269e05ba9b5c5830b024cb29b4c04b0c5211a29b3c6cd10d54d9603784e9018d450e01f8465012214748a152fd88d2147497e53638bf2082a902c0f3230a481406052a3848a41fa25ec4bd25454d86405871aa6bf17442a58494a6bb13ec8aa535b85da032a9acc6cd05620a829abc2e926ab1b341505353872a0a929a8c183258a05fa9a5d34b08c94d3e00782a0a06f13bc81b534d8a4a492c9a5c91124554d261b987a2a68f0d9c17d534591ae236c439885126834d0408653438b7616e43c087bb0ebd4d060048090a67f1474232533d81ce4bca99dc06300924adc8ec924aa67307c499bc4330305492e024924aa66b245c3ea53338a1e150a445c88b04114cc60ec85f925bd4cbe2c48587265b18e4325875ea65701a401d84a311fa488c95b5329a4564b544348914a5b3018c96c53278076018c95b8849108e21f480992d8a64b07448d2503b88a201bc0e8801520754c8e1338613043945ee0a3856285130a248bd53218efe195298fc4eb10d54c761c18346a6374a5405d487590ea245298cc43107594c5e22f8abca62b0abc815531385ea0bdc1b653118a664a3a987c85311ba216c42088fd001640aa986c1e503ce0db2985c517224d48ae2fc922aa61300240865307836a4c160798182a60713840c187c707594c062bc85b68aaf155c28d52ff839e035a97ec0e3001e04b4195822ca5f708e401a52f983aa4bde2ba910ca5eb0d4c0f652f383aa15d40b75265833a499495b52f180f201ec1b651df80ba16242c391e908f123f627391de83bb077c0ee48f191fa23c2977d28f09c1153e285854f0a5623e448052eda1fe0612975c56f03a205bc8ab8208a5d315bc0e8921702dd4b9e012824ea5cb1b3415e82a5203a02e2971c8bb12114b8680680caa557115c95552dfa5aa082496ed12b10c944ee0da913aa5b7055c1b652d589da4b5296cc1d121b3436406352d781ce043296ac1d9018d4b4e21983aca35f116c8d752d180de13a40e8818b259f031c80a80b4a59b1fcc29d85bca5971b5c818c0b120614b260e880c4a58f16f40c192c5886624a2961c64f23994b0613e902ca57f0af44b552bd8706058295dc0450c3e4ae694a80b4a56f054404850d589f6435295ac2e90422405a41fc841107d4ace1cf83a32045040610882ab0452040441d52b18cda1b02957c2d7255b015406052ab8dae4752954d0cb23cd4a9e05a887310b14a9616080b6a547190487952a1a526406a94fc4ed03b6032a94ec23100694a6e0928789024d4a6602282c10c4a4a5e05b9295a196119a949c8612523215405b528f8db61b643af528d824a049c3c4907ea5171e1c1a55289890e0b9c32f871ea50f0ad48fcc6d1042247e289ac51d08be44d40945285855e1b4488c885d11e94a0e0978228a5030abc88c527fa3761d7c36d84e0a4fb1b4445c527b8d362e5a48cc8b9123149e622a84e0a4ef47f442f808ea4bb13b492e527581ea146a939c02f049949c632791aca4c349848e351cfa39e0d1a937c487218e406a097c32b025304bc00d8128a4db0b0413c911923664442935c6390c9611ac8dd85bd0de71bcc27052698b0e1d7a47bc92d11ee18ba8d7c6f70fc71fcc3f191bb235e1d7a933c431125149968d980b4a4c70b048179261a366446292fc1ab0a4a433292ec1db018d496e4299013246d4966292810ca4af215405d52558fce1d7a929c7ed0ded417e42d88531082404c82f525180160322927c043042220dc05d524d8c4a119a925c52508c9492691b886110aa02e2923c5150bc6157a922c815105d490e3e686f6a483214c05d523f80ba193c23c523d8f72205285cc63f217148ee3058678a47318bc49388eca46f0ba480d5235a03a0a82919c50f0abd47f627791fca4632204266522f8502129404991d908c948b62b78172a45715a42cd522991b6489e42e80b4a44b18942528466a4472374423522180a604b290fc80b0bd54876073819502dd486e0a081450069486680980c6a42f220443280c6a077218406340cda076) (q (ReplayFast.packedGroup 6 0x270aa91c7f70df5548626e87f10b75547e06480cb0016059c14f52a78082039c0c892a70215547615e80baaa370abc9245519aa32164c2ca8ae2aa33273c2c889e2aa2f115c22c9476aa2b238c4349236aa271dec62450c7a18e23f248fc91f0ba153962b7839b29ca233c9fa5511834a02e2a87c1c325b954360dc80c0aa170844815550980864a92a46c7f50ebd447e2bc84f3223d0e9e1d382fa81d703ac098816e80cb0194a46550780ca023aa82c07d006954062dd85b909c21fd43f28533227140260c981d108860544804546989da51a296ec0552a014026804820725ba4692a81c1df01e64c0aa80c2d3018153fe0a884430419407e0d0901ea7eb1b449fa54fd871a0a4aa7dc1a11116023aa7cc367052553de1c18342a22b013c88a54f5843a00d2a79c14d041953c626c8034a433486404854efa53614fc09354ed804a304424b52c1807a4b02a75c4e7298153a627884b500ee125a48fc91f10d2031a911c2b5250e40748f644c980d2128c816922311f9131e2638011099253941cd888329cf210415254e58736066c0b954e3834e453aa70c07d21a9537e0d9911aa9bb0a1410b8248a9b703c40ab812aa9b306640b754d7a0a602e2064c2e901915356326863b0ebd534e13886170495534627884c0a99f0c7421088ba8ccb0964302866498f3076463c5145816216241d49144a84313a4a1054cd8966141c2ed9210a5130abc05b504f80de404c46e928901912206126824b04320cf43af44cd8d9a0aec1cd84cd116e22044208173001e502249cc04b209e236442089390c52084415b86cd208a5024378832b072a1f3420a54cb8ade063c0b754c9834e17e42b491c8a98f068c05d54c5808a1192a61c4ad08e14d7e2b488f3202617e496a81d900c24d7aa10c8dd202601bca0980c70a965082109c213129153060348486a97f0b2405b493d830e24f2a5ec50f2977051c2af54b98c861bfaa5bc4ad08e552d60d292278b3a489c48a54b381f6146aa58c6010a0d52be3c08542a95b434c05a54ab8fde1bfaa54c5790bfe4eaaa53c1a5294b507405c54a3826e1e82297c5910eda14baa50c7af0ff9527e1b9878ca93b526c1b3906aa79f06e49e7549b81460e340ad5499855a3e3aa4bc1e1030952564a8867ca92702940ae549180ae11e2a47c06909420242a46c0671169522e1cd8f52a91300bc00e812aa37301648dc8250a90f127495c5485817e0b82a41c0a502c15206285852aa8ff0eb40c151d588ae4752a3ec151065a2c8aa3dc18b25b151e603e84fd0929484627d9210a7df0ccc458895b27dd51de09f9126a8eb0d8c1a98160a28b45140c152e7802e4b9aa39c1ef066551c602c812b28df00bc127546d80a211e2a35c4e9282551a60ed91a4a8cf0b2c05d54659f1e18a47bf5453838204a2a22c7670f194e560e180c09ec3449c9ca855e98e747a4629c05d08f10f0663983c1173e0edc5d143c198e60eec1e08c7498a35114629868918a131e60319219012531ce5d08c73079a31e273ccf611cf1321663b8c850572514a642c2bb18ef51946428c77076e31faa32d46518f20f0c63a5465877a0f3c63954639f523efc2508e2ca8ab0484a2a413d88fe3ef209cc13d027200d2a30c045016d488619183292441517e3f885be9ec30b247b0545d8c52188474050fda022404c27690fc845f09ec196822ea8b7029c14b542f8c6646ea92bd29f285e21840019256a573011495c5459828600d2a2bc673093551563c483489ec30b141608f609cf3399c73c9453857e39c2737ce6f0c523a6aa28c7e90f0a16faa27c063018951363d793e90fae245c4bc542986a21eaa627d429189d512e5d686eb1765399e16482c3058e399a9a4c769269151263d987d49097212c18b5447917a25a2a22c6a30d1a333aa21c68b0d421a946325441808a20f4232543f89b61344a1ec7990f2e1c6aa1dc063012550e603f8496a86f0164092522f807e48ba7f4c44f1fd150d626b84dd06be020c88254338d5e1eaaa18c0e7285f4a7ca16d00f21b550ae3559078a70f0164094812706464e1aa14c6a10d4a1a5c631542780ea02aa627cc4f0d321a8c6664c4f98a61a54627542590a602daa11c4f50a0d50860e785eca1ef43dc0b7541f8356501ca0ed0530b35506e2218316a83301bc243532783124c9aa0bc18b059202e2a0ac0452779504e0378484a43b15bc90e48cb9222167a372c8cb1229166637586e50b3150464428914a81f0e6c47a88a70545503623289110b35502e157829ea8131b341525407808206ac05a540580d21212a01c19925b3011405a486d82a20624073810d10da404c80892d8a8031b8c16f53ff8d76416a9fec7650f3d4fee2c281808f7b00d4882826506d91eee3dd87bd09c14fe61c88160884b10943ff53f7802e009412853f585d60a8a9f9c4b700ee43529f8c831105e1ddc82d53ef8ed21e8a9f6c7b521bd4fae3b685970fad4fa63d787fea18b1db41ba83cf21894f9e3a187510a894f9620590f0875f05dc1d746918d22314c6288683189d1a469f2869d0d22332a9f2cccf0d0e33329f1c6d70df54e2e0ed85752716031a9f0c57909fe13829efc04327bb0b3c05b53db800202d29ecc43b10294f5e36387cd0df5084e109825b05414f5636b86f6a35f1b5c8d784e0a287439c8a15337a66e4772963d2c702fd) (ReplayFast.packedGroup 6 0x2164895885b1192064419584dd07ca1f342db85f704160de60ec85fd1e9d055605d885301d60552178c0ad015e0de41be8a1114b61df482d8d21051e0382075d011202603aa0aac0bb10b6210417880b1136a02b40e5858d038a03fc4c088532022404c26f80af07c605540e8944f23fa46944f582e7098607ac0b8839b12a63e42178c2f1073e0a7a1f1c87911f221dc05d88532022404c42b83e30e621cd445a82ef00da4b221f1c52b0e7a1cdc39d873f01da0f8c036883a936326c452b80bb10a6404c42d8841032202c454d82d520463cc254dd53720c2064405d928710a6404c42d8841003200841749249053e0a841cd84c51f0e450454d8e12a50f214c809885b108202c400c802105d249241508f4b098a45046fb8a9b896a02aa4d8c0ad13620b824c9ca9b132607e44f9512f870a0d1a099c3850f5503ae09980eaa09f02c4a458f8e936302ec0c880ad07f6101c16f823b1362271c42d884110a6413c184885b10824d52827d01301623d4c811c2e9054213140e880ca94af02ec42d8897065602b410f822d0c2e295c8f0902305be137c37b5023865602ec42d88970452295c4da83fd062a2902810c1c70b1a1f5a52bc0bb10b6225c195822d0c2e08a410f819120c2137c05880192042262c4da83791a42295c811904f0e8a1e243c183b108f21bf451d839b28c9413e30b821f0162006483f834b06a6048c837847914760e6ca32903f1f21408e0c880bb10b621049434a5790b6210442991f914ad34861c2877d20fd295e0588f550c2e09c452d87650d3a1e8c7a889591256253c6908a56a043087c05682da9a43137c05884d50d8a19b424e8f4b0a4313a482743e387c6018c035902102a90f8e41d80eb01da408a12bc5af024d064619580b1015e3acc15783e31d86084402181911da2065c1cd80bb10b6225c42088c904520a7c18483dc832302bc1f18ec30086084415780b11d6641841958019004200a412b8187032206647528eed024e14e428e8ed9288202dc24e885b112e08a413880ab04f2377212bc0af07c63b0c0218211055e02c47599061065602ec8f0885b10a6215c42c889720224144114822d0c2e095c75285210a3a048c4c189b507f6271c69094411db24734776856f040a166a690c27100320084057849d011a02ac6ee45218c2e418426f8019005202bc0938479080e3b6437e86291de5095e30b8871015e084469080b11d663474195801901ce0444085851d0ee20de48978479073e0e8c76c844f0a42187441d891d0266095c41c43e3815e02c475983e31da20cec75281910656039ca9e82af0176215c43881110a3a214c80890af00324b9477685251db212ec23952e5a3c202bc0588eb309ba16dc99e85ff1ddd47862058409136944be05780b11d6613748f08eed132e26d420485bc932f101c1f88a3a87c70abc05780b11d66418419581970736521c779912f25ca216c4298005001e232480883e307ba05cc0b687d1087e15d40e78eed1dde17fc4cb5487815e02c4759839b032e0abc1958019290e54fc3e690bf07c6270c02280411db23a940918478aa7f02bc0588eb3032e521c26f953f0df9521e8579061003200840578617047e193c05594871db154fe26f82450ded0f8e0cb839b01760f8c463c8c710b154f602080431d4a0cec761553b842208a2075c13101d654e626180c6aa6f02b411d82daaa6b1e240919098aa63062c0d28f4caa5f068c0c58f36a1370f9c84d552d831606747805525856a0ae4798833b1e6d4186830811b024202c405680af2a4a04eca968eb31cba07ac0f4952f086e3d340d290c8aa5b549409d90610236048405880af03d607a421b952f2a62062c4dd82e91dda549405880af027607a4830811b086e04840f5952f2a62062c4dd82e92a5a5464a99c60113a954c605680af1c863a1c0c790c8aa5f1374a93c5fd0b715496830811b0242137405680af2a4a549c72181d1135a06340c78e731d0e0cec2de8e6b0fee102474682b713d5549ea92952720c2046c057818b135a1804a95552da0c2046c05790bf13860e6c768833b081254b47615527a0c2046c0909526aa5b0ad44da552789ba16e405680af2a4e390c74381d1031e26b2a93c4dd0b721354057818b2a5227544d68eed03fa5464a93952aaa4b418408d812109ba02c405684d51cba54942dc8f4d034a27544d685f903fa54647a79527938e206c2f85525815e02c475980ad1cba418408d95251e6e068c4d681d90c023d3aa92c0b1015a3974830811b02420cac00c833b1e62084402182b52a4a3d340d289cf016a141442d89cb08e6225c7a0845f0459549605880ad1cba418419d8f31056a02bc759811b024213742fe85bd1e9e10240ec89eaa54f439c0475061a0c254941c1814d0656057c1b183670276549c0579529254e3a92a94c18b03a226b2a93c0b1015e3acc780819d05f2432617489baa0c30e0c05880ad015e54a41f8840721923acc0af81c706c60d9c09d90611e9e0764a935529816202b40e250c9870602bca94840707e20e0c05880ad015e057c0e3813b219241862fe9060a1934324a95c1d103aa3bbaa94c15f06c60d9c17c5525870602c405680af1c9e390c72e952502be0d8c1b3813b031207444d683f1080e549e17c90c8aa4b02b40588e5d1c9e0e0c1a38e730e8a0e6c0c983b1038a)))) (q (q (ReplayFast.packedGroup 6 0xe541a780ad10f22bd45008b05077a0b8420389b5151e03fc1b78a0b8ede0cc2500c40d0b66280243cc43f069e02b42fb882f081a0b8c035887893171ed420d80af13161ffc539870105f90d3e05884df0dee1fbc83b8aa30fda0d3c55d8a01816202b40e589d9077639621a7c4df0dee209c57a834f140a2adc0fd89a493ef1da419749f386fe27ae3c1907e938f046c0af49c3823607124dacaa3076a2a3c05880ad160a104c3b787b3204126c672081d11cad265e05880af2305264e3b4949e93171c343da8424930f1ebc400498188620eca460c4310e4121e6056802b00320b841284731816202b47478f55031602bc77a87310bee2304717887900de3f0426a8903896a141a43cc879015a3a3c8fb901301623d540578ef505d24b22460c0af015a463a398c0af1dea02b474780b11eaa21e417e873105d23f3c53892570bfa3f52398c0ad1d1e02c47aa856f2a22529442c851d22561cc243cc0ad055e3a3a398c0b11eaa02bc77a80ad1d1e01ac00c802903a24434104937b1e4d0f8e05883f720ed0f7e15b8e6a84af1cb4746406b816202b4057832b00d6390c72e83e304ae061c1ef839b05d20a8c46183f188860f72151d05920220a8c14f84cb001e05ca1efd06107c6095c056806b1ce6101c4c583fd148202c472e80af1c86074410289eb07e2293a12bc3e3015a02c40358e5d015e390c8308257136a260c1ef8e7307f6271c0e88205135a27541f8c60103d50f7e05883b50736270c83784312191095e1f180ad016201ac72e80af1c860cac1f887cd04ae10fc1ff8e7307360f7c461901320b20ba4892951e84af095c1f880ad016201ac72e8731076a066c1cd8e87217e0f8c51d80ad0fda0b82398c3e3015a01ac7398409149e080c520425787e20f8c0359061015a1cc412b8e730812262c0ff8a4084af0fc405680b100d6397483080190052064c0cd8e4f04ae3a1a398c3f1015a02c40358e5d20c2006401483ff150e39cc093819b0b5e3a1a1f8c731015a02c40358e5d031a39cc43c80ad016201ac72e80af1c8641840c781d11d0e0fc48ed89f703fe261a43cc0ad00d602c472e818d1ce60f8c830909b10520fec52f898b14b628ec1be87630f66063c43bc78d0fae1cfe48b895a8e6302b4058806b1cba13742dd818f1d0d154627792e123f10f8e03580ad07c60ac474643e387c60aa426f87ef0df50f8e056806b06f30ab4739416b867639ca035c0b100d654b40b5818b2a4905ae014806b030e006483080b12a5a049ca97833b2a6214e4195816b0b5e0de40c584df01623d047988045042202dc42d8897209208b21bcc02900d6061c00c9061016254b4093851d2a5e0ceca98853903163d4c7a08f31032301149ee90cb26d105ae03580b12a5e54c40c3952082670cec036c2b5057a3dda035c19120c202c41bc8983026601ac0ec81fb2a663d3a035c2af032205ac03580b910a6404c808806c82670de41f18133055e15440e790ed138601ac398839b1f111cc62b794d921a602e2035c00f000601aa2a8c3792a5206421a7c0b1015e07ac26e84d51402209c40d85ea82670de40c8952906f2073c1a783e3055204cc00180410aa23c7c2bbd4cb21a654422a8c2a920c20de44c183fb138e04cc02183e3003200a419d81271ee21474102856f29490f8e1bc83e3069d0fc626e87f127390f8e1bc819109ba02c405783e3081216ec0e8873113590f8e1548379032254dc1f883e3008a04ca1f8c0190042418485784bb01550f8e7bf9529073643b44e1437986f241841f1406d89be02c406380c500da13b427782e71e9e254c7aa43e3816202b420381cb2a6e438417087ed07c50de683080b1015a02bc1bc85510816072c2bb898b149e0fc40fd881b13d6429c0f5457785721fb415e8f8e8aa30de41f183fd055e0fc6830898b149e081452043e389ba02c405681c50396048c2db43798322418426f80b107c61bec1bc83fd07e215442bb91db056a0af47bb8f531fa60cec4c98f25053a50c22bbc2bd016202b415a85ff1eee0cec0e345538f6a20022a8c19120c202c4057898b14be290451d841b0f66154c4f581eb0bba428c2e08a4b14c604d4400897b120649242a84553948241840fc898a86f3137c1f186fb032202c405681cb0aa6426c39f857713d607441bc473783b23d3a2bbc57703a21cda39fc0b1015e1cc239bca0b13e61bbc8274553816202b40e584df07c61bec83080af0bfe476c2a985772a5627dc505873587a21bbc7c7457781620ae479b4553931627ac0fc8a4087c702c4056840b0b66072a1bac3810f0e08fc1a4434f855e26d2178c3fb05c10bbe30b92b882d7002c000806a82ab12cc86a4133832201ac05d885301d7404c808800b001e074403640e58efa04ca036d53902dd01ae05d885710a64044809885b1082064483080b1015e295c4d8898b130226d40aa91e107fa265c52f8a41063a106c3d9837500d643f407580e5001201bc03681d113d607ac1ba81cf02de15dc0b58205149d05ae85185dd14c6292c3c792e30aa503964cb8981032220ec0b582e9018901ae18e83b5032202c46a590df1e62230419d8f0100d620ec072834f05de405a035c06b00da0d3a0aac9b1136a41844c580bb032202c405680af038a072c0918a4705e2055479b83e303f208144f58a4f0e6317fc0f543e38162) (q (ReplayFast.packedGroup 6 0x18ec1f8861723060c646708d7b293e46ec24f84e108ae35a269ec617230601140d18d3d298d34ee67294351a7534f66bd84a501ba33b269dc045016a216c46483f11ad934ae1f88d5299cb339480e86c72a453396a458617230633946a78d512572129467a90d301ba339a672d48b0c2e460c27b80af063a0114a58885710b22354828846708d2147469d8dbf22aa34ac3218ce503663504157901d02f205dc3638a3f09c13396a6d8d3d094a03746724d2ba2aa522c30b91831a5606cc88d8d630ad217e42ce87cd203a1b1c37d4dbf9ac2190c6df84a519e934eea458617008a460ca58885711aa34ec23454d981e606cca6c4d3b8a3a061c0d28d3b1ac2536e07994d980b20cec0964cf581ba33d2a18c58924d135466a890d3286135ee6a986431af5531ea6384669aa3350c3218d50a99b185c3fb804521c2147423494c791b621749444d4186420c7418f8045089e0abc944901d10b6214c3688841106a350414f806105ce3fe2a58c0452511527e363901d863a0c7c022901ca9170c7418f80450df21b1c80ec2af2039521e057911d036a540a6bac0451aea0b141f888c7016d519600f80330491515e0798184a8ab1e1c83f4dc58936130269dc1a5033a34ea6a0cdc522aa3502a22c79b028e0db2a21c41102ee105a9dbc799276d50d60d181a51ae9353e0d2818b1a9d50ce3bf8658a86335843218dbea83304ec0af54138c2e1f3437f540b8676092a2acc1430ab12a6e0258a9aa7f313c4a66422f808e08ba9cfc74f273d4e2e276938aa5d3063c97452eb831e4baa81dc4e920754826158920894c70aac531455185e615429f6c2ad29c931e62768c78a40b4814a48503380de40ca927c2af249d04460248110a27300ec89c50eb807a43aa539c4e914e5131e00984c6a4bf00e4a63486d807621b2628d44318a148961ae9434a3cf00f4912450d889e497a077c32101dd114e229850ca25b0ac489649678092479a18dc31b12cd199e12d8666934b1a044d253e5809a536a4fbc37313ed4f7602794dca76713a4a0c45538846154a332c6870cc94e7627994b0a6ef13eca2b53758ef650ca9a6c13f27f14cf621193ec929f1a1c4a7531d87fa54d24f9c3ff13e54b9602b8472a5c70e0ca2a52e18f064f9296fc13f219d456e36e915a87571e6c1d552d789a61bea964c31d063e4ad636882a4a30701148c151cfa39e092a954c45709c136766a88d9d016215fc8ea501d816e407415252a585e607642a85287827607c28b2c04522ca40749445267855e510292bc42b060149263fb90e0a3074a94160885b112e460a8fcc1cf0309156609f855929dd0fc616283f0a3ef1e1c32950d38332500c8698321063a48b28f9c321063e01149d992d8a16342c438d51e18c161ab47fa5155808a0c8418d94070a4a45528cfc0452552501a8c1c31f0636010c1165165863a0c7c174940aa2ab06ac8b28856927b531449e92d8a19b113c866411186420c6c2928110a283015c060513986420c6c892c151021544760da911ca1e712c48795103897643ca876c6030a0d43ae18f831b2205438e18f831b008608a21f8c31d0636068c1f850e18afe06ec2de50c983424d32863c5f90ad2507a823c5fd208d40e603784e9218e40e285fd0cb23d942ce2788494a15f13e427050ab9126228284dd1b3012941f608a80348b4b1694270506180c64b52827c5690b39408e22c9138a04312941408a5b2001405e0c4933c9d9305440c492d69cb314844234e57811e002c1154e4788aa14c42d191548c9312e432491ac9c8300e48d591b3297d352e228856909ca21aa584c61708e12c16091824a95eb12e43208474957713b49af4aa380a212c42394a9ba6ee119a547c2790556018c01e8a63012529ce2509412923f076427685f90ad2247a063c4ed018d29c602980c094c7211c8098849113e4ad252dd37511b5295e287855c94a715a498f48fd894623f2527c2c10175292e0ec92de8e470fdc933471d8e46134c38e4a4781e605f2520c457010247ca51dc13f02bd1c6638a871909c128de3d987d6944f1dac3d986eb0fa928168cf8e58940302c405690aa93b31e24090931c934b096c384894891670dec3d143e386fa51121a7c37b0d461e92182c4df09aa02bc87182fc80570d3c0158aa3060a22cc58483e3160a1ebc05682e105be0ed41f483ef043e2aec547841d06de1dbc19788af108625dc4b9898ba7d221e639487d4860b294c43c8a53015e0c4c55d90bb134900ae035830515760d3c26e80ad0056006401480af13160b8416f84030802093c07089d90146049472389b18c0616ea4c5c3051576294c4c589a5860e29ca4c5d0eb10f30c44513430593160c144d281f9140a18048ed43058056006443c806b04a2294c1a78305140a28044d88a37144e028c85749b1816202b405789b0940302c405782b5057a3ccc0e88ec89317262c57a49978ef64ffa4c5c87914a607f41028a05134a0c164cb830514e521e61a7898b10f126d63b186a30f45262e1ca80ad0056006405782e105be262c4da8407049e0c3453984392165262e056898b05bd26d621f8413062a08ec513498b815a02bc07084d520fa2064053850690f3106c21f834f015a13540578b09131625e445888bf122e21e44ec83bb27da059c07082df140a476c300882f0a0e029c83e4879887e) (ReplayFast.packedGroup 6 0x4862af0c7970e39577e314861f1ee90076017801d0259103e1918325081d4ac625992b0abbb19bc38e55db9bd6350c71355d98af25082463c8c707c14a5e30b9296abaf1e543cb8830abab0af4a3055d389de5746179905fa0be02daae7d4310309494605b885b10a62104809925126a9573649490ff105d572eae4877f0d89572636286c30c16196aae3c39b032e0a8c920493d90aa234c49e46378c8e18dc3af55c58c06508aae1c07d09294deeace81d526f5570602285b70b7614740c38d52ab7f15fc0dd85baa5930cec9645457836a515a980c5fd260156f631292b8ab2356442af55658c2e5592941c00b2505426e13c909b2a11174627585d0ab770694827c5f9209d56e622183e4ab6f52fc31495b5aa06216aad9c39b054556c612f90f49ad316146b455af838216fa88dc1b5223556b67eb86251eed517e0e0945eaad303c4ab455ab8942471aad4c1a5041533b62728cecab4f0a0426454ad831652b4ace55a588b6086401a55a3864604aaad0c7d3122e20e2acfc57f030956760c592f2ab371dfc32d559992ea1ffaacbc449106156561bf836ca49b2354926559389d633b2ac7c0f50a7d50461cd93f48e2f1c5c35f521dab1e504490e55918a1e049aac7c56f0a4a06542cd558d866e04a2ac5d1270be9562617586d1042247fa6a0c62505563502ac3c1350f4156164ec83470f0616faac1c25f052955f621582faa08b00fc0a8832d033e55f4822493788ce1bc649b86f0ab031b24529557f8a1e3fac092556b831a55ac8ab9540aafb003c085515983aa456480b557b8f0a14faabcc6c909ce21aa9c0c03f209a18a4161827911b62a6c4289380a04b148c28f9024a68b00fc0a8924b0a4a06849a255778122024cabac14d04e251c2372c6e507c955ce3e383b0aae307542ba85d4aadf19d424d556d831a55ae1cd8ce6aad303cc0f65065875604b4093838320c9559e10c8614aacb1474a384bd1873606345e850e38b7e438c2dc5563837a4b72a40c0d30e3923c628588f12901558640887caaabf04b40178250a60b06c498248f78c0a23dc331494f923a24b44a7555d867651c29bdc20901c64dea46cd50311b1227644e953caa8b18a4a81415982b2551248cc57512321742aadc407049d4d1e1b19346aab310b4200844aaaaf202c2ff8830aaab0f3c18d555383863d7aaa8c323064e093aaa7c35705294936025924caa9b01340ab80f1024d552e1b081ec850b0a2c142836caa930e5415355478366060aaa2c337286d550e0ab80f1029555060ea9520aa7f07042dc553d8d9a0adc90a553983de264aa9bc56f25f54e5e25b8955272e125aa9ac43105f554ce0178248aa4b0ceca295521831a453aa8fc2f7227d358e27e8d62aa070b0c36694dca4b3063c01f815101ce4962a77c03f056209e431493a8a9cb0eac01a54dd9082225c9d4830b2429226636693a911321bc2a6dc151202e220c43f8e57912e439c72b54cd85a60cec0de8414a98f0bdc0f38ff8a93f03cc0d98126a917352ca43c90b299148062b485f903421494900426f83ba034c13751c5850e4712a2bc57f0b7950d60cf820ca63f19bc137487b82a2405c0c480e710f54c1e156818d07364fd44678ce68ba307542ba85d0a5f70634266522b834248aa964c0f3036650da915c525245549ce0dc81818afe06028d7c58528ad460e19d815ea2cb4d0c27051618e523a3a8aac42d089543ae0d88a468feb1fd48dd50e38fd246ea869c1a3041542fe2bf9486a03b15fc983407180e201f42604f03833a062c0d28f029bf3091c97d4dcb803649ca6dfc323064e09426cec337049535fe0c2832901f64a3a6bdc1cd28ae072a6bcd053017535d62b781990b3935a60f08ff9004606126b2c4db0df5358e3cc879b00fa126a6b0c50f0a7d354e05d90cb08c935462b785691bf1353e9259161243935166d185251a69350e85f924a9a83084454d4d2b8f32126a68ec1a5245533de37b84db0b6d33d6273940499db15d44354ce98ad21b4498f468790ae439c42988dd09ca471c34394c099cf15d40ea817099cb0c8c192841499c30ca419281828633459418c8d1c87e31b1c921431989ee33a467282a906420c7418f8045089e02cc05b885b10a6215c42088c9202220d446a8061203a0a7c96484cb0d8e0b9c06e80d7039e05d467382db19da01a418c86170c86119c2528d9d1b950c6627b80af07e20c646708d451afe15fc8d74ce7863a40742658ce50552011405b885320220c84227831f106a018427b885b10820a7c17380d7039e05d406e889705aa33d467390eb1a8533d667487f7203a1b1ca6686f699d30114227831f0642339415480b710a620d403088f310b6232442084f7063a33a46ba90d3203a40ac14f84c509961b1c17380d7039e0fc46a281e11afe33dc6bc4ced87e233b2674c045089e0c7c1908ce5055202dc429883500c2216489588f310b6210444b84f7063a0b5467a90d3203a40ac14f84c509961b1c17380dd01ae073c67481e11a5643ac6734ce985ce33a48758d651ac633de2fc8d410e4133a60d28ce919ee438c2fc8309041533d667282a9008a02dc42d88971ac243ac67a4d418ff61752672d16519ca347269ec0bb118e0f7269dc7850a8934ae6b090d31a85339627b80af008a339469d948b0c2e460c69e80b52572216c4648d2b0c9a))) (q (ReplayFast.packedGroup 6 0x157ab23c0452c8d39beb828e6eac8f591c05d5229808a48a423457058c3e18947384c9b9932321c3478c9aa7430ba49d080c8ae07068499857018afe06d42dc56ff8e2609acb3d56fd9a3a069499489150002551e42e93bca1c31624aa343f387e64382b7dd49122821bd42de525185920ba492856d38db6134c03b8aa32da6143c24a53fb9af64fea857c49d273940362c280b108ae42ba153d00d054d5be69d79278ad9b0114227856f2d9954fe2fe953ead9b21ac42996ccadef005c040923b08e95bd622a9068ade71dec3d5536f83c217c28b8c5810b06136c27f880b27c61be438d87e726dd3a468b88e90ade30b64b77c7ef27c55bb63009422add743cc9078aa2add317f42bc87f72dcf07042dd52398c0e1ba43d89238adcb00e405d48c3836e4b72151c39b0546230c1ee56e384ce184c33d56e183a24d921f9c1c101e60fcc80e558985565622a3fc77b2665253e1b881070665085e3c88605129d05662a080f302b202c4b0b96df20d2013c03a947f0242055c1b68285042e093c01a8785204551fe2a080f320d24a6c964853f0a2251fab0bc7432c2d5b7e3ae874b0a7d5b763279102adb7065c0d48e9cadb3016419d8250adaf1b6430a56d590aa4a22b69d32d21e543462bc921f21a223ba748c45527c1394e7298e91033a3ca2729c1a1034a394ab68c05d04995b3e3f693e2ad9b066405a56cb8a2e050c07e40c780c6031a8c6c2af2a21221644288a7231905a643e889f2c4e22e2003c855297e001c0b456c980fa13f424b416f90fa05bab61c2792d8502f61ae83512d7e02f43218298ad8f001481540bd864e0c8c16b92af017a0942b62c5450b6d5b0e0318a6328755b06193832300b2093a6a0c27b1a815afe193832300aa0b5c1244b87820e2e1ab5ec2af2ba5541605783270652115ca8256bb8dae4f82b5cc35d06a20a6419383230c9e093ab5bc641095e11d2b5ac7ef05b55ace3ae835f1b32157ca3c56b180ba093ab57c81510555ab613c93a8ad57190437b53a1a7420c5ab54c0630191340615782ad1a015a9e0e087f70af216f2b52c6f50cb50f0615683c0ad4702fc5b756a1a01a54f29ebd3d70b392f9659d830b16912d765ae81fb03e62f925aecb5d03ee2c9a5dcc0bf17715a5e29c9696907f20fca04422d808e08b2b4fc05b0a72568a672c1c119c94e469c88852ad3b12bcad0569b82a234d2b4cc5391b4533963fb8ce4a41b0c9c194845724195a2e0dc968aad2f06fc910569583765a2ab49c35106be0582b48c16102495a3e16c80c0ad1b02640b0568b8afe3382b44c127070604b2ae1c40b049553d603e84fd08ae02bcae18497075619c4a7a56878c7e49faa72c07d09fa115c05795c329da5392b42c18b1bed5a0e0d1818b1e695a0642994149117222c04a554781e60ea4aa348d7834e235ab3fd10b101f20cc41787a9101e0db2b3ed2330b7959ee3088678acf31e1c3af5677834239fab3ac1cf076e081aa17c63f285d59ce07981caace313442de52318aea48c4673566f8a3a4b92ac2c3832b0959b60f080d6ac8f591c42b53a78b0a07849d3566b8f9a1682b34c7ed19ed599e3f686fe91fb01a447e563bac7616fab32c395030956863208470a34f07548d3439d872e0e74ad0566389424eb295ac2b3256959862a58cf4a08b00f4822565f81e6551a95ac39b2569411613e84c891af1f442d042cda09a235c4398629059a4112b2ecce91216413a1a5c7830695596e3a4855eacb34a3c37e54678086519ab2bc6970d4a4ea2b2aca39044a2952b29c047033e0cb40855651827e158a95ac2112569593e1f48182845b0cb4116564d856e4ea2afbc04b056e57dab25ce85093e3a2ab24c6d12b2550ce22d84d90df650cc37c564791aa11a2b22c18d1ced590e37d86ff0db21962b0ec1a52c39590609d928cac7f08947ba55bf8fee56fab1ec5dd0abd52363f895be8fcb1f94a464ba997562db42e38ba8ac7715fc0e24be997d21a245f5555f86760164aaf56398f0a14fc3ac8658ac6f05b40b8800f09960a9279ec18b03463cf2b1ac063256d4e3e9c78182ac67101c09556318a4a3f32787c19d03463c3a7cac1a3034a3e52aafc46708ca185c28e955ea16701dc25a90b2ac5f0d9c1aa815ea5a74b4c831562d81f61512b15c6d5247158a637f8d6505de16eaa68c56d0b394aa6a6892a90981576627985fd2bb1589e26184c52319346668c8d1b0ebd58962fb8506ac47136c2de55d38da2574ab10c67d0d7d587e276921885df061c177515f8bfa457ab0ec18b1eb1586e0e894ca87e70fcc09656198fba1d7a37ec7f70df9585e3a8853eac2b1fdc37f56138722057a8fcd1f9040d58462178720a5230114948560f886607c2ad1c3292b4547760d991dcac1b1e643ca86c2aba70114ae9560b86460c9c1245609839e4d92b03c1a5033a37b2b02c27d2751452602c9551004a01e48a456038966580627890eca58b447480e92c528ad55de1959576abff1f341f2559586465652a29c51d28a557f646e8852abf701ec98f55f99faa07847aa55f78c5254f4afad0ab275157ce2b38184abe338a42508fbaabdf389c2508fb8abdb0d8433e55eba3da432c4b355e99f96127c7dc55e7894a3f2aaf2d5e52bce127c71055e79c56579625284a11f79578e276886a893301dc24c4cfb99f633e41b6521980c6) (q (ReplayFast.packedGroup 6 0x5652630c383022a3182ab7c08109f655babd2cd772f2d371e9db8dc6af474edc6d74f3d89ae16e234ecf3d0d395e7e08a815e81ef13bc36480f6a9471734a51576b88be3ecab22cf451f063b7cbb5979e9823126424a84fb18213cee41288290b7d398679d96451cc13cee0c581a31e755e863ca879710553e4e32186c4826f0dec09b85cd21593d5e7ab8f3b031e3e4abcfc1d116e53d5e0d3818d1ead5e76bce838329055e7608f867f13b2313c628860b08e6194abcdd0e5148219e2872c6750dae13ecbcb872094bf297c35186891729297e5cb868d1809278e216938e878b439452f8aab078a278a5edc09f02c12f4e5e9868f17b55e6628d87cb0ebd5e5e3cb842f2b295d8608a95a520fa115c33d559f88561e641359594a71f4e3c0f4448f8c1635dc247867a9cc7314c2604ccf8d021a5c34a8cce99b702947fe4ccd8c2e1a54bb04c6582363ffa631c1cd2b3e071234ec18d1cc51a4e5c6869d17d51a46349869098c30d1c3a480fc8d271a4c342869f0d363192349cc610d1e1a4c6314c6198c21a9c66d4ccb99961a2c3508cda999733343448ccaa71f4e3c0be576398022f641e38bac9aef099c6bb5761945a1a645814ff7aec23fdcbb18cda95b7165c2ca8ada9aef09b483e4d0d8706340e214844a97ef2fdc68681a71a052fde0d281a31aed2fd621483ac96f32de45fb8bf50b9a2ff25fbc5c90b8e2fda5bccb7b16f217145c05795891a449abc9c2c5058e3a62bc8cbab176616445d357799bf2515283ec11f20f909861309778a66b1ecc21193e912f20ac499a54f9871a526c05194f8af1f1ed44bb842585d61092b37c49d2cdd5086a108846af1b1b7c2705547aa8e2452bc5c1a126515e263009176af0f124c24a860b04da1d7c91d85890dbe475254dc62504fa2a6aa93c579037e14e4a93578580c6247abc1c86920c1587e0ec961ea02b405496a5293808a4a4c96a46878d0e4ae2bc0c4e928d65c9c2a584db243d40b6346902ca52b00fc94a9118ae4b01bc2749724a2d74efc0d2916aaeff07648da577d847648f2bbdc3b50fa95de612e80348ecb1d9434a87a2a2f745ec1d5855d0a2a0612a73c6cd29cd5dde2bc87ed295216ec28e81872199591e314964699d3113c6745775a3d231cc3af878904a154ae2568e20a09702bc281904a8e6f54ac39b8eb2aee71da49a49771a66a256ab0cd619251e1f9c31f86feac331be437d863f0c665862bb7c03d011d5db631486211f593d1e1cd8f46aed70e6c7a25109a2123e9abb4c53d29215d9e307821cac0b1d643aa858a985700f4b024c25984a1c3461557658eb21d1c29f57638d1a318abaec4572eb95d8635186890d2a3182bafc7b50ffd5d7627884e0aeb71ac48455759abca3e9a248c3ab006a12440a48562aeaf02140b057558d3e58fa538c1bd14e14f061b083530525408601f9020a06b00f481a52ef88aa4dac977537f8b0a4f0498281e311864dfa9b8c2d70c9e48fc29a853d26e1448e2c291af23ba448aba9c6d709fe49e2ba8c05b08aa13cc25d910308e61e149b5853525dd5d3e390871b04d619ea8a1c8d322855d362a5935f89da06949af574b80b64cb423a56b780b65adaba4c18b21fa214ca3d574783aa062c84a947aa90f15a4abc9486a4d7134493557458bfa5d0e2798506ae831e0483d5647859e591ab9fc525218d5cf617b8ff8ae77144c288818294e30b645385739a8765cde42488d323cd511e3d987d5288e437a91ec38113d51f663ec87330fb532ae34a93fc979f0c8c1c0836c979b10b40f84439887248f21eacbcd077e0f5c1ea8bde979b2f3c5e683db19552f3e1e383c5179d32a61eb83c7195142de27b850694670c2c5e54a158ed242dc9a44a1194220c441838a14942328441858a32ae6b0ee41e883cb19555cce1aa836702c1399e7338f8eadaf115431c927ead73014425880770155380670095fb84f20a047ba4e019c2a09ec7004f0d834a0674786554380ba5ae2a19c45528650a1e14395fa99db1144676531f850e4c7a43dc03b10f548160d89204a4fb114493e550b8556542a99bc63b2dad4c2e0799336929f1dd44a7407380e6550a4dac37b1369050e0a1930aaa030704a8056c3897e43b2823c579208d4c0e0589302a26b012c89a52b3863a4aca935c45524d541c6aeb9070a68300ec9a04881aaa222029a1c4db26854066158901891ef148c47b5035a46e40d4b6157318bae4842b97c27900725426a84900b10ae002c953415981e64cdc0ac53db8a6a47429afd35f123e214c9ed572d8a3a5bf2b95c8050e35537615594dcae53404cb70572780de202c27f97258e421c6c173865f24dd5c8e405921f09fe47eab90c6011f154e5e03b9396aaf31144abc571f807a09e404956878c665a1ab8ec46712221672b6bc2190ce65b5ab61d6c304f20aac24e937927515c6e3ac8654ae330b5c37c5717a1620be2b8ad02f09423962b89c05715e95c462508520ae1f1d643a38542ae1b12e4a11570b8a725c2602d94b6aba312cca11535b897243ea8dac4ef26b5464e8c98864a0c712948da40f7857a574203fc07f01ee12540a39062ae0f124caf5d4392465556e1a982f89ef73b9424f8ef09937556c1264c9985820b247bd4c958c5257aa142d6172dbe0a12643c75d224d04f664a8c9b193204f464355adabbe56b2b82c35f0eba) (ReplayFast.packedGroup 6 0x4f67d38f75027a2ade7ad97471fc904f615e8629027924e674d8e812c9624e210dc45b0646565403a821b00692756130829491031d5422d8759009e22044ea8a3389ba16f24efd1bb2f31276604f83fd07fe271c2df49d5809e027494e49cb8676087483e49c7870604840af49c3a122063c7a849758a4a3c0234ec2ab1cd9123e8528e4e8843027c1ff83fb0dfd0e966008bef0b222fe204fc383013e08c61b0844a823710841d240d9879228da050c9c513a2279c4f0876717cd027e04f867f01ca027c4e380d91386318434e811b0cfe0e0c14a906b01420274054823f04620d1c1e2869b13c2277c01a43c593b600ac01a43479396273401a411b813e271c06c89c30d3a5ec44ec8383078a1e1ca2a811b068d0f1604f8cdb189d046e08f867f047208fc52f90790c1619e4872908f08ae01acbb0848f08e5027e04f8825013e209c543811f070627ac3c189c701b2270c630869d2f6610b4bd89797023617045bc8161014a0264051806b078a3faca8b95a50eae5eacbbc86c509e253a4bcd94ed2b8a1fe208dc38313d605841c180a50132028c03597431f163f443628f93254637e4bc989b8813f027cbcb811b10550f162e0965116f1027e08d8383078a4a8c4e380d91386318434e97b3085a0d94bcb8d0d13b21df46908347046a08ec072816112ea027cb288b7913a9027e2168365214e17bcbde9477013e1d6428a94950d8127562df8fc92f7e54644ea497588ae01dc55b97aa82370e0c1e292a3138e03644e1869d2f6610b420c97b12f2e34344ec882912ea046c5de8b6f17962f1c5e1877116fe2e14459895912ee261c9f485c10b9a1c043838bbf178a3facb288759091a1b1433c411b8706276420c92a312ea28cc6018bef17fe42f409b811a94670e0c20c92a312ea28cc5bf830b17352dfe11d80a3278128ce375870d217a25f44bdc9470e5d25d65ef8c0d1792300460487b50e1a1ffc4bd895d27f90f1668697b10d3a271c06c89c32f2e0f1451982ad078a343434e89c701b2270cbcb97b1146625d41c1830b17062dde05181609467185c5198bb3176a2e845ce978f12d2289a519c2b10dfe3e3a1e2c9c701b2270c34e97b12f2e34341e28a331a422dfc11f8b77173a0c2c5c14a3393b20e0c5198b7f97b22f0c14e8bac9467515411f8a3316ef0ac47c78643055e39da519cbb3174e2ed45d08b9d17622e0c3b6978f12b222ca1e2c9c701b2270c34e8d0d2ec634344e380d913860f14bd983652f2e27641c18787068e515411c97bf02c125d65db8bc9078e2e7209bc7670eda302208dc9750f3d036663280d913b23cec06c97b10d3a4e4c9e3811b13b25ecc20c97971a1a180c2df8bd717fa5df43da8a328237036405689d9070617dcac285bf1e7a4f1c4f582352d1a41f206cc69d2f661064bd8979713b20e0c06c878325c227ac95787f9104e20943d681371466046c5de830b171d28ce5fe8bc117da2fec5c887670e1a56641a7c6a31165046e06c878325c20e0c4f592af0ff21eb43ab8825104e5ecc543869d085a1064bd897971a1a046c09b979d14662ddc3b3834e96ef2f1c1858b96946717047f58b78869f1e7c4ac89770aa628cc5cd4137a5c20e0c4f580552efa030208dcb7317c22f742e4880112f62574655834f17b208fc5c440d9938e1a74bd9842d2f625e5c4ec811b199e4af406c8b7716de2dfc3b681370f3e2df469080e5051e0c2c5b54137970225644bb90bc81b3271c08d92bd2f62333c1c189d92f8a02b4630869d2f2e04dc06c8bbd137a2f24052809917765de45e1845f1f463ea43e88f7e81b35e5c34e89c72f660d9408d9393199e4af409b8d0d2f6210b46308f4701b20e0c4ec97c5015a028c052809919aa5de4bd597ad046a0a745d68ba5174e117cb228f3f2f223e0641486c499ab047c05689d900665ef416e80c0826f27649578d210146026466a951713a227844f389b3026e274a7a3c9c5176e3d1c04c8cd49e8f3d1c5d080a306062e227a3c9d9015a5f0416e4f439e8e3e3a79fcf4307363e02667c383199e0582349cf3f0d25333e33f8383138e046c34e80e5199e515414a8f3f014a1a4a79fcf3f0d3e49ea79fcbff0d4e2e4a667d3932f660d944ec80ad2f2e3434be089c72f86046e08d81c8938f0e0c4e38cce9ccb15fc2db4be78f3e25d42a946938d262f9a667cd0d2f6610b41c18cce8d3b5ecc2168d0d0706061c34e8ccf948e057a665cccf19951a761c189d92f2e5ec473288270d3a3cfc0c392ad2f8653da79fce6510523cfcbd951d38dc60b7279fc383254651d405280a30d8a313c7a8818d1f191a760c38a052c4659c4390869d24a639ee95186fa9ccb061cbd9842d2f625e5c68689d92726291cbdc8a050b7e4f2c8e987ed0e421a7634e8e7b031a1ca40d18e649cf71ca479f818b1cf51a7634e8f8e99b35f1c0d38f8e99ab02b495797ac99a7334c2c9859519a9334e669859719b15f1e7c7818d1eb15f16a4892a322815f0e08f80c0af8308d4bdfc0992f7b0d0408a811f064641f4ad284d709b2545cbcc57bbaf76069c0c68f42af773e040c78f34af730e0c06f8160af6f002c8ff4c5598aa165c62f57b582ce3d32bd9c38308955ec61c197af8856112abd6c38329ee41fc83e874704395eae1c1907d006a53dc027815aab8f0ae4ae357a9885a07b2bd3c42b04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x316c11f8375023e0454130959505261d3c04e89ca8437027c1ff89c701520fec1888c908153027c1fd83e707fe086c63f80a90622311a054c09f07fe0f9c10d8aad1556111c09983830646401c11f8375015232ec08f8115196e0984aca82930f3612644408cb88437208404f844707f60ffc1c1821b193e11dcaca879b0f32335c66f87bd06761a74054829319a21264440c47f1b351ef604f83ff07f6327c09983750d3b0c4463444778706057c1b4809f07fe2c5c58c83fb193e0e0c08f811508ee0a74653421b869e01d4410809f088e0ed421187b50d3a256410d87ff12f222fc0c7933c84370c1404f83ff0e1a1c1c3de821b194a567c66e47bd8266027c1ff83830f7a328c633823f04be028c14947bd8646567c8038c3e8d3b22f44bb869c869f0c8c1c1809f076a0ffc1f383fd07f60c144e38447104222043de8bb117662ed43b187b308460d3c4ac89770ffe42f43838b9d2b3e2eba1a7cbb1069e27645c147bd8f7a0c8c1c1809f076a0ffc1f383fd07f60c144e38447104222045088c0917e6303409b8b6f12b228cc5cc89d9a00e02a44ec4b6f8f6a108c4bb829d0ffe2f24383959f180d28463d986ef0faa04dc3b18bf08f7b027c1ff83fd07f60c144b7895d0f7a0c445084a33813e271c18283fd07fe302410d8bf294232ec44da8bb28f7b25a44bb83230706027c1da83ff07ce0ff41fd8305138e111c410888114221ef45da8b8308464fa48038707175d28465cc8c0d200e108c3da87ff0e0e301a3dec96912ee0c8c1c1809f076a0ffc1f383fd07f60c144e38447104222045088b9b0f7a108c9f4959f0e0e2e52508c96912ee0c8c1c1809f076a0ffc1f383fd07f60c144e384471042220480380a91422301460584230e0e4fa2508c96f12ba1d8c4ecc79f0d422fa2440cba117be2f845ea8bdd0dde1ebc09b87d512de25744da8b89200e02a45e9879e8f7b0a745c2469d813e0ffc1da84230f6a046c99e85530ffe05942e097a9184a567c3838c2884371d9c1a740a98152058203ac38302be01d404f833b1042111c4e381330f0e0fec1fe83ff0706588c2ff81612a46086c3a7865522fa196a10dc09f07fe0ff451996712c460cec08a811f02661e1c1c18323043646ec44086548b2b11cc32c40758706520c03a848f87062dda03ac09f1042111c1828383064605846d3807513b21b0c6288fca860b20a404f939306760454090811f02661e1c3ca83fb07fa0f9c1ff83b507060c8c2df8ffd20e6111c40f830504362dbc24785950d223a1c7b89531174e2ecc5d08bb5249e1db4211944c8d230abc34e45958b2a0c44508448f94e2450432d447788565e9c3de4421818203821efc6912cee39321d2cf03091d04f672d8e7f032a3932099c9c7013e0fec1fe9393023e030409e8cdb2726047c23b809f067604cc21083fb07fa0ffc1c1832316ee0f7c1d284471052313c55b8e9b1eea3a041618b81191a165c5d643df87064e4c08f809f06762ddc09e8cdb08ee04cc21083fb07fa0ffc1ef8e691d062de4a2e43df884204cc04f93930676336c1c18b77027a39bc5bf8f8107f60ff41ff83df0b292dfe210809f27260cec0998e6f19b60e0c5bb813d07f60ff41ff8e7116f33e042ca8223142104f609e84211f9a027c1f383fd07f604f45dd939316f2045406e89e3148e0ac463e8bad2f6a306a5bccbbb013e4e4c19d8133027a10841fd838316fe036c5bb8e6d1b9e2de413c8c3896ff2eec04f939306760454099813d08420fec1fe83e713c6291c5df8e6d1c8a397c0e88b7f18352efe04f9393023e0fec1fe80c09777336c9c9811f08ee027c19d813d08423e8c7e686291ee12e066448c9108be3272349c73f146d04ce1c1813302bd1a460d2819d1e2904ce0998b8119b604f4210809f07f60ff41f38383023e045419d8b7717761b1423b86932c3a291cb2f89e3019e184c9918691034a3f7a349cba5175a2e9c349976a9777336c08f8477013e04cc5c0813d07f60ff41ff944b034a2eec362809f067e0cec08a811f01660ff41f38383029a0c8c6e18f7513865db4b9780b1148e2dbc718842d04352eee66d8b81189d04ce210809f02664e4a5dbc2cf19292e067fe8cdb013e0e0c072815f088e207c051809913b21b025bfc2b71d25277e1588f6a874b334c1d24595af2216544ef8c968b2b165c2ca8c8a94232dfc50885950b222e3a5bfcc5b18be164c5cc4b7999323a4c1618e6c96df597c8709268942331545c849df8b263242182c3051421276604f833f022a047c1fd83e707fe0c8c3cc959f2b2a099c30989d50f96408c5088d7693ab137ca78461389ba135c01a413d813e0ff41f383ff07060c8c4ec89c72c464af4519813d13aa135c2bd85791fd620849c9811f022a0cfc79d8447156e02a45ed86bf276e00d430989de956f1b1480386bc93ab027c1ff89c707fa16f249cc06d07be3a32440c09f067e045408f83e707fe0e0c191821b272e5944bcc413d87065e7c4ec809f07fa0ffc09e85fd1fd61454b3e413d8706027c09e879506d21e640af833b052a3fdcbd1413d93b2208404f8383027a0cfc0af413d813e0ffc1fe89d9138e28cc95e946d2ce2588c2fb842107f60f9c1c1814d0646277c22d88810692047c80e93c71e76275427085790132116c01a861309363fdc7ba8939027a12747d38965156d) (q (ReplayFast.packedGroup 6 0xfbc096525ba4b65182a14c4e90191509626b84cf2a2e17d29fec9dd08fe274a802c27120094fbe2b79578a52701bc94953d78d121a345165397a4be46cc8e3539384c619f29c2c783049d4df6292886ca28721848a18862a6df2a0c1e18a9ca62f4c5c559536b8b6204742a0533d94521a8c5815335a66a290c1df8a82a66b0ee41db8a38a6474bc451c8a97078e2a02978d2f1147e0f5c55652f1877e0f0c53047258f320d941b487970e494bbe1888a42a5d71e242a24bd985022f62970cac3152e0edc55652cd8ece1e7a95ec77f0ca54ab628080af0b065e3244cc2b71131090e13e84a52e7108d611a824300694a760d49466a52f1b5c27a8720a4f716dc09185baa4d304a4ac78124a4a3190c7454eff8abe40348934d3f8ad234fa728c19d1dfe3c52675cceb0346069c0cf8e50a47313d490acd0d20f21c6a8ecc7990f2a31428e7c58329a9470695c8e8aa32b0ba47715183850231e269fc5f9244d343e6e08d3f1a1e14346c6517d98be11d2568c02b0d2e1a54568516589da15a480c5015a02a43e23edc03b0a4a1294a0647d3895e484239cc0a30be50d0e4ad891711f2258449386eb0d2a20cc3ed87d306fe0ed439c87330c5e03fc10f8342a25f0d4c1aa80d318fe0c042e08701294143963d793eaa1ab10ac89b4e7186fa040c3b48e709e1b1efc3fc4ceb9e1a33ac73a48c7a82a0b1446350a78b0a14049b750a58a2214fa848c7670f4531ee3c28c7aa11f059486f507b8b221f6283bc1472c7940f60848f28a0435c3c9074e7f871a39fa7fec6f523813e0605f82de9ec316d4626440988125df27a3c695044e0c6a79fc6a3212d3cee1bf83fb08953c0e0a893ee9cff04ec5bb4e778af216ea738d539066139a697880d69cbf0dc45054e5b821204144c84e4d9366270411289da9c8f036c1d24e45aa5a39f26fcc131299d373e3cc826b06d935de86e91549a1b1c6c135872099f7193c37c4ceb8342069c7254cdfadc619ec22d803499bb1b5c38d4cd7a1ba1eaa66ac5330a764652669c7dd0ded334616482e924a2333e3668005000240f265dc04b275132e6afa950a996f037c49c4b9f87862e7a655c05108e5329e36b8503287a408c8dd904a994b0b5437f40a98fee02a2651c2d52cb1327e86a9211002e41925f7c57d0f7616f2054d52317de02a264ec33b05aa105a5c6c51d171932662988c97a376459264ac79b0f32124a649d32d0ded32469a3855e991f47648314c8d89e212cc2834c8b85825cba644d1bb0a62454493c4c7f86ae0d4c0f84c7d8372036c0f54c7b88d641ea634c10906612f9e3b385c517cd319e1a9835702ee07b2632d633024d318602d853907e513762bd84dd09a25a1a62fd36b2ea531762bc85ff21a216da62dc37f070e093a1e9c31509ae00c405f89b307a60eec5178a1b26a241da62cc2d52db128561b98a1498af136422d8459099e191c355972b0ebd31563ee87e72045311e01f9384988b4f048494c31a0fe0e041bf8c30987f09e401e8bd8987b0d841a9829898530ad42a84ba7808a1fdca9186f705524a5a2f2c5e529751c3e12d870f129114a647c8917174e14a2612d12927ae22e260dc5692bc530362c2817e961314745844c0b8552574a604c5d505ce1fec39044b780ee12dc0554c079092301644f950a98071b5c929411b8f66046a600c38704be0a4a5fec0d301c12feea16946882df05bc4304bf983764ee25f9c0f500b2070419d853302592fc6279858109c12fbe26d92cd26212fb62ff977697d71dac91c4be9895a49c25edc04517b52f86031902097bf14c4b6b4bdd810219d424b45ab8a0616aa5edc52128492f66031943b10be40da5ebc66d2e0d2f5609c815e8b5716c42d585b522d12f4e29b8e469797440c30596ea979312e423a4bc7855e5b1c944487786fa1d8c43b48ff8ece528c47f878c978b0e143be91cf1a412f062c185ea8e671ccc39d852a92ff0e34a7c80a32936087c1b3831b0cfe0a62483c5cd084e528c4c3890712fd2efe3be912e97771df41c2834882930524a2c4bb18ef641ea5d7c50f1ec12eb61fc937c974f1cec3eb4b9b824e04ac19d81ca973313c44814b958f9a489a5c6c6170e7d2e162d8853e970316bc29f4b7f894253025bcc6d109ce23d25b7c0e725d52c5e13896c095c71b2427788f495570bcc02182b520bd28ce19283290b0a525a508c80b22792766993966f10d9272e3a59428938f12b4b64498b807202dc8d995aa917f12b42a4488180ba554241ed6d510911ef644f9214860b1a3c5814133abf60d741ad835106be33ec13d8cea823f0ba4b509236813f192c97740759ffa027c1c1918300e9026604c8b970d4a2faa04cc6a30d422e3203ac09f02661e1c1fd83ff022a01ac04c8074822b116c26c821a80eb04cc1c19087022a047c01a860f25c61e1c5bb80a50b2a01d4182809f07fe20acbd286c28e7f011441e84688c27116422a85bb0a8d091e12382390f0e0c8c6fc89d50c261a763e59022891f590c0b1447786c20a521a7c5852cbd086e22a86fb0cb502a6b119522813b1cfc06c4075891e01d41a7809d0b2e208404f89c7060a0fec1f383b501520c441838c5918ba311461e87632b3e4cd43838c56815330cc6498c8f18f626d43d78763084625644ad8977122e262a04ec09f088e271c09983ff070602a45718ae50436) (ReplayFast.packedGroup 6 0x1bac89786951fad44be22d84570d7a3fec1bac30d14d9045600f80310f0e08fc1ba945518ca045250fca1f103a2b5a50fca1f10462b5250fc4cf09b2261cb6c87fb0e362b3c38387cd0d6e2b3437b86eb1fb5261e50f898715a620a418a8ab0930f287c26b84590062115cbf48ab1104e208456a8ad7136a25644bb90bd14da10ac300855d15920c44522898713f6034c89781eb08965564b274987884e17344c357eb88b6115432986c305f219bc17e57e9862a287abf3c3b50efe5f9c54297c71e1a29141dc8a9eafcf0ed43bf83b707962a7c52286f51e195f963d1876717022b1a5c2c45508b21e145c257e395c22b4c22f8b02af37116c22b979aad4b08f4b5257e186461e0c3af575f879628fa585cb0b2ebe2a92befc6ed15215f7654a83cb14b92abe20e841b155d5f6e52e8a65149227b4526837711fd10c61d6893908624672becc45b08b2442cbe9875eafaf2ad42e28ac4af1f5e3c51851bf803e00c48df57cd88b61164be997d50ebe0d44be657d586b20d9422557d389ae00c43df87df030628125c0c45508b22e022a3c7810a8d16d63c086828a8f115422c85b50a8d5f4622d84592f7233343cc97550efe4222baac45b08ae5ecc33b470d8e1a5d529c7c42d02764e3abc7d78f0b9227a2be7c36906ba3152be6c35b0895563e019801f049e3dd4729958f08023932bc7c5c10b8a5e3c51157cb8b8217242e28a0d2f1e2bc2be4c45508b21e2429f57c7848a590abe2c53f15b15f0ebd389e49cf7136473d86f6ad8f136422a84590dc61bdc31f96c70fb14c6e022931aaf831da4a3957bf88025ef2a95d52b13655ef626c86fb06795cbeb978a2eaf734f5c51586a316194b869b792e0adab5b549eb8a2aaf6b5ed411286eb152d5ed63758a2eaf67136400f802d004e133c01884572f63343466f871aaf5b116c22b86eb16062a4418d867f211652eabd5ca3906362972bd3c033003e009c01886eb0789590e22d84552c8559e622d8459064659e2633c5e118cd5ce687f936fae724dbabd2c7950f2e20b2aaac21f2bc608ec3759554878f135c01883c703063e3c502979f8dde26e2bb0d4bb2ec25552a5dd4bb2ed71a043448b028d6f1adcbb5579d88b6115c9c9579b84c61acc33d5799879e282a347c45508ae1a3c7e88fa71f7a3f2cbac847f0906247c06e8f7aaf2f0d5c1b38298af27135c22c84cf08ae1574bc8d127028e17c2a39c37328e6264abc7c45908ae051c2b2578d89ae00c48aa8184af13116c22a87610ec61dac3298b02aefb0214260476f8ede1d8c54a5779860a53c4567869b16195dde12f9256a15300cc00f802700622c0c54890a907895db657d8a8d13ae42a68548a148ac3116422b8560aaab2c1c55e8b032aaa2a42bb5c4d908b61154a508779047a1bec32955e3aec6578c53057638dde1bb458357618dd63f5abadcad3153e2a141e18a1493eb27d41e189f095e7171c57957558e122c4253bc70714ed5ce61e783bd15015cbe50c83cf14395c9e3468b00a943116c22a94a0adab1a8cb6a552b8d46278234ec42f0d3903ae0c580eaa91f00fca474cd38db6334aa08c2ad282131a63ba8c6897e311645f84b7988a22de2608c077182132a625d952a87a30f44654553f8af254fab75c4f32f114246022846687930df4848411b8792046a143c2f5050d32ae25d8caa8bcb14542f24bdd89f62f729bdc18b26f5203eaeb880ea9b700eca6d426f819e09ba080c893020147ce2749726a29301ec8a451b7889e47ca868d60d236d17fe2ff90d0a24b00ec8925159831245626bfc4db1afd08be15f822eadb3116c22b975aadaf060c1d2429d95520a7452e56d588b6115c33f93d70cf62c32975d58f145228641138a1287b7288453783031491048e22a8459024616c497543c7878e26e41e48a3e878f0f6c1e389c4ad8f16342a3424787ce091a34ec4d909ae0d94214869c929b115422c894cad4311fc7e0568d88fe2baab43cae508be2c1ab3ec315145d59de56b8b0b08be2b9ab38c45508b216c4b1e4a7594ea117c537566f940e117c4fe4f1d88ae3c7400f968f25ba3cac06d8f09023e3a9ab2cc45508b24bae3c485469cb7396c5448103133904f60c384d708aa116409e92eb0b7959563c0845508b214fab22c9f1021227f28fbc45b08aa47da4efc45513bd088e22d84550442088c54b8b072c871e1c32d563d8ef614faafac6ed2be94e16019801f0efe4e12b19c4d9099e58462159610ac4711547d555f5844e3daaaf1c6eb14a9394622a8e50aba71e04096559f945e2b545839755152d4cf622a8fa8999b333499e433d88b61154019801f02c6194c19e82489ca30ac47d4413d9ca204f2acac4d909ae11641b2842f08521f2c85c558facaa08841118a90ab0b136422d84550df61bdc16a94a0aa7300cc00f8643049d2e063c08b80aa33136435b86f6aa2f136437d54f78d3e1a9c58154f188b6115c580908b145152ee58686951601528e3468a1c8d071e5c3dc9022860b1a0c1828acc8d071a143414d838b22275a330c45508ae360c3308d96a32b0bac8ca54a18ef21962341c68315a50a7614e8a7aa9372b4c3518a1ea92f0e6c7a4549587363d02a41c4551cf935e66bc859ca8db0abc4c5546983b24b3a92dc2af24b5519e2748cd0a8bb0e6cb1b545993ae14144e6544d89ae007c018965f0366))) (q (ReplayFast.packedGroup 6 0xc422b95e92bca037c06e80a302ae333412781f11fae567caef817f0fa242a2091c82100ea059c2b0892b0bee147426c86f708b6115400f802708ae061c091936b0b6241a42a0860114ae205417195e92bca037c055964b21164b6466588591fae4144b2397610b410b8e0c3856102ce1fec03a8033003e009c01884570d8a1af455b866f0296073c0bb82932bde57c41288569055202fca52859b121623cc2e985d508fa3a120bbc4d90dee135c06f80dd051e07ac0bb965f05c6578c6428f8e92571d2c22a84590f8b180c29f466788b61164bf0416782ce158626788190a0d0f3e3bf845b08aa0c541898a2d2d4a29720b3c45b08b2059c195810310420f3c2b0866715c21e148408b850825199e2b083cf076a01d40b3845508b21a8450a866701fe34ec572466780ea059c0818821079e0ed42b0866726920c6c50a895b043e245c495830d0f8924ae1da861709b211540b186e30df60b643ec919f1d151f169a4895b122e285407f831b043e116c22a84570f8a196c3c28a6f1ff61b0c12f897f133a07e44fe87d781a643023e2c45b08b21b8c31f96c7125642043d98aa08ccf116c22a8ac315661a843c29349063628544ad821f01fe245c32d96c70cb115861e783b500ea059c08188210eea199c2b08ac10d42264c50a895b0a4a042448b8a370fb2272454e86ef07ea290a2b0c07502ce040c41083cf0cce116c22b830d062a0c4c3878a5d14f628b47fd825f047a2c342b087a3814653f22b0c51d003e00c422b8c651352041c0fc8a090ac22bbc23f8f1a8e1f1dd41da86a1132628544ad80ff0a4a041c0848917146e1c3c4bf898d130a0fd44ca470f942626cc1fa8a1a8ccf0ed45898ac30d42285407f810713560c544bf8a2e879f01d40b381031042185c1e78b131586199c1db90ff15590f3e410845b08b2115c3878ac1079e18042ae8aef1f0e11fc1868b0d1ff629ea39ac45508b255ea387c32b0c2e5ce4333c6030c27115c7c38f890942127c7098a1501be467c73945b38dde2972295c2b12339107e26b85b282cf133c309879702ce107c2958a82883f059c3338a9502ce199c03a86a1083d199e3cb852b88b6115422b96790f0e20143338245254614ac32c46678fae24a2295c3550702434220fc70f02ce14acb9c841f047a43fc54087b323a624aa295c4d90df61cd451c41678e1e01d40b3876f15062a543e2841f0d420ddc3d1895b122e23e422d84590cce1ecc54090810f0a2a2449786ef0a5608f451c492f876a13643ec859713820fd437d8fd68f8b01d454a86a10ede0ddc3d1895b122e23e41da845b08b2107c33387b3150242043c28647151214ac3ec859713820fd439dc313147114ae54487b315021cec37787cf147214ac1fa80ff138253e472d4667876a116c22a892b0dc61bbc51c823d0cb61e1454493eb1f02270220fc3151431059e1da879700ea116c22a96790f0e1eb43e28809100a1f5c49484072f8e091437186590cfe1b0c8ae816714d224ac53d4167861a2b0454e8abf13921d8c20f87d5288e25bc0b3892f13f2199c2b08ab492571d8c1bb97710f451f5e3cb9679100a5e7422b845b1ff61f5c467ca69062a285a3ebc7972cf22014bce830d06162872387c79708b6115c54b96790e1e2b0c4048805119e1e1c22d84551252091432c86c322ba1f5a494c78709b2116c22a86fb0436194c11f86c2919f3fec3ebc30d14f91c3e26786139042141a2d9c7850c25108e203948487972a8422f8aa48773274422f89da82430484b2c43758efe1a0a1a3c45b08ae1c043838fed159d040e267850680eb133c2838987143e2b4c0818ad7032a0ddc1be8373156226645428827129a01d456a8ac7027e04ec564890713f506565698ad707c600cc00f802700620dd45588827070e2b543b187af0f4625644ad88bd12ee245c85e8a6d0856112c1da87d70faa1bbc5228f3b07d2100454f975b068e108c0ca90de86eb2b4c56b83e308b6116421f882d2fca25644ad892b117a25dc4588375076a0e3454f83250f7e0ee454287830ebe0d9449443b9871a2a7c3df83b515ae1364019801f004e133c01883cd07960d1c52285b30e463ff43908a6d159a5e743878ace871b0edc1dc8a85081229121bac41d061a0c4c5368a4508121c8c5428a9f0ed227dc19887b50aa6437c3ff950b119e405a081c987143e2b4c1f18033003e009c018881910422b54558876306ee1e8c4ac895b117a22c41ba835706a60e041c68a8513320f3c72f81f9020627ec1a385e118ce07b454f81650f66106c86f43e388b6115c33f868921162b3a1bac98710422ac41f180a3134a0dd483549a5930e0f8c0518a1f10422ac489789a50c860a4c1bac25f06e926964c38a1f15a6206456a882115621d8c1bb867f0f46256c458912f134a0c4c52249a5847a5f1ca7c8a8501fe0f3c19843e3943e2b4c4c3882115620ddc40c899907c62b1c4d2912f143e2b4c40c8ad50ec6208455883770cfe1e8c4ad891712b222f42fb845b08b21e148408a9f0f660ef451b841b21be1f540fc8313243a1b8c52297c72eb5269656a876309b2116c22a845721162b3c34487a312b225844958927134a2b343c2906d0cb208f437d49a588ae116c8458acf0dd626947f98a6d043e560a1f1c99915622b5456984d90a3a0f8c4ad88b1218a2a1408a8acd0dee) (q (ReplayFast.packedGroup 6 0x7c11e84471e760dec1f4803109ae060c22484590cfe42e41b58b77024a027422a93e686f70fa401884d70802060c22d84550cb6058c3c2867f013b02741bd42ff84e220b41da861709b2115426786fb0e861d843c387851136058c33f86ad0e361ebc459867f076a11845878b1115260bfc52c446189b2133c38d867f0df60ed43878ae516322a5c2308707063622647ed470f899e136438d890f0e0e3f6c3778a490e1e28e2487ca7f060e2992459d77701ba30023d7cb13162a2c342d987af0e0e1f544bd897091371e1c10f86472eaa226c350868b1619226e26c86fb2f563f5c2d9831b0dde2a5a2d9c5b316251d0e26c86fb08b6115426784570436194c10f823f0cfe0a3c35697ab0e36226c18d8b13162a2c342d987429137133c26c871b08ae2a5c54c8a930dde1d0e3838fc7094238fa123c123024220ac416807300ea136422d801f0e86091c3a587e12c16086a3f0c32309ae1004670892b06f61a8404ec09d0ec61d9c572474388b611543a1960d0cb2194c16a97bc848f048c090882d088e01cc03a84d909ae116c22c8031048e100479d83e903061f2c3af83f98ec21e141bd86a101390dee00f8031025a135c2de8b1313c22a5457083a5053b04242cb8f1c813b0fa4200811b15122a5c54089c1259a165c04e411b8802007c018812d09ae16f41f48183076a28549a4837312b2256c45e88b1122e09546348e5b1c8e2a84572938f0236591212ac9c513a227942928a36848f048c090882d0892111c1da807300ea136422d801f08b25ef4b0c867f0d86091cb21821b0ec21e1412a83eb018224e4141ca4914ba28e44dc81091429095633f84592c3220ac26c845b099e115c12a83670cfa1c8417c80dd01b6034c30089390aba57c45328a4d0b9a27b212ac45706da373c12a829d060a0dec459896111360fe414182ab081f0c2c51a43f9894209e47b74305945e28c45098a1905ff1ebc3779772848f00b40138031048e5192090c0730efe116c22a87ef0ca6196c3f88617003e1164b2a82ff02425834885960b2b460aa41698d450e7e341a17fc7f12caa0bfc3bf845b08aa1fbc329865b0fc2007c22c80310e725834885967906a2582c0af840d02590bfe22d845906be0dac88541218fe201d4039877f08b611543f78653099e196c09183b91062115c14795ef0c0257c42b484d90d5a1c6c11f821f076a19fc11e97ab0bee1f3430b8121030e0fe42ce890f11aa259c18987728243007c3f787cd08b61164060840f221604840b3c0452969048668a87291a2501ce4c7894d01be037403a830502ce048c22a801f08b2009c267803108ae141c30096551256150429f8a57105a048436282ff12aa028cb198ab72536112c03981b303d5048626c96550dee5f2422a85410bee147401884572f6657a4b258fd7130e15a4bb1873f294a577c0c38121286d263e26790ec930f3f0c7f38fe51df63a5c16482ed008a4a824a6c4cf21da25324bfc4572bc925360b3812300ea136422a845908ae5954af285410a7e5f2441686f70d8a1af417f80ff0ec2518c1c382632c660a4c225821f076a5eb42e9492fa5d63dd23b9cac1153a2a0c99a8a14860b116c22b867f29ee0c14bbc94f121161a6c51641218066007c0518121049d1a3e3478aff15e6283a347c68f140617144ff468f8b9217345744561824a150221aca7b131e299c73889bc883b06f42a043cba1761c821bbca2d142a28620b3c1232cee5f8c03a84d9099e1a840b38435262e0ddc20e85610e0250f4390868f08be1d944ac895b12ee22c43ff87ad0f6a199c1e58a890e461dcc524468f883a2b74966895912ee2c2c391831314a9158609196772fc601d421a88310d42116422b82ff2eaa180c300855d0ac2117c3478b008ac3115c56f8ad90e0e11fc7e2443582ce0ee6267834d904e141a17fc6c52f3a1af20b3c1232cee5f8c03a86a109b2133c37b968702ce1c6c35e8fd70dd62c043838fd882cf5f8c03a96870ec6048cb3b87af105a5d5436283872f3a1c04b19844b076a059c56e86eb0faa25bc4b4895d12ee1d941a693e882cf5a1c3b187af0d424b344ac895b12ee245c9f487d521ca109caf183b92ab259ba091c07502ce158409197e3020610d4b438821262e24bc22d84571ff60bfa497c4d90dee1a847eb86eb087e1e5c22d8459099e24bc38f8805062a28a4aaa825f052a0d441c0916c925f136437b8fd710131ca47ec44358206059c091807508b6115c35e8ffb10424c5c17fc30d14e9048e26781230a0d0b8e57b81f7140d048e03a81670ac224ac28e84d90dee1e5c26b845b08aa00cc00f84590062115c410812306c210d421d8809101a06143af867d0ec21e2435e8ccb2bca3f5c30180df2bc6270c2a0964b05be03fcb23824f2aaa174a144c2890d89048e0b3856109b21bdc03a812308aa115c17f95e528c61b1414682e31f02578a17fc12308aa007c01382ff01564dac17142ff82ce13642b086f700ea09c4148828b2b5a53c430186010d1e2c0a091c12305c720840b384d90ac21bdc03a84d708b6115400f8459004e133c01884570c061804be4853f20d2150440a876101fe4a6c17186c50d7a19bc05187a31cfe3fecaf7821f02fe035c070956305fe174c9b7847d1f1d174e5899473152d11f63e897ac85c7059c26c85610dee01d426b8033003e) (ReplayFast.packedGroup 6 0x2aca483c35f003e1ce4ad148ff88b6115ca9c86bf1ff60dec16d8d45017e488223bc7ef08ed1f8624e8455003e00b4013803108ae337c47f80a5014e037cb2a95a30fc123fe00f8031004e00b422b8cdf06a20a64bdc8d7d08c21bd4aa88133143628741db8a188e1f1f743f3870f0aca0d443d587dd0e1e15942678507093a1fb4459c4bf1137135c26797930bd659541a8835f003e0584ad18da31b52432469a47e1af72343a3ebc0a70531194e22d84550d6a194a3d7c3250f7e15923b9d2eb08c23d7a3a1d7df14710f5e10f83d713e64baa39dc9d7134607fc55c470f90620d363f7834d0d865f5462a46c386a2112a32ec30f060629a2309c9b3061626f22b2c7950eee408a230d335153a5d7c54043d788b61154acd43d394a22a34512909715f50c265418a190612299a1e6c40d29090f1e72d8f0b034e3c7a1ddc3c713820eec54043c7879a0edc4e242dda70a0b721d7c40d1fe10c165128a230b8e27a217fd67d15850a763218cd28493007c0608031025a0b4caef8add053a2a42123c4d9099e0e948a28cea84635e7c4f24123862a28a2090c16323ee5192039c073024601d426c845b08b2133c22b809d0242092417f86c3060a20b441586fb046219f4390963308961804301835706fe1cd42ae8247075e034c5e643af862229945308a4d13da241c524430584920bfc22d960d00e61dfc22c801f02420c14b05875f28ca027401384cf0a0e209c1d780ab01be43c4be983cf13650ebe22b8459099e141c300855d104e092417f86c3075e09acb0680730efe116c00f8121060a582c3af87df0f7e027409180752be20f1c86083cf14260c4c32e43cf862a4bba1e3c4d70062036c06981851af628141dcc9b3062a27221d7c24905fe01cc3bf8121060a3e4c04e807508aa133c22b8507104e0ebc8ce82b128c50ebe2678507104e583422d8459003e582c3af9465004e02ac06f90f12fa60fe44d9430584920bfc361960d024201cc09184d908b6115426784572b961fb43ee834d18aa59e41ae867d0e420be4069835f08b2115c39a91270206209c23083d3061e5f6a17fc24902420274039812300ea116c22a86ad060a0ebc148945505fe1dfc32d87ed0e6a0d341dc844b10610ee6051801f006204ac3f68827077231546a28ab3062629221dcc0a3003e00c409587ed0f36037c0e683ce869b0d941ad8c5485ff0c1404e807304920ebc148945501461364091812109ae007c018882d10561bec17f834d0f0a10b4214812b030a180c00f81c901820f1c65b8a60875f0c1403982490d5a048404e812300ea4f041a6923d077220c422d84550efe196c22b87ed08b21cd4300855d079e1f7422b83d708ee4cd415f8a43147e0ebcbed44779ade35cc62a43d79c0e12847b743cf803e00c422b80c1025a33ac9fe89b91f0e0b14742434da12620b2182c2490cfe048404e8073024601d422b821f0c8e190c147823f051a0bfc1dc88310c061cd4af78f0d069a0c141e7434d956614943b943058e760c6c1db975e85ff20b4225828586b61a72124c121013a01cc091807509b2116c22a8033003e116422b9755050a20b437d89290ca6058c836824911360e1c2258363085a10a423b92f10aca2a645458a8913e2241c54b428582420274039812308b6115400f8459099e115c3bf86530cb21fb417f8c5506be0d441ad835d2c160a64283860101be03744139127050a07c468097db14850bfe17f91d91b5d0bfe22a845b00e61dfc32c8121013a01d4267823f069a36bc22b849f0d4235acbee8ac0848f1154019801f142609245168a1902c61a84ae58a2f07ae0c12090c12300e6116c090877f08aa1bd432d823d0ca6583426c8459099e115c17f836306b60d843af90d10fbe1c8421b84772dea091a23bc4d708b2133c22b958a87a711dc5104247824601cc09086f52f8e116c3bf84550cb608f412382ff099e1364329845706c24344390843708b20d8c2b284612c1a0d6c3af809d05c21f7c30b8075079e0f4c18a8613143111865608ab3156a2b1423089f885ff01cc09086f5013a0bfc06f82e088ef28b45118a3113d2118662088fe87f30c2c18a8a6886f72884559830914dd0bfe17f812100e61dfc22d84550dea196c11e86532c1a116422b86c30cfa0d743af87bf0062135c04e82e1017e060c06d87df0246091c41897c700ea007c300973320d249a40f5845508ae518c39b8729135e591479342ff824601cc09086f50efe027426c84cf0e420bfc06d82e085ff116c22a865b047a5faa123c3b9024302740398123105a04841239093047a0d6caca82dc848f0274091882d105608c409097d500e6136400f84cf0062115c361824721a21c84b19844b1e760d4417f812b06f60fe426c84d708b6116483787cb0ebe42e432382dc87f3135c01887d702fd0dee3018ff085ff112c1a882312faa136426b845b08b200c43c2875f0f9641bc17c80d3170a05fa118c3550461091e26c845b099e115c86a91370e4257b2090c123105a02740398075003e009c4bf8247015643540908a2d061629ea123c387212608f423b41218d425ecc41684d7003e009c01880ab226e10b42149425030a3e347ec8f51260e3f4204ec073024601d426c84d708b611540188121105a20ac223824705fe08f42008f3b07d21f840c187cb013a0fe432c409d8802)))) (q (q (ReplayFast.packedGroup 6 0x207c21784d7003e00b4013803108ae3cec41082d9017e16dc89b844b21fe04b41aa818319be5ee47ab89e5138226144e889d7020e164479448ab89b2029c1c382970df60b54225489b86f6207c039849d085e028426c84d7003e00c437b86fb1e7620842db87e1113604ac09697bf226d226e30b8e5323811f8679d84d708b6007c01884572f7219ec1aa844b2f7e0fa409696d72a550dee1bd877390521414039473b94920c445104723803e00c409583c522951a76b188f24860728bc53e830314c10dee267837b0a0d108e1ab88aa87ff1364ac286b50ded0ebeb938a2886f70dec050882b09ae16dc1d783c50716136422a8033003e00b41ff80e50f564aa4baa95850ef2029c06f824f2b5a28a4580868d2b1d0ffe050849d075e0f141c587950066007c35a84bf0d761e9c85083c507fe028426c84d70066007c127840525d639341f48e5b0f9634d481143ff8066007c64d83fd08024bac20243c5803e00c488743af8f2a136426b8455003e00c422b80a502ba336c260835f0f4e408c3e583e707d604b21bdc37b014a45d21bdc0a109ae16dc24e882b07160dec1d781c91a065e321d7c38b003e00c4ad1812b0efa1a74225437b814220ac1c591550062007c09384d702fe0dec5df87e086f726bc4c281fb28b10dc622d84572976422c6664309916600cc00f824f1eea4bac26b803112520f3409683b91eae060c391837b0612164c81e4363820e5f02050c03101421e0c3c0801f08ae11641b894770256108c03985052f26449c0a3836310361fa43f584d7075e0724ae68184875f00c400f812b078e26bc39d81fb13090dc6211807301421e043f487eb0f06127422a801f0062115c1ff812b078a037c260867f075e02fc1e3945913c2274c4c289c106e227421d7c3c501be00c405087830f02007c1ff812b084601cc3f4877f093a00cc12883af080b381c78393451ee10ebe00f80a10efe1e0c0198251078a037c018878107fe04ac21180730a0a1fac1d792eb080a311421886290d1f38b4295c1511e4910c657b8205157910164c8898d044e269a1e2c03101421e0c3c0801f07fe04ac21180730fd21fac3bf849d0066009c0e68ceb13a251644f089d3078a26144e0869506e304d41b88107215a17e478f43ff884601cc05087810fd61e0c3bf83af014a45d41ff84050fd60b82202c01f01421dfc3c1803304a20ebc3c087eb084601cc052917507fe1d14018815d2e6604b43d184310ee50ffe019801f0062036c0ae973328ea46140968bad017e11841288f8f0f460be429540a1884601cc28280a110621a0c2118073075e0fb425f849d0f9a007c6778db3007e4e046ad83ff0c2e1ae4b0582a90d9a24da1ffc42300e612741d78db307da12fc67793811ab6115c6cc8069007e007caa88dbf04e20aa4049898b108e341c80980db2852347a1f6c45706ba007c0168027006222cc66f94bb1b59028621180730a0a0ebc26c84d708b6115422c802d099e115c40d97930bd60284baa97b3255222cca5d80dd014e037c4c397a30d1e36b488591968143108c039850510365e4c24e83af09b2116c2678457097e02840c3840507fe0fb495c861711361a3c5fe91550e420d541c396209137011405a885721ce216c464842300e61274866851d2572185c1d7850509ae206c26797930bd610fc3e684571c523f4c7dd8f8b24c6598c03482c907ca3dccabb8f2087ff135c26797930bd6136422b80db232e1a3c7e98fbb1dde5c943948fd487db108c039850510365e4c0508187097e135c26785eb0f9a13642268d071d12342c347902317fa1f7c3908e872cba3a3a050c42300e612fc33f8505103612741f680a1084601cc28284d71036133cbc985eb07fe1a3c216916f11361f7c3f886c320460dac68580db1799226e40d842300e6141424e845b003e116401896551136049c5438e5b1a72442c1e343ff89ae116c22c80311b523a246d580db2216408c8cb8f8b0fbe05fc48340a189ae133cbc985eb13ce51644e985c51b5236ac81187bf0fbe595405043ed884601cc28284d71036133cbc985eb093a0ebc1ff83ed13ce51644e992b90dda17147e943ed81665f3426b803107da1fc40c1953087ff02cc2118073097e19fc40d8505093a510428e8f3d1136231cbec8bf7076a0ffc2018282918f108c0398505093a510428e8f3d09ae206c26797930bd610fc3e689e728b227844e989b90b8a2f9c2018fc9118e3e2a459c45b08aa4af2211c825102e108c3bb879508b6116426788230fe2442c2838351093a22cc3d544239046133c28388170eee135cbc985eb11fe4ffc211890f1f1624a4beb83152f1d24a655c83151449243e26b80310f5e060c3bb84cf0a0e4ffc1dc8907834e06347a644238eee208c267850727fe0ebc32987af00661dcc2118bc48ee70ebc019801f049e0f343b948ff8eee0ebc41184cf0a0e194c3d78795003e1f7c2b2866706a21eac35d955111fe0f3497584611aa923fe3bb83af1046133c28386530fbe159400f83510f561aecaa884bf06be135c22a8459006216e42a2816125191f8672d8f01031a3c2a3dcc5f91d0d1c3e2fc8e88875f0ebc282882300e519768ce865d062628721d7c70f0f721e5c333845b08b2133c40d88170fda1f9c3f797cf18aa141c84087e12caa11dc23086f511fe241c6a283af0776) (q (ReplayFast.packedGroup 6 0x135c019801f099e2bf406c8b130ef60e2c0819375132e207c3d58105161e28bcbc98b190bd61c6c35a8a97049e5f2c3838b07044a3df206cc0a10f3a1dcc415842f013a136422a801f0062041454b876906e603642a0873501fe1bdc58387650d2a256c50a88b1076a0ccc10f8225044e28bc53083871fde44dc94640d9814202743b98afd020a2a5c22c84570b1a0364578855d0b82264c49085fa81b3027428e879d00e6127426b8773014216ec0c390cd0b1a2bf40828a9706e61da43c68963124617ec2e085c7141a31f406c8a2f014e0e1c5fe955914fa0c1c53040d981421e7403986a31d1612fc5fe80d88237116422b85e90ab9041626b931d0b765f2206cc30b14f902761bd882106c6027433f837b014207bc19e811b020a2b9457089d10ec61e7c4ad891701b22a841f390fe820b0dec04e83630142135c2db8247085e1c8c0f7833d02363c7c33f845b08b2149c08289e513c24b344ad8343122e276c3c3908121320ed412a4105820a26a496689ab12b6245c4d4845b08b21db41a189a701b21e1c8408994823707bc1bd842f048e1c8c05084d70b6e046c1da8f1f078e04de4e88e5b130a041c4e0411b813a0d8c05084d70b6e091c0f7822306f610bc391867f1e3e3e2472d89d113c204dc08d89c0844719fc05084d9003e1bec06082831d0e0af47e641ef86f610bc123872306c608c417380a109ae16dc039849d013a19fc26c83c50df6088c1da83fd03de3f3444e82b12f5507be05084d70b6e0dec21782470e460f14019822307fa0ed404e836300e608c433f801f059a0f4c0f786b904a230021e9c0a115ca2c4c54b852514290b3625f8072844702741b180730142135c2db837b085e091c39183c508960dfc1c384bf28ca028426c86fb09ae16dc039849d080a088c0f78fcd1f123c7c1668e26844729841118a2e83df028426c86fb09ae16dc39d869d0fa207ba123c23106c601cc1bd842f0f2e007c0188389226e0294123816106be0f4c096833f204620149a343d386c601cc0528389013a028426c837b085e44dc12383030df605841af83b50462135c2db849d0cfe1e5c0c381bd07fa4d1c40290230f16191c30b86b912724ae41e98a6114921644743423186c601cc1bd842f003e009c2678231226e0294123830322de035c21081bd01c10c0e00f80311e761004096424786c6524c039423188b60dec22c809d048e136405086f70c7e42041b180730d7208c426b85b7085e00c43918f3b078a060c00f8613074a5a3c1e3424784620d8c05084d70b6e01cc04e837b085e091c3918f3b06060f162008ff08607028426b85b70606241c57e89ab04022792181cf1f1cb62794bd386b90c25091e118836300e612741bd842f0e460aa405084d70b6e1a747e68ae52882241c05f8e8c8463028426b85b706f610bc26c86fb0e4608c434e8a49060e29ba118c59306f610bc05084d70b6e0d8c1e2872300e6027433f8797003e578c2d986b906061d8c3cf895b122e0f6c1fe96790182091c11843db86c602842d98763013a01ccaf186b90cfe0f6c0f782b1146e0a0c1f58a3e8b27028426b85b706c60dec26c83c50df601cc04e842f099e3e3c22595e306fe0e1c355830307b607bc38f87291f2d0f1621783b521fe452c9914363903e0dea090c4550241027604e889b06f610bc05084d7003e00b4013803108ae207c89b844b10421c8c1aa837f070e16dc66f96d504923fc41e2821f0b26394c4e889e1130a0d8c4e0459381420dec44d809d103e10bc225837f070e135c41085b7003e00c4013802d08ae0d5466f96d5226e1c8c1248ff106ae136426780db21fe0be44f1871f121e22aa1e2c4d708b6115422c803102c63dd43c58e4d2102060c7ab424988aa51940b1892e813b0dec22a8457013a0f1440f8073014a130204ec37b10420ed444d837b0142136426b84cf0b6e207c224809d049210041f583fd0b261a4c5898a61152e23fc79f8a2f2f361f5c12f871e8d270ff41f58401103e135c2db83b5087e5e2434987d9152a16cc7ef8f2b06e2041cbdf89a9014e52723ecc4d70b6e0ed422a87d914722a0447f86ef0f66202c7ef8fdd1e5621dc1b89159055e058c7ac88c31d251f6622a899312b622c448b89f70fb2087c0b195e28d272b845448aa10d26264a2c9c5932f1207bc5708a4915122a8437789930f665dc20f7c5910a4a2bec546899306e607bc505459381422b945898a61152e149479f97c1145e087ca2d42498142092419ec90715ca27942c98afc84930dec44d881f0142135c2db845504922b944f28b13067a47dc0b18a97043e0424be0433d814227941b88b071ca63f7c96e95de84930dec44d881f013a127405084d70b6e09244f0833d2f4e0dc47ef433d876a115430b91f702c64ae44e0821f25ba3a4c396831a8493231c1bd889b103e027405084d70b6e136422a84cf006209240b192dd074a060c0bf83e9067a5e6c0538bfd0e3d09261bd889b103e028426b85b7085e007c1b88e531fbe030479d8248918f0dec44d881f0142135c2db88c7121f23fc483cadb1b06274247fc8ff1fbe1cac7f148ff8e521cb47f048c788b6115c33b84d70b6e2b944f28afd16262c3c2c986891fc21ca47ef48ab89ae00c40bf85b715ca27945568afd141a427c54b489b86f610bc05084d9103e01cc455889b0df6) (ReplayFast.packedGroup 6 0x1154019801f08ae093c62786c51eea5d647d997b5159901d622a84590a7e1dec39a807300ea313c3628fa680eb1474b2a873508aa5b7c2a097c908b214fc3bd801f0062028c94d84d908b2133c22b850701be0374300855d00ea5e7404e88210795027622b845b21160a44bce80a3004e00c44168177101a052c803407580e6115435e8ccb1dbe3ebc74096fd1f5901ce22a84590236027405380730206180cb1e84d90236027405380732db2133c081881d0e36180c300807503de037422b82832cee1c1c7e08fd51f9e3bd423f8483123d027608d84d903de028437b845508b2133c22b809d00ea01cc081897f2db2207430086030f4e1c6ca31855d0a7e0a0cb4396770e0e1bacb468fc0813b141408d81ef0142027422b8103106612744cb80a70d76398c199411b860e046c050809d04621e9c417836309b207bc37b97a509ae36cc811811d100e16dc7e98fcd0bf224a208ec45b0142027418382310f4e116408d882f21020d8c26c81ef0dee5e9426b8455005a133c29f854524f654041238f8e8237046c08e82548237027408d81ef0a0a0b3403a425586c6028426c81ef0dee115400f802708ae141403a80ab28c5046e1b18307014208c426c81ef0dee133c514811b103a28c412a8a2108be01d4357871b14561c1c7ed4255813a08c408d8a1d023a59c44c481ff1365046e0508a2f03de28a43b5825513d2027450e8363060e08c43d384d90dee135c22d845508b2040c41786af2102046c5158a1b14461e44302831d0f660ef47c78a2712de23342858a210a7e5b9c2a2425586c60c1c050809d04621e9c26c81ef0dee5e9426b845b08aa116401684cf08ae073c1bb837b105e42041d7855d061e09545178a1b060a28841de8dc90a7e1514a808f8e861f0f1c1d7837b06c6028404e84d903de1bdc55c85c71fa509561e383af06f6040c24e837706c60c1c050809d04621e9c26c81ef0dee135c22a8459061e095449494410a7e15142e385bb037e3a621e3c09d08b2115c1d7855d156a0c5451143af813a02841bd882f039e0c1c11887a72f4a135c22c84cf08ae17b4403912706be408a1bdc0a1046220741bb81cf06c60c1c3d384d903de1bdc26b845508b2133c1bd854b0bea3f4c2e687c515cd0dee18382310f4e115422c84570c02180c2ae97c486ef07bc22c845706ee0dec30085050aba01d422f8aea86f70ddc28e80a109ae16dc04e882f06c60c1c11887a709b207bc37b97a508b2115c7e68db32046201c2ae8af10b222ba21bbc1cf06c6028404e84d903de1bdc26b84cf0a960ddc2f68fd30b8e24a21bbc54b0a3a073c1b180a1046213640f786f709ae133c40e85f51fa617342829676823b0c1c05082310f4e135c22a84590a7e151408e89b086c7028404e82ff0dd607bc04e812315790d0e1d786810d3228aa183c30703de00cc00f823101ca093c199c02d09b2135c22a80752552029428281ef01421bdcad681ef013a10c44d3430783de027400f8459004e115c24e807302062074300897f2eaa1574055951306020b3618a9316850707bc56f845f160107be14181ef099e1cd411886b521d90a0e0f780a109b21164267845704621ad4354907300ea040c40e86010e361574180828315e22c3c1668b1886031364267871b08ae28c45118a2b059b1c1cb50428389b207bc11886a9099e027435a8103103a1c6c30090ed00ea0a0c12a8395013a0b3418a8abe859b116422b855d013a0b3418a8ab4859b113422b847f1f823ee47dd870709d61c0c2cb858f0a4a279c43592311e36214c7a5941503623a12141c4d903de08c435484cf0142027435a8103103a1c6c87687a70f525e9426b801f00621f2cb3c902306be0d6c1ae82551a8a04ac0b080dd06020fe212ac315156508c6050809d0461091e04e80a125c107be050809d03de5284118c073044f1414419422389b21bec090421b80de247a0f7c01f004e115c0f7807500e657943bc8c4920b602aa0f7c1ef0142027426c84d708aa007c01680310a0a4aa42db883301ba029406f80a70ef2194c3d583ff01ca1bec1aa835302560be47f88ceb0c2507be22c878508aa151429f845b20da1474050809d09b2135c26784570c06141c37d85bb24f620cc417958520e2127415480bf0f564204a20925106aa41e4739936f2e5e1a34587410589ae16ec22a801f006204142b040d989b2116c1fd833b0435027605080d90ee6040c0f7882b085e127404e851d09ae115400f84cf0062115c08282230e8a1e1411385bb0a8204948df92df014a5ccc8b784c10bda205411882a9288244dc1f482472f4e1bac1714247876a19fc26b803102fe03fc2dd84d90dee091c14994cd1d263a642fc976c848f1c0433f876f06ee1cbc4a2894312ba245c4da87d50f662aa2118c033003e009c26782510f46108438b80d6844f1364050809d04461e1437b8773020a040c0f7882b085e127428e8187219a0894af18225044e3a3422a801f272a1072113c01f00660944225838725d63dda112c4012909088e050809d0ee6041406c810303de20ac2178797093a147426b845b08aa1164840853f0a8a40742dd81c1037e061c36190cd2046201c7398e891cba07548d089f483df1dcc04e80a109b2135c22a84590f2a1dec40f82850a7e15142dd81c1036a1b0c8a9902281b31dcc04e80a109b2))) (q (ReplayFast.packedGroup 6 0xa4c38f836705be036c39c919508690a462828074847f089c03a423b847601d209ec3b52ed6197c03a95e3027a3dd435f823f04770fec113413dabc60ed4bb5809d0cbe04f435f823b047f5eb4589831b152d04f6af182d300ea1274039845508ae3e74740813d04e2029c9308e1c827b0b4c03984d70066007c018824f19360fec1f7833b030604f41dc409d855202740ca823f2ec6091a141c07308aa0b0c1638f5c84ab01cc15b89de848f01cc99e423f813a0aa40ca807308b6115422c82b11b22364c8859498844301cc22d845508b2355c7ae8d59221507be039845b08aa11646c78d8d1f66442c1638f82832b136437c409d855213640f786fb03de027413882a900e6115400f84590fba06549eb960b0c86363ca6a419588ee01cc3f787dd0552136422a8459099e50cc0ca90b906ea0d64a1e8d971ab227ac1108707153108c622d8455003e1d2cb05865a813b02740f7c0731ca1047615d8f84813b0474154807500e6136422a86fb013a1ae46c68d8f18a9027626c82a90df611dc00f809d2c16065204ec65f00e6136422a84cf06ea315438d809d1461065603984550566355a08ec2a9023a05de33f807309b2116c22a8459099e4f5c37d94330efe1fbc11f8177287a5ecc62a881b210211846b3417780e65f3c33f80750cc231541a887d6823b19fc154807509b2135c22a802d0242046e05392a8820701cca4140a180e6115422b8f98811311540398fa480eb040c050807308aa04740448829103a208c30186011f463e9403a811b1c31052e0d294688237136426b807308aa36146c484571f32128c7d387a720461f2c1ca84e5089a052c17f811b1f521f447bf83a91e82063c3669230823701cc22a84571f32128c7d3814b1b0a36243d3902309b21bdc14e811b1eca09e4180414b88aa01cc26c84cf2db2546438d808a80eb01d403981030112208c40e845509b2007c01384cf01565b6435b871b0dee022e7d587291f5101d60818089014201d4045411581be39f2045c115029a180422a80731f4a01cc22a860301163e8a08ac45500e60e440a68823103a115c7cc8d851b1217dc26c84d71c3205740b086030c02128c034813b1f463e947d381150f4e292c8118ed90f96036c1ca8e7d277e45ac429844320223dfc67391dd1e81022622a845700e63e6408185f700ea02240a686030c023e8c7d2808b1c320574034811514963b6406d8e7d277e45ac01c885310ae2164221901121ce44ac7bf808f029609e47b2414b80e6115400f833b29b24dec7a0411580e6115400f8187034a069c0c78e7d1efe3d04a2680c08117115422b80731f32037406f8ed91cfa01bc0d293308113028403a8103023a022c22a845700e63e642fb86030c023e8c7d28089133e26a44ce850b09021d9c966896112b623a447c84ab0a5a00ecb818ed901b639f49df916b10ae0c54953408b88b6115c33f86a10d161a94586908b1459022622a845700e63e6408186011f4a13943018fa30ad201d4050811d0bee11347d3808915c22b641be847f0f4a2b7c4b088e9128e12ac0468a212f3a1ab43808add0b321cba044c07308aa3e9c22b8f99020618047d284e50c063e8c03a80a1023a007c013808915de142c23f8481161a022c70c80dd0156037c76c828f1cfa07647b281a500864b3a045c07308aa3e9c00f8031010a02340a88a2d1e26098cbce86ad02561c0458183810ee214b447d89470e5e1bb4149823b14b9022603984551f4e115c7cc81030c023e9427286031f4615a408e85f7014201d400f80310ece4b344b0895b11d223e4255808d02a2022c0448f130a5a049c095850b030e5e145118ed90702036c73e93bf244e214c3e688dd022a478c245411d88ae040c22c86010ab904263868a7714fd0286267850700ea2b1c08e8ad30ece052c08480a100e6136422d845508b2133c22b8d851f321e7c811895912b61eb44bb891702ee2b540ca8a9f21022b5c2128a6d068e3eac9f49725084e3b6406989fa832b2b543d6807309b2135c22a83950f9620844028ab11f560ef443c4177821202840398455023a3614811814b1f4e116c22c8c5522161efc3ef88271efe2a7c55897e7071a1b1208ec4cf143e141a08dc6a92ea904263a58745021215943bc819482132b4c0848373150a1e0c3c381948213052c56987450ec2028403a8ac700e611543c6895912b622f47d381771e26047456a81952cf218fc3238a851f523d94084832d139a14a42c687cf0235065656a807309b2115437b8acd0dd63ea20bbc07315a61d843c6845502963e9c4ad88f912c2249c0508075158e007c22c803108ae03fc296873d0a1605dc5648ad50aba51dc297812b15961e1c2ed81950d8905de0a587450ec21d2c039845b003e1164018877f18aa442c3338acd025a18b431886ed043e3fbc522414b95a60f8ca4d411d8e8a1d2c039845b08aa00cc00f84590fd21dfc62a910b0cce2b345428109139a3fc452282512be9046ebb986ef148a3fc41e280bf07ea2ac40e38a9f0836423a03ac98f00e9028e96d9426814301cc26c8455099e1e643cb943d159e2b5c04ec7071b2d01d603984d908aa1164b2a87350a7e1504be486f70ef601d47d4809d2bc6028410f80ff0ec201cc22a85d308fa3e8a050c4d90dee007c01882970d7a098c3d18f812535027626c86f700e6) (q (ReplayFast.packedGroup 6 0x41ec7c1833115be100407f841e820b0224371809d00ea116c22c867f0c7e1aac8408b0d161e2a4c55387b307865dca06cc37f09b21bec1fd8e7a8143041403a4089813a01d404480a101b21ae4bcd8a5916021bb412340d98142022404e807501b21aac515831114b1040e26c84cf0e3601cc22a810902390366050808900ea00cc00f86bf049a0364af18103020b1414415410388aa01cc7b5845b08ae3fec155840f14250366044801f0066093405093b700e6116c22a845901b236447b5910b07ae3e3c15983cf1425036604480a1276e1afc06c801f0066093433f845b08b2115c08183230cce1e0c4f9910b0f5a1efc83f813d06aa0e0c5c082550cfa26345248a5d14ca290c38083c9155e5662081c08901424edc35f80d9003e00cc126867f00e6115422b92eb0e863d8c1108d570206408c3d687bf0fbe3d9c12a8a5d14ca28fc9a4839712b225dc40094870ffd040e044801f006609349758221076a1d0c050867f0f020a0c52e8a1314924d2418583cf12b628d486a88b1129e263206cc45b08ae206c7fd865c81430224039845b08aa115c08d8121199a03640508d8f0492578c33b9755100a199a050c09d011229641b880d903de5d8a044c07500e6135c22d84550a0a022405384bf01be028408188b320da20ac2db842f0fc23e9a081c08901ba01d406f84bf014e01cc22a8457199a03647ce8e8128ce3b7a050c08900ea12fc053850508b61164aeb813d106220cc1f697d1221616d434187e90611022604e817701120284081872900ea127403984d908aa133c73e8e191f56036c034871f1db20b9c274926e820701d403984cf0142141424e84d908b6115422b81031fda3fecb9288311056100c17080db1db1040e03a84cf2f36022426c845b08ae040c05f8613032a04141b0867d101a1c820cac0bf01b61e6403a850500e6136426b845b08aa133c018845706a20d5433e895312ae31fc811817f032a20cc2dd84492f75065603a979b0f32116c22c910b05b9041603a8505013a05dc1a3979b032a184c082822312520fe41018a1c8447100c225410580ea1aac039979b0a0a1154019801f10663cec1278225020a45bc17197b51ec9065603a84cf0a0a009c05f80e101ae55641e68832811301cc22a84571f320aa4044845500e63862044c0750a0a027424e807309ae1154034911910a62374a6094eb091213942a58089243e3eaa0bbc0750a0a0aa424e807309ae115422b8f9f1c3e01a40ca8e8302ee5304a75848909ca3edc2a5921f1f61065622a845700e63e7c03a849d01b63b84a8a93b282ef57f488c413d86460b3441940d980e611541b88fb2813b04f40bb84d90df6027426c81770dee091406c967900e6088c73d837f105a201422d878700ea0d4c1aa84550cb21ae4b1182fb0329088e04e81770475065638488ce81b3136437b878706b25e9473d80d9210d05de04e83230cbe01cc22a813d02ee1fbc62a83591b1e27ac321819508121afa04ec13d013a0a443f7822718aa5f54aeb409d84460c1c05f813d02ee02740c3807308aa115c1428f9d1d020d1ca8d80dd1dbd0d1e22a8457098201d2142c4d90dee01d400f80310c7e0d1c0958505106610041429136868f136437b8b8509b21bdc32180bf1066100416d433380d20c3e01c90e92dc90c1ea8b813c813b04f40bb822300ea01cc22a8459013a34bc78b8d3118aa586428284d90dee18fc26b845508b220ccb6283c4813b04f411184d909ae115422c809d0dee1bec1488833078a34ec2db409d8446151c09e87ef0fda027403a81cd017e28e452481072926263209ec07308aa04f47d44223827a0a741114177aed619fc03a817727ae0c1605391b0853b01d40398455003e00c409685051f52135c22a8459060614fc3f685ba844704f403984d908aa0c146978d311e32315414e8222860b115409e80731f52115422c829d026e1514181c4d90f021e1437b41379cb604da14ed49300e9088e14e86f6827b04f403a845508ae088c35c8231814e1302111c13d0cbe088c118807308aa36141ba423180e6136422a84cf0e360c02111c13d0dc6116c22a822302c6196c3c2822580ea01cc26b84550a0a12fc2db8fa31eca386413c8a2f144a16445104223827a1b8c03a807308aa0c0c11182310e52089462b8faa86071b8cbe3807509ae14144158833085e0c1420085bb053a029439a830302b90c1603980750a0a20ac419842f0f2e1b8cbe3845b08aa44dc2258351053a0bfc8368c5706031ca47d542ff89ae16dc39183c4853b01d4282807309ae115400f80310b76049420f833d1f4504f604e865f0066007cbb5813d053a578c18086bf052220ac419842f05fe3cec12742ff88aa01cc7c186e309ae0b9405f85bb05fe3eb2180c0750a0a20ac419842f21250bfe3e88a61017e069c4f242cd8f061a0c418429d8e520a7208dc07509b2135c22a802d02350a7632f813d044e01d403984d908aa133c2828f7f1f561c6c405868310363e943f48fa3088617e455c422780e611546c2413d80e6116c22a8459027a1ca41128d852215089603984d908aa133ca1e8d96827b5dac32f813d043e01cc26b84550062578c1128227052220cc20081830b763d147d6818f2f85089e03a83e9044d0896af1823b0d7e01d405383b50dc601cc26c8455099e08fc1c382251802) (ReplayFast.packedGroup 6 0x599a245c443055a44c2241c2ad08d112068a882fe88ff1134508447d9c06188470f4015808e005223bd36711a10b3603782cc881f103c430446983a20e6c0c6963688c356349c3445b951e3dda226c4ff089911662c182fe847f066c11f44578a0259b222ac2d5281511362c186df05fd10d636b82d719f510c616a94aa884b083caa4441f82a2393a20ec1511d490886056822087d70fac91b441b90165204477440f90fa227cb1b440989fe15e488b80ad060a1b7c0df8cd52795092636b82490a0650f2202c49d26f1100e221915887ff3014430425b84b61e844a5866287fb3b6425e8ef087f315e428082fe87c71b3415d83e287db4d9c48543eb85560ba43de886087cf04148a0422d801e08b21f1c7d100ae4b9423a851d0c2e441c46b43db83620f66079930b06050f5e27f943f222d0f4e2f894450bd50f3e0a8961e879b5244bb491ee87971b5445c43c982a23c7a1e3d0b924850f1642289690fa90f0e44f8e8f2a1639aa1ddd50b1f9d0ee627f943d20820bfa1d7c1a70dca413a1cbc7e721690e36221913087031f349d84173a02200240b9437d860e162a11ac5d90bce20c200fc01f04690dee00f92ac86ef007c3794375803e2fba1b9c01f192d0dc600f85a486df007c90d4149803e05221b1c01f17a90d3600f937e84c3007c1304139803e04e21a3c01f20f90d1600f904a8687007c248433d803e4b2a198c01f2d750c7e00f927e8623007c38c4309803e4412183c01f0f750c1600f93e08607007c9814301803e40c2120c01f04810bfe00f84e0806b007c01a42e385aa52e206ac01f217e035488e42dd80ea19ea166d42d24b905d61748174850b06e407d92c683b714dc322949082eb0e6c2ba81db253e218443e889f050a05d214ec5250b35099e163826685231b4417582ad27da15bc263800f23fd0a16007829e8507485c8f8426d8f920ec2133c4c72a6d095600f91d70a0602bc23a84730c7a16ac5e98c988493007c36b904b09ba494a123c6172485091636382a4847f1b442b7839b110a2de211dc7992bc108c69868e68844f15ec29894b2844b15e49e44221a1f614e40df91cd24d65bea0f7c1af239106563ee925482ef093412582190f121d7a0add0ff106104f618f8321106904de3c483810691048e7648f4082432d740fe81f903ea2caa08ec7852315046e85994e9220632ac8f090752d71044e2b7910c821f06fc9e380ad0afe0412084c03f08d1041600f80f300a64c140bf930b03e231fc09d814525360d1409241038226000c08740d980de13a4974800325a1029e25896d32019029600f81b50afe03cc9a8930b223a014c98185bb2712177c050cc7f2c8207c2044d2c50fee515a03ac01f04ce09b401a40738d5241e2019cc4f20f23142018c4f1095a1254b7b8492805b0dbcbcc4027815e0bf200fc08900e6115400f8027102e209406c8ac5157a0424baa97b3157e1c1c3408fb4804f02243ca807500e6136422a80270d6a1e9c35786f71b0a3ea40509022804f0224013838b103e5d5404487ab0e8a00c2013c01f00ea01cc26c84d708aa00b49548fa7004e029ca518abe803f10fc044807500e61154052881701b20424baa97b3003e36340828d94803f029422c80890f2a01cc22d910b18aa10fc081810901b21ddc3d784550066007c072905b1efe093c7f783ba821301cc04488170f2a01d426c8455099e1abc6c2871b18aa022a081c0d901121ebc039879500ea116c22a803308b2089c88581030d762f142308f7e820701cc04484d901b21be440b807508aa5d54bd981031f663edc082c3430212029cad84103811201cc40b97b32eaa036403a84550066007c082824d014e56c408481031f6a29643408a54820b022403988172f661ebc22a8d2108c23e143938f8281b302243bb87af0f2a01d432987dd08ee1bd43338460814b029419180890f2a1df4811807500e6136422a80d90d6a1abc37b8fa90143028418040d981ca0222052c0d9011201d408286b70ef2194cac280a4820b01d422a84570462009c039845506863e9a06cc08900ea01cc26c84550066007c35a86bb0dee093c7d48f652f6a048a052c43f00e611547bf83152e5d028626c84cf2e5500c6044879500ea01cc26c84d708aa00b49548fa71b0a029c1a187792045009e044879500e6136422d8455003e00b4013803108ae5d5466f867706ba201481187791f4e1bdc04ec72d1f51022604480a1047d02260508089013a11dc0528abf01b20c8c1928a93076e2a9a06cc09d014a0a4457c808900e61f9c26b8455099e3154341879b222e2c4457685c51b150296044879901490286050834d011102961138c548143022403a84d901421bec37b80d9020a046c05283052f71029605084d9011201cc37b80d9020a1bec21788210f2e1b8c03a84d708b6115400f802d004e00c422b979b0cee337c402836706ba0d5481183030b6e047419e829d1e2a04dc052815a8237028426c808900e61bdc06c81050df610bc410879700ea135c22d845508ae363408d979b0cee201481183030b6e3eb419e811daf7e44dc17f411b8112028406c84d90df610bc410809d08b611645878a9302360ed41ec83c3226e2774553908106060bfa08dc09d161a01cc04480a101b22a4c9a4895b122e22c41b98b0f0ec6208457c84d90dee041437d86e308aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21a4b0441998ade0664a0e940283530bac77e410b865a06a408549d185921cfa4e6c2c51efd2726b5e8f26938b0ac4a4c4127a536429409345b3aade0eac52044cb8b662182261c4c30996417a4e1d5b5297d270692a86f6937b575cb3f48ab892a53b445548d98096236225bc04f096d26e6246871a932b014425e84b1154643cc03b864b0a86143c4ca84d5092915960218a4e80030bb427786d1055e159482f8861000126d64d196ae93674e4405c43e7815a0f9a4d8d157203d26be3fd957092c70b3c4b185769357054478949118886244226ec1b90afe4f3c2dd87e909b90dbe1b7911c935307546ea436f8afe02c402c81b526160dba3cec4ed0aea06343ce44b7851e12da3cec79d2a41236631488d926d1056e5fa815a934f0d7c1ae808306110006000903692b7124ca1c895a928f113c4a3977e934b218406549a3906610bc415499f8a2a145c0c1499d8e523f3a4ccc4ed0f7505060dc83a924e64ee42098141179918c629c86308f7700e43dd499789f620021f3c1b128620f9a4cac0770a26143c6088034932705448ac4991855e261a4c7c083006926361d5957f025907be0d794d703dd26263a4971a8c63475ca48863d2376015c05681bf20ca49d431849878ad206942fc94a48e77018c8b24015913e084400a873b281122de3669503116d26160a6928292ff1af49c986c492f70d9cbb3497782a2322a4b8cc7f2831258e007900a92c313b4668495da5c604dc05543738a7614cc1b9495b875656424a7c4af0cda13ecaf587d2929b195c08e494b8fe210062008832928f21a457149458c961bda4a1c64f28a90ae615c945c90eb13bc992429d831e0a7443a9258859b0694a0a9053059924be05d8ce910a524ae674968092230544a1a48cf8c2e5c621eed17f07b9227626d88ce89b3204c83780b105fd0bde28182f709b11e96ab9889c8507063c141479b8ade1e92019c67f00650a162bd82848ed31da448840a999ca02a2331c7970cc504763cd811c90f31b7c43c40f98b0203e22e2c63b0b8924a6058978692430174bba48f18f2623c248fc0591735245e3c990249223054c78140a9838202a2487cbcb29d1241e2528a9a869b02c41a648ffabbe442211dc3690475155e5df824e84770d9417c823a81f303e42ab48fb84be1c723ebc3870fad15861ac8369053104662e681190ac1235e2e69436919f15f42bd94d50ded1c86b088720918f1b5c2af851523a923062c091ce917b0d4c3d548b9803654ca459c4a5252922c62118ffe91575b2c01a489da1fe2304837401f80d6007a44dc0451aa521e62c1956083bf077cb9e47818f3634aa390cd0d05f21c8221dc43b086e1c82331c78121110f561ea8bb3173e2e821e8c6630d461a645ff43bf90f231dc1e88cad077e32d243cc43f2e6a31da0acc0f300b205640964221ad2e088243bc2ab197508be312822e904f12949254175855a05d2412c39b1885207e0d0877690271f241d6480d82a23c42403c15100c65c0a400d0ff11820eb23f0c0810d251f7e02981b101811f661b3855f2add1f2e1548c468f8b1b5ca1e82ff285e300a3dfc1990f7b15bc88947bb80c6052a3d7c00f2416300a1e2c6d307891eb6ab6924d10fd1e960c781d109da17e43ce9540845f08bc4b3479d9112221c43e901321ed1e3639b89ac8f0f013435b452f8a5e0c5a3bec35508950b3629282cd233d1dde4b3891105391dcea4a8f7e8edf1de43d5476b85b61bfa3b3cbdd20ea5ae414a83570abd1d960ce96db1d410ebe37b87cd075d1d8e2bf8344859b504c2d0428389d201bc14140bd859a43f400192408137015405696bf017a026c1844761855a30523a1c32906460d7c1a896908e7b1d5cb9d80fb25a508be821822e8e77038c9dd473585b2548a064c03d01911c8e37b8b8d0b6d1c661a2857d180618ec3268ca68e2f05242b1470d92be4522080c6d32c55032613c80c914c604044314709893a4eb21dcc44d07710406080808e8e0f161c2c490b8850707441414703893e143237ec5f929c51bce16a833b23711bbe19583e48ddb030c07046e5852a00ca361c0f501e6162a35cc0f3036604b235bc0b101e600d2356c67b0d251aa634693b28d275c5c38f468b81624cbc17f46838bf255aa230c69d1f510d1e10c8059015e4524ad2824f068e045c08c84608cfb0164095967308c1199e16a96ee8cc72e4c34a8b968cc33a1c73e85251c9d197640586010be1196e1a8835d0532582a329c03f14b6119a322c36120f242c2318c37518e518b60cc8df68c4706940ce8f1e8c4306940ce8f2a89af086426b46138c9e300a2fac6430bd117b632184308bd31fdc65245e7a952177e29d93108bb70b5437e43cb8ae60f2a231c6230a46118a2e9c5792df1173600d946e88b31b6c22c45c58db2559a128c2512f2e2f3a2e1c07519bd16d628a855c8b670aa461245af8c2e42420b7c16f26c916ae2be82fe8b4b214ca88436f86de07c22ccc32d0352040a2cbc85b1082542a2c9d66b0ded159642a889f178d15863c485428a8f1b34676452f84e20c54a7980aa853f0a7c1068df9041514b62e1886a8a530e5407195f28a4f1b5c4a944e18b5e5aaa255d23710c62384255946a89bb58b49a844d990261c8226bc6dd0c29133e423948e898f15e427f91171d2112ae2a58224848700fc12144918c86) (q (ReplayFast.packedGroup 6 0x4c2c18181f107520dac3018a74950b13d42598bd694ef17f427a80b114ed256e5f987e4887313d402b88bf095a3254a5b89890f0a483c9ae96050c1606c421c8feb12b52a0e11d8a7a9503015c45f9021296d29fe1cd828294fb1b7c36e93c508f1274e8f9978109b6238c4e985f094f7016c25c8bc927b611ca1edc4ff07b529de2268a758afe02c466a9700920713cc2fe890294df08ec5e94a6d897e508a535c80b0c0220ba534d09501710616b3a818494cf18f41ff4a6598c227f251bc28f096e3e4c09f9612945313c425a8077145102963ef80a514e2037c0bf84f3129905fe07981b100a604140939475250e05fa51ac2c7169d281e5038860942f17f4a8784dc93cb12fc2834495921e1254165498580a242cc51a8634929b29c41ed492980b62bd2297c1a508860b14a88885b10b222b4895852e90eb13cc1a6481389e6285a3bec51d22bd1d3e17e8b58884b015c57a80ad117e13c425694b7006253b429a8149013e157a0bfc1b101e605fc40990ea86df57bc70d42f386de109480e40f789de0bcc07b82bd199d1adea18975c8c6b12b4a5b894d08e905861b5835902c10fde05883f70d6d16669d2886112750b2e32482cb0bd1154601e8984895f5adc25741058362041215cc4ef13c90a762b7829c832f065c15c43c3895a0f0a052ca71014914de27a8cdc88d3161ca594439992a24a2080c6cd02010ffe29b8c88820b02c40824177aaa205da1a3c74f068d08c6280823084ab017412a41198a2604621fbc13901050b2e324805d095a00c4a5b91ad0aaa19442a142b7a1721be2153c357052508b6325853d23d506064188439106505b60a192ec82170b2c94e885b10ae225c4388599161208b4021810a8283033452880df02da050451b81410da20fac0c08e2103b213c42598e290bfa141a0edc443057e0c5a0a0c57f03720fdc70391fd10c6439c1768d5f03721c040ae8f0713e258d424e81db02823d9425096011edd076e31a8f5e82db037c0b693c705520ffc0ed8a710e520adc7a941db85da4f1c15481bf054e09e461f91fd03b6127443388ad2e8a0c5c39b81eb03fe08143018b7a854f0bb49e382a90e02384c1538df687ff4f1c1548f311c0e21d4430887d113e11a47af8a71149905b60b683ff146e37aa1ffc3b71bee07441ff91b4876f05440ed416d9e623c1c70381d110ea0544073886d031221844328bfb0a3a025c43e912b1ee644940b6820722be0edcaa943f7a78e043c982930b0bfa39dc1fb9046830306e42a8818105520e54a86801b277118d6221819f164e2c8492b834988561df2153c44305fa29820edc03d00c609e493b418189de1b441798211054e032a0a0c1b92d1612e4972853100ae2f2431a935b03b647443f283a909aa06042fe8c7f06920502530c3b503a206345128d7713bd29569b6886094a32954528486f8502039c4374a5594aa037c3958e2b23fa218443e889f14ba3d440dc92af149d2976a8784831f19296e01f84a517b1296608784f313f929465288a558e563bc2528c0df0e563dd451b8e2a949f1ca47eb4a4d8e523dda524cf251ea63ea471684a5264d03360668e86892f12f407043c389e2125cb838017296d03361e180cd01c117a627884ad235a017401894b70c7a143c2af855786ce19e4a1c40cd9c8628ec06684f12d85033651d84bf148a190c1478f930bd20bb4ba284ef009e3a147448e7300de1b440ec82ad260e033472e820f06de155a522c7291d19290e301948c94831c0401382ed14d50f0e1e180e0947f12e4ad043c39c8628ec25f960105da1c04742901b0786218251dc72b1d1528e62fe8e76946f0ffc8fe4a3589725d1408d4a319b9a39f42508e84892b53a48998aa321e6478430584952d7128be73e84a51b9913e627c857905fd2536b87894c945b54d40c24a2b851e3e4a514d4ed0f0d289e3f78400944b5a8c6094a2185564a9226ac57f09a9275e2928f0682b306cc0ac44d5837216ea258d3f3121d12663958fbc892b12c40288a25092a28ec09f83550cf2275a24ac0770932125491d84d51441287605784fd143a5392512d4ed27323042511c0bf25ad0ad615a898694430d541b14a1f8aea37da318d5270c6121be01d886f01292876b6488ab20ae115a50dc39b1109286632b85430dc2144417f4a178b0a0bfa506c2e9141906a617481a894270bac77a4a119016254c38e84db091a487a507c5ef0be212348fd4a0d855a0e6c6354a0b8cda13ec90894390abd282627f9360940f227c89640a583724abc05249f5855a1b444fa498584f25c7c4c2809490bf217cb544a0585b252aa501ce4f0a4a3a1a4ffd0cb2abd27f62bf81b507b127ee1cd8b7293f33d6c3128f3293ef0e6c15d962693eb15d4a0749f3856a084491a9460856f07442a84015856e00524f8c1511e0d27b61b3954a93d714e4ad749e9987a45724f3c3ab0abe161c0bf49a99c5207644d449e58da22aaa4f1c1d10225136664a84d88f93016c8f59689128604b23e3c7c70f91136632589e2895f12bcb4e864128fe1b121d6c3ad0f8e13624f1d28f0d15253e0a88f1a8fa71b1c67641ef85a207ba2a4c4af0a9218d497280ad0fa6253c226811c87b716141ed47c98f920bfa4f0c04b25f9056619d815893bf2ee463649dd8b0a4fea4edd36710a654724ebc4b100ee12645d78aa293a7) (ReplayFast.packedGroup 6 0xf8203fc09d1c32027403f8e2c955f18948cf48d98c2e29ecaef407f80fe236404e8aaf1bd6381c5db8e26955f027470c809d1c5a236404e807f1c0e18a454087e31c550276557809c95774fcc55cc72d1f4d2abe03f88d9155e4fcc7bb95ad0fc63f5a557d3f300fe577c46c8aaf1e0e1f8c7914aafa7e601fcaef88d9155e467c559c72d1f952abe9f989030e29236603f8ab31c3201fc5598e2d00fe2acc6f5807f15662abc7038e270a4a2362557c0491c0e18a45578a8194f612ccba28a80955f2abc7154ab381be39f406f8e8d01be2acc55ac0df1c9d2ace02493f32bbe3a2c7358aaf84f6274a03fc07f155e2ac605986ec955f2abc04ed3f3013a3e9a557c07f27e62abc7eb8f25033a2514b1890cd0d2e48a2557c4b527e601fc556d6ed0e2b334439684ed1fa101fe556807f1c5a13e63d18e290c0257440c9c72d1c5501fe5568e27155a37341748e2d2a1e384c15d80ad1bd6030c221807f09f2285c38a8a611bed01fe0618e29032637dc39681b900fe38aa556caad01be3a32556d3f301be2aae3968e8a895f2aec90042a7a46619c415384ae8e43206c3904aa9902e1abc29b4aa78fce13d436b88170f564a5c686955a84db55cc13682fe954b02b41824aa18d9a0ba423e488387360fa21e1c66d0785133631a90b283270e6c2ba82bb09da039c0c990db099a220c00994e69503282c3a4921294f712cc5ee866d2562409c35e49d385860844b2690ab26ad26e69e29708933f396496048bd8dae13d4056927900ae50f425688bf296e45f434582211539208627a895714f5204627a880b0c02274a2a4c8bf095a4b943c28a810a861d742a447e384f643ba249c4f50cda12cc249871b2872491a3f0c4f50cda1f840aa47dd94b211fa349d3f301c110260df80530812037c3a1465980a6196430186931041196630186588fb302c42bf82fe8f8b10ec42946ad865634f20f8c1f1133d178e25a94ed15310f362f189b884cb1b5c27a943d217248e2110c4f50dae02b417f943d04425814b8980530d5a269cba788050d864f141e692e504ca01d4a1546ad8dae13d4a1e8221045a5c4c05682ff095a5c245ee85350b1620143ee929705f222f41344693815a269c27a87c48cb313d436b80ad05fe014ca1e81bf0af61d0c3ec86930ce61f8c1b985be84d31c8441642658e361c7c349880504d2099436180348bc318e436b84f5287a4854408974b06ba1ab22ecc4f50dae17642f082ff21864a5a2cac6d7207e103437b44078dae42cca7486730fde1bec37b840705aa58e49f2965b0cb1055e02686d7216653a425a83ab131a055c9198673067e0cec3f785950ded2a5e3f686030b762a5c9d84a9f80ae037c36b84f5015a0bfca1e8579153a5244a5b922518bd2a7628888009537300c3f686032b8a11ac2df495d8dae13d405682ff0b5a02fc9f148218982508a209c4f50dae265454a8051220612ecb6e8cab0eae485432294230a22208440c82ff27c60b6c1d9802112ba104a531c1211636298c5ba482f89ea180441789e501c120be9ce860110161dbc3f787e70dae0384405860109ea2e64ba78a590eb220c43d5835721ba466a3b7c4f50dae1c6c37b882f10561aac1c5876e86fb0df417f4a99a1660d0ca7444e189ea1b5c51f84e122ed1d9e65584bb0ece42ca54bc5bb0b7e51442888544928b12d4ae240898afe02c417f85df01112006a5789450a85028636b80b109ea0bfc2c4833d01e606c440080a08dcb12f4372443b89da404c47980cb0baa0b9c3fd9296814343ac21d80a08dcb1b5c05884f505fe15fcb6e84bb15260d441ae89cb241a1b946e04a95a20632ac325854295271b5c27a943d0d16440a545d15f0bfa13cc211881b0bd65d1454584ad219d29de0d28a6894335c3c50c4a63829a0814548447f8c0211fa52cc4f5084635dc40586012dda17bc2f885152f2a47ea4e2c9c5228d18566bb88ee87cf555c3f48cd6828b2e64070408380a606c406081050b12136c90285350a7a03cc05689a709ea1c941f391e90432569430a8075010620040a290ea948f014c0bf499f89ea27f2318c1d91576221ca714421815a13d429c81bf0fca18c49e5872482ff29640d8817f08411e8e17481d909da15a4065920910c110e6056970b0a9210e229fc06314c50fee0de80530182037cab180f3069e3034180839507de073c36e81252e6608744ea806107d30ba49c6912c83eb06f402980c101be558c06180f307d20414093858728ea5ccc3d1928705f2291c1f791852eca14fc10e878507ee4ac40fa95df07f507d61748c23194207d45e1447d89da15d4bdb938a87f711f470e41f189ea15fcb4a81f1133e29da1f4c1b101e60fec1f48125271e43aa531c27914c65dba377c6ef0495055e02681572a9a4a6c6b04a919672309c0ff8b7a94eb5cb4655477f897657122dec77f015a0c1436e85790b7a29d447749a1934e12b4ba245ff818602b4182871505620ba454685fe8e2b17f42bc84f50e2a268488f45ff8bfe457a546c0bf16912a2e8af974114712a262fe8a6c94eb35dc86e87ab2aad267e2fe9116881317f420447e589ea141453792e4850b15fc17f86dd07fe0a148a8407f89ea12cc505921100fe267cb0789e68b7b070ca8793210b790ea60e08bf30fca28e2181c4b3150a327a0f8c4f50afe06d4079911d203a))) (q (ReplayFast.packedGroup 6 0x1fc7d28f13002a13d436b87d91e8215d40b789451f31096e2b487c5280d01fe03f80b3002a10ec12d407f88b6005412d807f1a6a1b5c27a943d1c9e02b417f88c110223c6c2498f2304861eec78348c1893a129425094231e465cc478d47bb91825c6222dc01504b601fc031845b067a0674059808509ea1b5c0ae82470a82071c4b382ff0f7649924b3c06b139e260c08389be88b7005403f825b067a13d436b845b087602b417f87bb264e4d147a647bb8dae127425284a1284617dc3dd84931ea20a747e547bb9f720a747a5445b867a1b5c55297451cba1274993425b84b6005436b84f500fe116c79084ed0f765d2478f87d91e01116e12d807f007e005427a86d71e42393c27680ad05fe159c83081d910c62194470891b08b63c7c2fc85d50ff61c6c32f8b7f1e36124c79184cf894a460a22dc4cf00290f3e5f5904e84b701fc00a83cf08b61504031808509ea1b5c0ae90151f92054412d852513360bfa22dc07f079e018c00a84f50dae1f640ce92d910a6404c80880c30e6e4b5486c8f4e879f01fc031801509ea1b5c40c845b015a0bfc12dc6d702a2096c4b38493079e3f244368fd0879f00fc40395e7079d259e7dd88071f71206600a8acf099f257454b425b89ea1b5c267407f80fe005440c833d12ce02cc12d452197b6148415488d10b5e40fa40cc07f002a279c40c8f2114063c7a3e2c5f90f89280e2fc81d90ad21f14a0a481993ce011403f801509ea1b5c3ec8a031e024b4440c4a039bde5d246f349e780fe259e55a8dea8efb14942868593283d1686059882e8b2717dc257c49d2845091e0599745093a2e9c86681c50ef901fe00a807f067a091c21d80df1c4e37dc0e890af1a9d10ee19e825b818620ba123c015067a1b5c0618aa5105d01fe00a825b0b4201fc27a84af01661b5c87c819d10a6216482882471f923eec292919f1732185c2fb8592848f23cc80984f50dae091c5608b991f7101fe36b8e291c4e07642fc81a10ad210ec03f44af81be3a247438e85096a12ba2d0c25b002a13d436b87d90b42206471497491bed206600a84f50dae1f644a2873b9f765d247a545a1802a13d436b87d90b4237347148df70e6a05d470945a181be2514742425b802a01bc12d85a1158e01bc27a86d7202a43e47e488530e06467c8098fd10c2e406c4f286f705ce206494b45a180de2af403780df08b73a24501978b1d0d096e03784e9009213d436b80c30fb21cdc12d819d259d096e06184f50dae1f6439b936510c221f412d80ad01be0bfc6fb856702dd096e74490171cb9091e80985f709ea1b5c0ec939b08760b9c2b3929705fe02c4851909c80ff1494468890b12ce091c2d0401580fe3ea400a807f15721804b7695d1093a20447cc41b7a84258d200ac07f1e26005403f803b1f4a0f3c403849d2b8a3e8a03fc07f1e4a096c03f801500c606dc5668fd6836f096c0db807f002a02147468fd71492129499d8fcd142e116a12dc07f1e4a005404280c301c206dc03f8015010a096cb1a93272676211c7a98fcd2bb2285c5408fbe836f01fc792807f036e00522ffd25b1f7d06de01f81b72b8a3f4c4038fcc836f12741e78fd280ff06dc03f80150bfe2f8479145ff84b620442ff8f1a836f005456a81b7002a02140ae873b0b1a14942a089e7094a4cea4f3ce8b02a2068459480bf05622d3a39dc1b700fe005439d9001094a236c42896348e7700547458fcb02a214fc7ba950f142e3e348048f50836f01fc00a81b72676096e24e96ec836f005403f8acf0cfe06dc12d85ff89665bb212dc015010a057403f8fb902a25d1424e93810bfe285c7b741b78b821c040db41d7872a44b20dbc4a109d200fc0a896352432212442381d711a6404c46e846708ca406c5398b7f0c36096a03fc1b71e4206dc03f80150e763c7a0dbc01515aa06da436c4a5268906de00a807f13ce3f2429280850a823a240ae8151034221b45948f4f036e02fc51a8f8a899f5c4426749e780fe00544f3880717c23f2a4f3c01500fe1cec4f3906110c221f480b8f4c93cf00fc56b89e709420f3a4f3c4f50a0e17dc03180c31f7205443368155141648445259439004614540c3933913cd2b5e24e83ce95ab02cc5674acd894a499203fc01517c22b3403f8f2315ae3c6a03fc015159a1284274858d007e113c699807f1e412b3600a8be1159a2b547e84acd802a2b3456a8ad71f752b5601f8ad495af12ccae24ad5879e2b4e24e95c4959f02143764acd802a13a4250885f90be58d2565c627042d2b26250803f079d2586073818917f501fe0ec906121ae218443186270c36234c470846514e60f2c478401592c238644b08e2d12c201fc00a925b1c412b1e80a8e28802b258403f8e21002a5bb4562c49d102100564b0807f1c4200544b08dea802b01bc4b08015157b389c71485252f1500560378abd089e258471492d510c221f480b8df703720054703950f0c0613720b7c0e7031207440b74abd9b9a25864b08fa900fe258408a94671f31258603f8abd12c2496c78d4ac189da07642fc856918124e6a4b0c07f157a2b047df90f910b241444b08fb90a1a48ac24e96ed1f7525864b08fbb15122b0e3968fbc9583496c55ec07f01be393c55e8e871d0a3a345018aab00de5e2c7448abf897e5bb255ec0df1d1a13d439696c31d15027616384430fa2) (q (ReplayFast.packedGroup 6 0x143c28a906525563a347168fd3037e5e147e64073818a2ac403940c5800a12d4b7680730166001406186930e2902f69b4814d226901ce03980c501790416afd8e2b04f6381a062c015020a020415880c50812049c15882e90d9a07440a58be1289e3f2c430856f031e4db20a5c00509f2389a093cdf717c23d42062c44f0d9a0ba40628be11ea211f47e840c59bee11f47144081800a12ccb7680c3000a1f8436f84db02aa020403084b30cda1b8c00a830314162a140f58737030e06fc0de80bf0a121d243fc80ad0e02030c17482b107d228940628c17183a307c18e831105f221843c887b30eda308420c889f0ffe4d5c4bc821512390416082801507f60f6a082c015000a036402981b10182030c0f880f30dc605fc08281f52ac6049c5f08f75029a14fa06cc1b10966574418192110bba4f0a05ec6ed00e7037c00293f31555001e27697830229001606180050166001c03980bd01b220bc7df40d980de13a400a925b1f523d040e880d912763e8c43096e910fa227c0cb8f7e817b01cc00294671f323d2ca3d885b10a6210407582bd26ad02a624e974480e7001c002833d00e617fc7d44073818600540f880070b0a0cf400284f500e63e647dc941510b6210405486011016487c2f88147224e078c3a487570ff2459c89e40a983ae0d3a039c005018600540f880070b0a496c7d180a91efe1f441688f7f000a030c00a81f11f460694003833d016201cca8881cf10b646bc464839507c210fc23f40a9a3ba073c15e8072800f001c00280c302961cdc0c1936510c22154054953125b205d2054c0c30e6e4d944308855002a02a47d48fa51e82062c05e82a92d9d02a6a3d92d928c23d4c6a681a3055202a479b414b800e001427a8015018607c40b780b109ea05d4022814b0dae1484a1e82ff093a127c2b385890b0e508c2fb821b0b26059c6d483c71fa1086e7e48da32bd24a4c15482b682eb3ea47d284cb1f45052e03784e91fa6052c7e64007818605d439b8005000e060e39d8f98800f13a49b2886110aa57540038f4082eb005406181f1000a519c27a816f9f323eec2c98fb880e726cc9b281a510c24a447d1404b857a4d9c2d24005800a012c00a840902ea01cc00a816f03063ee47a58f8703a2063c1334183815a11340c186d717e2086c16996e10506218c470839b0b825c84a11849d2f010b4e27a80c30dae1c947a08d4908763cc4b8a80df1bed086e7a68f8903a25b840c6839b055a103a0c1cf531f9a29fc7c7417580e6001400a80c3067a044c7464073800a012c0618015022610240398fb91e9615bc0c781d105620ba4366845b01be3882039c015081202b437180c30fba558c06f8073023e3d92039c4e908a20b4c0e880731c4e481c7b8411380a602b427a81b101e616141a6881307b6037c06081830dba0fbc0929733043a0fda025c04b000901ce2b7811280973a1473e88112c962afc5184005809600140398015018605d47d48fa51f46029453881d90bf23d043ce8f7e82eb01cc00a80c302de09a40ba8f871f763ee43cd8f4a82eb030c39b801502de4d94430887d113e05d47c584831e9d05d6061873726ca2194895801502de02b427a85d50dae0bfc2b380df04361bf40ba8f4c84374d9443190e710c244a443484e91f123cdc6b88d6d1c2617e410d8115031e00fcb8a90d7231216742a68bea8bab3f347c786831ea509a602980df02fd05be538956301be3ddc7169463151d01ce00a80c3021e037c32c8fd31c5a3ea4a318f53007e31e413c8f772a1e05d47c7404b800a13d40618e891d0a3a3427681d90dae4d94432912b1236012c74385690bf2538c2ea8e730ff6343438d87ef0dee01cc134404b89ea342c00a8d07011239740ec936510c2234c44886d71cfa05d473981c10fee02a437b82a905aa185c735804b2e2a08446e6903b009a2782002c7c5000a1eec0b78fa50f463e8a3ddcfbb0f463ee20b7c7c5000a00540b7857180de13a47e4903320320e542b3856f260a3d3a0b7c06f09d200140ec92d510c205bc3dd87a31e9905be002801500a61b8c06181b101e6037c0b781f5148d0f2e4348114800b0054061810f000a3e647d28f4102ea047c7bf950f1ec9001600a93c70552030c087844f000a3eec5508f4a800b030c00a810f0e6e4f1c06f870100090b4e6fb92071e6100169b2886111a601bc15480052be23d3c82688831ee60b4c7c54005a6ca218c47090e710c2227c03784e9089e2a8480c93570796351c6fb8571000a1284a60943b1596435a3e2ce890f8a1e8c74347c59d123a1403792d510c213b400a80c303e239743ddc5752411164e2278592899717e4265452189ea1b5c29044cb834a01bc274845103b215a496a84cb1365164eb4088f32026306c3638ac0832306444b282792269116e52a944e88775354b8c426785d20ab41cd88a3081e032a12dc9f704cd05be03184a122864d9208ac44f23e9028653880530fbe0b5c05041138d9a0ac4174920923fe2184841401582262b5400a407f9f4e12cc7cc4015802a045419e807f1e823c4c08986d71cfa2a947d189ab264e164c5b7411580fe3e9478981131032201c7d14113802a05bc19e807f1e823c4c70c81d1022a010408992d11f46240c7cc411580fe045470c416f80fe386403f80df1cfa3e94789801503b205bc12d8fa282df) (ReplayFast.packedGroup 6 0x1252015c283096a13c4859854b26be3f542ad85551b72009c7bc80ff130a3eac77f86c705d227ca013c28309e201dc3c084b5216603fc02780270056192425b93f3027e052490680f71f56057c7e783530722467c30b828881ef0a0c27884b521d900ae0278283216603fc07b802b010600146d9877f0c6900ae0158149804e1cc2015c28329d212d427894ed009e01dc07f802b0c2259ec7fa835506c602aa015c283216612d427894ed009e01dc01a851701fe009c01540f7804e013c14194e9096a42cc03b84f101fe49c4002873101ee178c5f8802a811702c435b402ba9da1cc40a48eff1155009e027828329d212d403b84f101fe02cc0618701033a022c93882fd05f25af48ca834f004e02ac8f08ff50516178c7d387470f56290453c869b0055009e14184b501fe022c1a780b3033a0be4b5e92710e02013c27880c31f4a178c4b881d9004d0d3e25a8a3721650be6a7484b5216613c42ad82f9096e0a3cb098f9285f3030c38082fd009e01dc07b900d115601ac17689bb038e071416a85db27ba48ea07bc6d92cf63fd4b1780aa81171c0414180ff01ee36ccb5e808b130a1252013c02705da27ba162c2c516ce1a7c5a342c58d361a9c5a142959fae4cac7df42859f9e278c7aa4283850606740418295000a0a1407f80b30186125c16282d085a712ec9ce42d1838e001420986ec858b030c00284f501661b5c07f80b105fe161c54a80e0850b0a0c27a82c50dae1f6402082851e96074417482af098625b2162c2830106067414ad51b1f7d0a0e14a82830166030c1428f990e523efc24b8498852b3f04142c19d2a350a0e17490f910a6404c80d845d00e65af47e0408b800a022a13dd2231ee900b6016884312e61ecca0087d484cf0ed41cd826d1649090e2b38b951ac907d60fa884884830b1492f423b965222c45f141f5812e227c9a7810c83af439c438934080070bac9f680032b8d060e13c803d21ce224c9c1417f837e43ec29c849d0aa1055e0c481d51635052e30b94aa80270abc01c84eb0ad24a149448013106d020e04180b301860384041814b0dc6001425891030c2e055c02189c282af519c7b7414b82962ac4041414b800a1924041800509762ab2063c53508e5020e04180c7000a05fc06f814b03ae052c03180051ee245947b996eb02ad052e71387a3029638a20bfc00502fe060c0ebc03d04f22a3c20289d28307001405680c31ab61f94b86872d1ee905fe00280df015a030c67787e52e1a064a063c0831cd61b8c00280c3023e3a1425880e08107020c00280c70c92055eb76872d000a12b424e88111f79052e00296ed093a204465440c7800a19243d1872d1fa1020e002805d0dc6030c0418649018e052c25684bb02ae02b44d38ab3015a192427f805d0af2543c8eb84c7222e45a414285bd08f1055e002814b095a12740418e8709563a120a5c0c7010613fc28340c78c02020e002805d018619240a580c7284612b425d8aab015a558c0bf89a70106018c2108156818f00140a5864928462aac0bf8ab3000a017406184bb095a02b44d3849d0c9213d4a8791d70306031c11d8284818f030c39b80c683073eec79084e910bd031e06388610e5a227c43e8a5d1ea105fe00284bb02df19240c941578e6e3d344418f888297001432486031565049e1089367106a14a4a0440d98dae50f4345408183922daa00ac0632651001604080c301b20cf42d08073000a020406c81271f4e0cf47a086d70dc636246c28015018639f40bf80ad14e238642268bf11efe296414089970876110c14b882481b301cc00284fb1f4a036473e814b1f46266470c84b52e9a42ca0a5c0d9000a030cae284b501c103660398fa50102005406180df014a29c432c8f411efe1e6c7d1408180e6030c0408fa901c201cc55d8004810301cc7d48ab9002a001406f80d90101031605892ab0b0e162407984fb0dae50f402c933729aa50c437b87832ba501ce06280731561049e336812680e7001403984b52dd901ce0628ab1018a02cc00280150186013425a93f3216653a433980730296055c0b781eb0e6e54c40e589ad0ab2231a0b7c6d72e0a0eac5ee84fb00ee1e049f980b12556161ca18855f1fd61f9c1ab80ab0dee090414a4073800a01cc859854b096a031427d801501863f4cba4935f1ea607c47e640c580e6001427d8015018603140b7817f030602b4204844d03ae1b5c4a68a71287a2fc452c86d703ea085401f8281094a50ec4278847115a404c10d81d105d2513a10dcf3705d20ab4a0d4215876233bc6fb8e130876110c1cd8297020a310a0face2b1b5a3d447ab8f8d00c610ec0e8844305d20ab4afd81e391464e820ebc01502de01cc062818302fe001427d8e2d1fae00fc14084a5048650ec7bb88492ac60d3443e889f1f1e120c7a941838dda05fe06180df1d1a05d619e882e82df03140398015018605bc0ba817f0dae029453886590306018c01f81d703c60a0425282430ca631e44678f7283c73f447a8879b1f19075e01f8fcb099e3f220c1ce291bee384c3cd8e2682ff38b47e98fd7007e133a0bacdcd1d123a2c01f8a2f230505be00284fb002a12d406f8e8d1d12508c2fb814b1d0e18c47398157880e055a0a5c94500090316039800509665bb40624127a7f214da062c005096648442a581550042005c9f980151416)))) (q (q (ReplayFast.packedGroup 6 0x78c7a08df71e6e296c8fe81a708861ca47a8886110ce3d4c32188c5115a0b5ca5c821b0f9a0ab413886ee83c706c4006c2ed09de1b4400641b184f60044ab18191000a005405680c31eaa3e443cd8fd509e606c416b845907620bf450641b18322001413d80151eaa0044ab18f9103a20a14717806311063f6a008c27b01be06442c68541000a0054061815d036200447a08f011bee25d40a882ed0e9d00460d881d1002200241664011836213bc974801105e506c60c88005002a0a0c7938e2f26fa3d520c8c01504f616340d881e303221c0404181491ea6276406f8e2c8323163413d80150362078c32482cb01be01cc1ec81910e4e3d421ecc27b1e4e38bc4ec8f54852b1d5c2c182952f2217aa14ac5830f820bfa0f1c2d7255e193ca5581c88363192413d81b1013610d45f4927126e212746de8daf2072366a0d8c01504f6558c06f81e3052a069c041864908861ca47178fd903623d5214ac0831f22064479b41e384f6037cab18649002a16347c78fd71ea63364716844303630a040e88063027f0ba415681e280e73c947ed82951c59005613d88c3002a0f1c03980c3027e00147bf828305fa465422182ad0e52277c7d488b1255e2a3406f89ab1c3104fe00a827b118604fc324827b01860ba40d880830562037c17e815d151a1cb41e5cf2302a238aa0d8c2e90c9209ec06181b11e463e347eb82ad05ae10d493896dd05fa524c7158151169106c62c681b105960f2c3958f90879701bc1a7c72b1f8106c6174827b0e0210d406f81491f1e38b4347803b08860ab403182811096023a09fc64904f6230c00a83c70186037c957815d05d204fc7c78e2d0d1e3f5c2218b2105022c9c85d8b1c827f1924041872d101104463948fc0802b09ec46180ad018606c406f92af022209a440992050a3a04fc7c78e2d1fa6069c00a413f8c9209ec2c680830f4617a42b88fba80e71174039827b1186163406182fd04d215041e5834f01be13bc793815d1c5e0ba409f4269918621d413443cb8186117403982fd04f616342a082e9078e0f2c23085250e523c9a1e5cbbd01be02fc0ae8c7116b20ac434743c7834e0684785434f8186117413d88c3014a11742c6854104f60b5c06f80c300e60bf4174834f1c2637ac156852518e10d3e174827b01be057422e858d0a82030c03982fd00c604fc785834f1e4e1cac791434f84f60b5c32194b905f30ba422182ad274231b413893b4850b037c13dc00104f60a14168ca451d1d0a1600080831d1909ee00082f904f60cf472e80c3031e0384000833d1cba07442e08d0b1a0e001438084bb00a232ac142942322fa28042ec89ac84f7030c2c682f9000a125c0008d0b1a0e1b5c3768a9309765b748818cab05a2009c29a827a85f300041a78e8905f23a2c061939d097e038217cc72b05f10d3e17c8001069e2884735434f869e000473e83638c9228ea1a7c4ef2efe1b441e542f980023a3a084c6172172042428e846885e71b442cc42cdac36403c8da41918d920bb4277800d8322003400892e881970ba42c293c3260a073c1ca8a0701950ae62508466832307449d289a4827f05442928b5880df0ba480d886311c201bc27482ad08864e8435286a881d71414239400180022ac2063c4ad004f016c063974a800304fc0138001008a117403982af2512496c174885b10a63f04420901300ee42cc9cd80eb1faa0a842ad8555098a1b1c77f80cb03a23d52013c00108ba01cc01389c881d7083c07587871ea904feb5e8001804e04fc0008283016612ec8818cab0f0a064431c82851e4e34d479086d728462a4c1dc85d92e8a3c040e39528850b32ac29a8285051213d436b943d220618e4b6e84bd1b521d9c996828b900a5d3a144c4bb2dd90a166de8db90e625d447ea419183220a0e0028faa832306440418fd52dd61cb47ec419189763f6cb768fd282933c9c0418f24827f170401380c3027e0644041800509ea052425d91031956014425e96dd0dae508c31c851d287a5bf437281eb050634d478f8f0117a616c4a94428389ea50f465591032d3214d49e2827b8ece201491c4191804e3eac7938cab22661474b7e8fce8293009c7d48a75029104fe09f82af2efe218442a80272a221ca40a4cf251f5244cc7e6413faefe218444f887d10aa0bb40ec85c1004e030c1579511185204fcb6e8f131f461b4415082f3001e56747a0413f9e0e3d948998f708223134c26d83d881ef0b240c840e981660382015d1b32779009e05986ed050603fc85984b5004e00ac00293f3121e2a8c4ca94230a1e17f43b3402b81ee00aa053c19d249d00ae013828301fe00ac05380e9022204fc9118f64827f2614655875d0e96150a088cfa31b462612074c02701d20ae47b840e9a1f2215c46a887110ba214c227867f033a009c14190b30a96021423d81110a1a467c25488e711d204fc0748f771aba2b8c30d8627029103a6292844f09de4da430e862b1b6a052443586cf123a03a422941498ad615b4476413f850632342fb8c0b0599029e0158027014e04fc13d919f0d2e143209fc72b1f95029e07f8283027e029c7d1413f932a1252053c28329d21d6c01590b30a9613c403b8781096a03fc4f1935f0e563e9c7e88f51014e1252015c027050642cc2a584b509e203fc7bc82851f9e4d7c7ea855500563f645578fab152a) (q (ReplayFast.packedGroup 6 0x5c092411f8a3e148c42240cd83c2448a006c03b001903262c680850105030e0008eee817b00042218ed08107018c301850701be1cac39480cd0106029400083fc814b0004779408380023bcc037c7ed09a6134496b82a90e45018e71380dd002101562e587108023000477640078f521b12002c40d2b8500060648055000a020c05280070022543c7c88443058e030c17482fd000229847aa40018186001404182fd05d2018c71780a5000e0044a878f91088600047ea85790bfa13cc0dc89fd09aa2a2c0ae919116ad018e06f80a4800f001404180a5000e06fc0dc81c301be0522003c0050586020c0008fd509e60294056857905fe1b1c51c915f01be1f3428e8e2f000e0a0c29c91910a7d001e31486f126d10006002808309da01bc0008063014a03240df93c703b20aa48d2886110c6224446990e700aa001c00882792e3e00f40bf808f017a3eaa003c005010601bc05285c10186032408780551eaa076400080632a1e220c7c84001826601bc00380a5023e02940028083226600047174133814a037c052806f0b82001404180070186389c70c8e2f021e287c4a3406f814a032406f81b703a2000470c80a5019207440378001800e000406181410c9204ca037c06f036e03240d88a4303223dfa0e8c0c90362290c05280df00de00140418e2f03223e420dbc0a50192180c0d88a4308ba13720c8c443033e06420d8c0a500de001404180df00aa3d544b08e2e832307640a8919320c103260028083000e01547e740a5800a020c003800101860334747406f80aa00140418f2680ab1ca4002c0050192029403781910fda134451185ba800b00140c8806f01be032402a821f000e000406181411c5e45cc547400580de0324052895d153600120c8c603019303240378007023f037c71340c9814a01bc02a80070186021401e80c9000a13d436b8da32e2622f47e58fb92312128c72c40c980aa001c064811f076e3c7a08fc11f20c2219c45680c9014a01bc02a800714e23e2417680ca823f032402a80071f924e7424e8c3e8193001c7e740a580de015410f80070002030c7e681411fb6001406f8e2d0192001c7e680c300aa087c00081411fb60014040c4ad2b8901be0008e8d00aa001c00080c3019a3a1c747800509ea1b5c27087d91d1601bc73980812846127425684bb1d0a267c6e640818002397400380c31d0e17dc2fe8e890e6e1e72037c001000e3a1c06180cd1d1e001436b8d0b1a0e1fdc37b864b0c7246ec30186d70dee508c23585b680ab020408f806f0322001c02a80a51f9d064621a8004814b001c06f8e271b4e026c38091fd10c623840528fcb14b623f47d18fb926e20b2a052c00705ae190c05294ab1f11029600380c30e020bf416b94b90c865c4c06f8e2723fa218444f84ef00c60be4a0880a51e99015695780df05ae0154a8793c72a1a25740a48491026505267178f911e4e40247aa413381862942037c11f000e030c0378db31b6e3f347df84f102663f6c528813f896643b2099c4f100aa02b400288bf14ce52da037c11f01be04cc08f80071f9a543c0378f8e826738b423d811f000e04cc2798fd70c9200147ed8fcd28c647f4a8785790bfa06dc4308f8f1e4a227c1a694111ea504ce7e98fd7000e3f34324811f2a1e3e3c00280c31f523f6c5648f25021e4c1c7a9411f80023a340038001018603347438e8f0c260012089c7590e8e18ec6514081800239ac7bb8081022600444ae8a9a8227001c7b84081800a0046003800101863dc40a08f78801b0544086400784f6001c040800d01be38ba006c081000e00347ed827b00223de413c803d023e0ba44e98fc12bee185c45f8282801b09ec00680070102044c7aa80111ef236e46de80c3014a109481a8fc08227001c04080111ef209e4031818f03a2044c09f8f90822707440c7856f000e09ec006808100223de45388fdb05861b34174845a810309ec0068053015a030c00284f50102028406f86d72e2629c4a1e8113089a2fc452c821500c604cc23d89a7158a009a099c27b010216340068a71000a037cb8980c3014200440c888bd1a9235bc0998148832309ec040800d14e2001406f9713018602840088f4b1f0e04140a4c18f03a204fe221813e8227020413d800d000a037c06180a104410206002808304f600340088f771b66020406f84391c5a032681a8fbe810309ec06f80831c5a5bb4031808304f600146d980c3001a02b42268a831fae00447bb849d095a22940898fbf108e5ca47a9400d800e004413d858d050a00340418005010215240a48e2d1eee3efc031845109d20322040c27b001a001402b84f5050a0044056858d01861b5c54f9713287a0bfc14b8a9d296e52444d3932f2de21cdc0f58105078e0202006c285000e38bc7938151002214fc7bc4007801a001a065c27903b5001e008827b000e032c8fe8861113e542c7b281912e261cac7ba4191a3fa218444f950b00222932065c00701960a147168e190e561e8c71596eb1c51032e003827b01be386439597131c55001e36884ef0022113c00382851c0e1cacac483eb1c5615a47108e29002b12cc9ce400788ba030c38082fd0da20bb4277801104f647f40038861113e542c7b98f31002a02940658f76802b021422e858d13ae15044f8815d16b1004613d801503220044ab182850362) (ReplayFast.packedGroup 6 0x40cf81490dae028418080df017a109413d84390ae205442fc890c817b037c0008047065a02f40ab83c6817b0afc000832d0886052427a80ad0dae0bfc05085870b120c04a1e80df0a4a08bc08182ed042a0d3485c83ae814302fc0a484f5015a1b5c06f800101420c140db814b089a12f423f80bd07b906de0a4800101fe2a7a0a5c00101be052427a80bf014203fc05686d7060a0724957814b033e0cb413384a908a6039c22182bf073606da133c00101be052427a80bf014203fc05686d7060a0724957814b04430cb4023815784f20aca0a5c0ff015a109424b843502a206242218267234613fa050c0bf01be000407f814b01424abc30b928b02ae109424b827b086a06a60a8840282af07ac07f8157033e0cb45b8815d28fa26a20abc44d097a3e2c13c815129b60c4c8ac40a1829607ac05f81490dae037c00080ff207e5c64050815d084206a422684bd1f1605440ab41a983d6067c196873716e1052e05f8149000203fc4ae81c8817f5bc40a440bda68a0a7424e962481431b5c16c82d706964a2c37b40018142000406140a182920cf405680a100ae2bd454f8a7114b2074436b84f5287a317c37b8aa70c024f4a050c0a102921b5c0568bf1067a13d422c943d07fa13a40e88a71056e29641f78443017e13fa050c1490dae02b45f884f508b2026c1ed80a101be168414240a188423504179409b89ea1b5ca1e809b0875000600083fb017a0ff41ed85c10142037c110410fabf630dc1898c4a817b02f408784f50dae17040d484cf12ba1f6439a84cb03d6131c3d2818d029506a622e81a901be170432c8452835329c422e85c1010a0ba414882cd010a028422e818d03510ba62e080a103d629c427a86d727c64f1c23f84d3088607543908760852302142e08a7105220b3632c847e852302fc27a8a7101421e9404285c103d6052c0d4c65909a5052e0ea89fa821f170400083f7080a4f1c538810f037e0b5c06f84c303d612ac16684d5088606340ea827916ea31145b540bd80020fecb7883fd0bf2052405080bc829300041fd40bd89d255ac1f740018002108417480bd0a2e06a413c803f2a160aac450889302964ea205ec0bd0002145c06f82e90e020bf40a48435098e09e4155815105d630b4a7c8b4882931c0417e82eb055a110c6368c45234630b45a4827902a2104a05ec0bd055a0bac28b82e901be014c53880c1030e000438082fd0886052413c8420817b145c02980c1030e29c4000870105fa037c174843504f20bac15580bd0291000628b80df05d202b424887df278e29c4000864307de1be4ab9870105fa0bac1568c6b073613a2000c701017a000438082fd0b4a16f4258828107d2101c1488494896312c461645bd987a424a2d2cc6d09631cac15683e889234abc28b84b10b4a07242488a508b4b543c2f682e903520ff42d093450e56101a2d0c4a505e512c695785170352117446181b90a820bac38082fd09620ab41f744b198e20ff42928010876302b4057840e85f312842c14291855a0a441cd84e304da31aa0d4c0df03520a12174c0df050906a628b8701015a0ba453887df05fa06a48ca83dd09620ab4983839b05f231ac2798459076106a628b80df0e025c4c2d0872b03511686b8980530182026c9b8923f0c9e158458242e98e560ba20d4c2fd03510ba6174851701be1c0417e83db2e2606a614b95fb03523dd41558c2c85d3145c06f870105fa1cac0ae85a1135646541748b490c86281415683dc8b435c4c179451781be0a1428b950b20b222a417582a904f20c5c16c80bc8a2f0b5c21041738ade119c329817311a10ace28b82b28b33011c13c815126e600322c9cc8f2001160e0348652847b1b5c9f1823d0ded158e2ae85630e920d5c3d54571a45609ea2b5d22b01851566008840f07b6467c1fe42b3856654ea2a8d5471a3914fe1ff86dd0fb114a63348a088a431e145ef4113822658545f9864d063d0d261a4957c87f302bc1fc4185872a0612065d50b05d6416445480ca82070cb40cf8047057e09e40a88517020608a4439800b109a023a28bc151112a225c439884f2ca60024bb745098bf2405c0ea89b089ff09b45e840018002284a20ec001083913ee000876489f300047bd44ef80023462276c0011a4d13a60008eb289ab00046f244d380023ad2268c0011dd1133e0008ea68997000474e44c780023a82262c0011dd5130e0008ed6897b000475644b180023aba255c0011d7512a60008dd489330004758449780023aaa24ac0011d71120e0008eb688ff0004769447d80023a8a230c0011dc9116e0008d1a88a700046ef444d8002376221cc0011d7d10d60008ebc884b00046eb442180023b0a209c0011d3d103e0008e42880f000477b440580023aa21fec0011d490fee0008ef487ef000477c43ef80023b421f5c0011d9d0fa60008ed487bb000476643db80023b621ecc0011dc50f1e0008dda876f0004773434d8002378217cc0011db90bce0008ef085db00046f142e980023b7a166c0011d950b2e0008ec085870004762428580023772141c0011db509ee0008ec68437000468b42158002338a0f1c0011a51076e0008d2283b3000469241d18002347a0dbc3dd2459065eae392ff032d06c627589f483231944240417f8e9217341a080fc829330b462289de8283060c42b41338046))) (q (ReplayFast.packedGroup 6 0x419c9a6824b081a20aa07ac80b243e5c8c2f786af22de08d2078d15b004603c407a8143298e2f048e2817f0ebd11fe019911b29be05ba23cce2b0e5a113222cce2f08a71ca4226c0331c5910d636d829085af078485390ff13b900ce019822305ad0fc6157892e85ef405c6f54243834a4152019c1af00660cf42099685046f0cf427a86d70c025bb4405852701c21dbc06980af068a0fe43f785ef17e2072c1e6912728ee108c531403384460a1420980331c320d142b380af0dae01141748e271c5638a42fc81a505ee1df4a0a82430f9a37ac42b86f711aa185c3f184671c0e1274af28059046e51e41a196c885d35714153c49d04cf180c1334223835e088c25982a729c20382153c22307e206bc07082a71c3212ccb64866b0ce251e4b8280af082632342fb82e909e211340e785e520ee0bfc3ab86c727b2114c03181a5282a10d442c8df7225641440ee94e304161ea421f882d0f9a1fbc8278f8a88a7580c111444d87565c1405784f1227e4d1ca9a855f0e921454ae782ff1bee1b1c21a860300c510d6b668e2909d638ba1f8c01504450e5e25994e128f25d742f28515192244fa1a6ccd313810bdea0a885920a206948278167069a159c148c0af09ee0bfa111c2230c020a42174c36b06b20d941b487530f2a583455b864305250a461118603035e104c11180e105d238641488e2085d32bd44948a3f006600dcb03851d00c64ef442c90511a3a0ba471c429188a2088c20981af01c217dc3718319008a33c47148e2709ca0abc495918d034a15a4a538e2f10a6086c43585230a3e1b5c1a287cd0f621b4c12186f7119a190c4b7977b05b5088e20983f11c4206bc07080af02060a4425c8e19093a2fb421a86d7068a50fc19e82f717e25a1495c8617207e1bdc22686d704460d441cb8a08889b202c5548830886b13dc031850d1c5e37ac36884e7019a5b346fb43f1852212e470c849d08260fc4133c7ed04cd0fc671084b91c32127471381a5282a4ae471488530c2e15a42fc8d4b07e2059a056c4f5015a07c452193cf0a7e1372212c0ad17a64b920b7ce271c5a05bc7094413835e37320b7c1af02de37320d7c0db050905be0d78043076605bc70341af835e1f4416382850176216c42988590e52210480890511c5e096c6fb8221209e38a2063c281086a4efc42b90e7018e42bc04a40c788260fdc0578103080e1cac6dc8fc11b7a031c8c84413850210d421293bf10ae439c01c83f70a021294049806108ae035c0e7841288773c1c1b88f12886b0fdc06d84338e563a3a212c3f701a6163406d80dd0a0219fc0d293bf10ae439c3958fc10c024e7424e84ad012a101c0a69191219a0dc495c80cd0a3a3de430b86f313d2072c1a48b9116d607f45c5441385021efc3958f54880f1cac7d54405815e204cb7f845687ef0fdc1428461096a4e72201c341251d0fde042827a87d70cf427443e9a366462216ec80b12a60a6c38e84df0dba050c16e43c7807e232c90143b3808a00e470c43af8af213cc88b915f0a1e4d0a12cc6631065094601f84a119ea12248e3918908ca119c12c88f6849b0944126437d8826062424b4371894a56f21a5c27902a200ec160819d0aca216c42b889721ce21c4047859900161474115861729850cb696c91b320c50c4e3e68166860319ec38e42ed842a5ad481f42e9813637442829271249e382a153c2a7095a0b6630190b6854f12b4a3c8be9138e0b641538a3e85b300cc16bce2b0e5638ba03dc50f0abe5c3c2ab403389ee02bc04d86d7068a50f4019807b00fa12b44e3815517d219d4a3c9423052e145416b858b06fa1d149f186f705525d9c2af834306ae016c3d583a5038e02646e98e351bf6469c6f842d7895a51e428a84f7015e15f41b89705192501ee27b86d7287a0d1403d857d0af6494c677932c80f7026c6e684f700660d1416b96050dae5d3c3e191bd0b16146403d923f0dae026c81f93e30c8a1fbc40d919903961f241a583c11c2501ee1548033068a581427b86d71c5201ec16bca3f1252195c8de407bae9e1fec71385f92a22214c4798df71c421394ab840338dae13dc04d87630066005c03e807b01a22bd438f9079207e11e4154851d1b9a38a4161c9871c4d0ade71a89871c6100ce27b80af058603643278641056e0d744e5970519f20a5ca3c803285871d8c27b86d7287a0d141618479153a0b361618479015e0c2436b86f7207e0d142c4809b278a03ccad296b485871b5c37b903f01360174b5a42b781b211bc18442b3a9aa0b6a14ec225083657143f8848d18b90a4685b827b80020382133d62905525184ae0885709b623542d786f6845f06ec1d6422189ee16140f0865c84375444829904e842b4ec41a241c99c8211820dbc4f709e617e406141578ad255e20a5c4ad00fa017450e91ac829302140ae41038a02116205fc981076610cc06b40a183aa3cd204dc0db000302b400080df02921b5c27a943d05fe159c05f80a106021f642c485870206026c226821b1f1611fc1ee843b0bf2068486487db0eee12841f4861714f60faa081c14909ea02b436b82ff0142161c3ec800101fe200402b814909ea02b436b82ff0142161c2c4943d01be5244a5b80bd934e4cb204dc14909ea02b436b82ff0142161c2c4809b029213d436b80a10fb2037c00080bd08a6088416140bd8886) (q (ReplayFast.packedGroup 6 0x5440ae83db01d2030c05681eb0e6e13a42ba81891636443420781c303520fba056c4f50066054402487d90dae0294056840f033a547442b90e715a609ca056c1db2d16180c05640f181d203c40a380a509ea1cb4b6182f2828f030c27a80010dae103c3ec873725ee13a2078c0850b1a0fec04183fb097e1cac17940c9897e0322074c1472e8a12ec074840f01e2103c06f81b9028f051c1ed41b98af213cc1d882ff0dba17f4207911700ae5c344d0916907fe457c9e781c30c2a0f9c4774147848e103c06f8247081e17f407d82b728460a840dc81c314b2089440588ef2aae051c35781e9086e1c72150c033083a0a84a47884911a6128401f933f22bd0ade150847b08ba1304ba242a1848e103c06f80fb0bfa0a84ae8846085430bcc123829f881e000413bc72d0149091e13b80330bfa13cc4f28247050b0bcc39583fa848f0ff40ce82770066091c54480a9033a4ae4179861f0149091e36b833d048d09de059918e84e701140488061291e06742308155065a0bca121cb650d122d9a037c60300de141a115c5b90fea16fa0f2c7590e8e15120dbc601018506be2228839030b053ca83416f91ca129a0b6c5f7036e141a09fc27b014903ee07080f187f603b63948001014902e62528039277a06943434033850a05bc07d8185082604fc07681a5055e02e4429885b03ca00cc0d794d903660b7c4db80f104361b9c375816d2b02383c02183f282db104c0c2813f01da069415780b910a60794a6c80f1043603ec0d7803305be06cc2fc8bab0dce352c375872d0a0a216c0b680432a0505b67ba94e11c0903c60c28413034a0abc05c885b01e2090c70540fb830a104c09f80ed034a0abc05c88592256216c420889710a603ec0f280f1006606bc67e8cff1c6e05b42fc821b0eda05bca6c81b305be38345d58043249e08442828e3f174a595c71d845329c23864711851f08be352c11587b10da60c2c18a827704e60a7c3a040ed81da05be07d816e81db03b415b424381e200cc71b8413008655141b78e1881db37dc1da818501e23544209862d055e00cc2fc81d5231a261c121885b10a621642bb876d10824044895800f064203b4b1b820b07460c349aa82a119fe0f120c9c5f9231a214c42c901122564dea09fc0fb08260abc0c98ded027e216c9d1413f882603ec0c98ded0082113409f8e19057a3824324872d1c610af60f2872d2a060bdc71841938826113409f8e1901f6064c15e83691bea0ecc9278de886d311340c98369082604fc70c82af03ca01048f6885b10a60e9c6a58ca908e611c402e861707e71ca4a6e8e0e8327064c6f543b38c921cb46f8419388260abc8f6885b0082113409f8e1901e2064c1b78e0b0c9211e21b7c0f103ca1cb4a818e3505ef185c25c8470832711343668413055e47b4429813f1c3203c46a58e210786064a09fc0fb08260abc019813f1c6637cc292816c830b03ec713413f81f6389c6f58413055e47b442c90511a86127409f80f1245657c407894e106dd04fe6f5841301f60abc07893a310b241443968e31245638d207dc0fb1bd604fc0f2841a827f13dc05781e5258a09b40d7803305c2104c226813f055e03c4b428df70172216c42988411192404430186cd030a3e2c6768e112ba21cb470a41858736122c51e96270f9a472c97d413f81f6104c15784f703ca03c4019813f1c6e38fc6f982eb0da206149ad8e19089e51844f988531c1a564c02c83f31bf90616019813f05ee38fa09fc0fb082606143948df526b60ecc944872903ca13dc07d8df506d206149ad8e1908260ecc22c8e0f00b20fcc6ff80f11c72214c676813f1c491166adb8412830b1ca43968e3c81f711642098041055e13dc0f280f10066180cae2849d033a02ec42d885710b2232446a912b08fe386444d90911c5238b46798cef0c52187c8d38e071c5637dc8ad8a430afe1f647328e130dbe1f343f4844307c20f943af810701f6061223fc0331c5a13dc3019177032511e63968e3487e70fcc4fe44538972016c239416f806605ba20dc60328bd0e9e078836f8e5238e21b4c6c91c5d0bde3958e3a83cb114c0f242bd834a018a145c3a702f9079671781e5050a02bc27a828b089a0af4b8684b90c92168c93c86dd058633bc1ff42c386b20da4149960c857b0af43968cf8857b104c0f2828b0a720abc07882bd2d0a02e442990111c520bdc6fb42bd83ca0a2c14280af09ea33cc29f42b781e238a2145c0f11c52104c28e82af058507961428413055e14740788e1903ca05b4a20873f093a187c15b94e12be2261c1b741e59c32104c28e81e4846b313484988328463581414591bc83cb571424e926682db03c40198e37130e38ca078c1af1b9a113415e828508f24e7425c8e19093a510428e84b301e2576c2fe857922be079485393a703c206ec0b641e581e211e49ce84b91c321274a20851d035e05fe8af93010fe20712078c479273a12e470c849d28821134aea885b11923fa430b896508fe03c43948e070a3a4c043e6953f1bee00cc0d780f50916385a07ac57909e617f488b84b3050e23bc112841b01a6079c0f282e1190e1acc6ce823081e311fc6fb8479273a12e470c849d2882147422695d51fd2185c4298965096613cc01981af1c4e15bc677816f19e6388470395790c020cec02c8e2f101603c448f812d01ea) (ReplayFast.packedGroup 6 0x414405287cd0dee1bec11e864d05aa022c3d581cb013102960288001081e06948278d7507d6030a051c0510002004423080e100a2000420781a50dae19fc25a8b990bee4ae430b86f70f9a2a9c0b38ad10ace4aaa04bc05100ae19fc13d828900a2440c31c8019195614d4b6e86d7045a1d9c91c880509dd015e1fd802980a2000420786e30e02015c0148097027e0fdc65596dd0236147416582b5076d025e3808063010a03ea014c0570022118427880570e0219fc0288001081e1b8c00c813f07ee01342f190b300ee53a425a8a290052025c1b39233018601ac0c984e8812f00640268051000219e43ac97651fd6157c055891f2a9d020eb85846080af01440008461231e163401984b50105014602b805100320044052935b0159015e05280ad00ae13d402880112d860f6c052805101c2004400c81bf01be03b401983fb081207c406184e9012e118418180ac812f15d400c844f240e1394210956325f60fba029c04d0145014600c8051081e0ec42c680a50e520fec13b82f300a61084ab1864907de09a427486830fba030a029c0190e520fec06f803303b60744029803d04f2025cb268899111e1f4482c83ef2a7a06f4173882107b6481c9c08461093a5bb418140978c2e18a45e483da80a302cc02880a507b60b2404b82f3017a14744c380c301c212ecb76872907f502f600c805b195652dc0e48032812f006422996eb0a3a025a028c2af00a20294056c72d05e501460d280450176215c46a90e710b6232444b80b300a20b84056803301f61a4c05283ef08c253bc3e8844307ca56ac15c84210656534a056c051034a011405d885920a212fc05283ef0e5253241fd96ed018501460d28045017602f425f80ad10a6029427486cd2d9a138c39483fb27e611846a58050817b215c46a90e710b6225c02280b3003200cc07d8693014a1184a7795ab291e0ae4901842104e2053430b851d2ab902b605980e10032069402280bb10b611742c680a52a8a1084a6c81590a3a161404bc987018501262b385690ade0bfc0588482808f298c0908a910402080c59a40198032004404b803300920b4c0234049812e00cc06f840f0092011c00c83db07fa1564381861f07ee0292024c04905e5025e02482f307fa011c4368151007613cc1ed86010a0e1274256846100d202444248855277e0a7a024c047009212fc27985c100a306dc283404987fa011c279803301f60124b868507093a4d141ed40498c02011e0288097008e0f6c1fe80c308c2113c02485250ad21394b9f840f0002029406f803308ee480a028c097018615a41fe804707b601442b585f903425cfc40f890b122a103c808888d0002037c80b80a5006613a446c94ff0179014600c801100a2015e0a383fa80a3030c02383fd0002103c02081ab07b60fc41fd404781860064008804700a203ec08d84c500ae103c000872909a1015e23e80fb195614748634051808e074402b803308c2014400c84cc80af15a404280ad095a0ff402b850909d20304070801900021522060c4ad00ba2fa4a5b80a50a3a507c20783e3017b230c1f740ad808e118204bc0190021011e023851d09ca114400c80110ad20ff40d085f9218e103c00080a507da166a02bc5f72845011e1fe8cab006600ec03484e5003200440ae85f902a2011c17980f10122015c424884710aa23749df94c1081e1a343449491168241cc5b14057995600cc048884910aa4efc207850525c9011e2b484e508a212e451f92e5014a012c207401981d202b40d484f500ae0f0cb868649097213842fb83fd00320744061846103b6030421080a508a213942128cab008e103c019819d059e4f7c034815114d2216c42981cf0e6e2104093408189da078c3af401987fa06a405680572e1a12e4074801901620ec48ed8473033a16c43c6405787fa03a402b83b10162030c97c84e880af02b417980bd2206020407080ad220600cc07481a900ae52444d383fd012e147427a845b076e14fc43d8498812f00ec28e84f52312212404b80e703b621ec29f84e881cf00ec28e84f503c614fc7648482817b02b405e80e7195600cc07580ad0102015c20783fd08c203c49d640eb815a02f407580e7815a06a4060c4f503a229ba05ec0bd010202b40d484f50a0e12ec235846f134e030426d86dd0b6e4c8407381db0321039e0d480c10dba02f405684f50a0e11ac26d85b701d24f2c0c386df0d8e020407e80ad035213d428384bb006611bc24e80e90fe2056c0e1871722f6083c1fe8461014a13a41f7803b08a201a4073839b057620fa0e1c0e9015a089c1fe80c308c2029427483ef007613942ba839b057622148b188e310fe5304873902c81fb4c8483980e50ac61fc428d94851171030605681a909ea141c25d808108de269c23580bd287a1f6493c857b0afa31cc14b80c10ef219543d5860f06ae0d5407e898e818303a405681a909ea141c25d8033018216b4419843f07fa030c4c984e8818302b40d484f50a0e12ec019846f08d6185c07485bf26421fc43058a5f09f6103c060837d055209f41fe80c329b613a205ec081035213d405686d7287a49e42bd857d2b8a12ec0e1846f0179070e60181a883730a5c1e840818352020405641a981f602b425d808507f6163404140f189460bca056c3fd01e202b407d41478e520292056c0f10066))))) (q (q (q (ReplayFast.packedGroup 6 0x36bc6d683b52ada3d4406180dd0066004c7ec834527c608542c382b2824f00841578e8a801f00047e580211d16069427b80dd0c02003c11082371ea23f5cb76856f0592049c09f814704e205120a3c0012dda18040e780d312da284401d805905b90516000880b0be217bc26d895f0e3634341e6867b20f2398c1a3970e827f000400796ed093a08847a8880b0c023f2c0108e8b01ba00cc9df885721ce13dc3df91c7039e283c7de41278002003cb76849d00423a2c06e8fcb034a08dc7eb82c904423d4430080331eea0a5c08282df21361efc0fd8c36801f3f645278fd9027e000406e8127273a12740a282710c023f2c0108e8b00664efc42d884109ee0abc815800b001e499401d80cd08aa3d449f68f8c828b3f2c0108e8b00664efc42b90e710b62104888800b262904fe7ec8fcb00423a2c0d2924f1ee9049e0008fcb00423a2c06e8033277e215c87381a50c2e1ca47eb939d093a4ae47d384ad0c9e3ef408291c68243036c745411b80020fe42ef96a681fb1b7418040fb86ae4bd2078c011102a1f042d540ed80721542075c0010a06255a074c0690911039e00081dd1cd103867428fbb007234fa06fc0df168a1a645b240df8d021a345a140c981922d143448b4681931a343518b68818700042c4843481831a0434a8b68816300e46bc40a5814a1fb451c40a5800214042fe8579222e0fe405281e10116429cadf90ff18c635fc01181430fe6101422b89c7260202ae1a48bb11065029600081870a0217f42bc911707f2021401d81c50fee4c0428e9745093a02949e880cf01565bcc51386ff08d602c405e9629080d02f672e841f10dd02c674596291f4d02ae00080110a020d441aa85d32cf63712052c00100221fdc2808579222e31ec37f894b2de62ec41a885d280d7493c7ec403b807602b4791806b0e5a3c92035c011007602b479183310e563c9a01dc00101b6393c06e80331e3e06949ce849d00763c1c93680691e3612b4259843b1e4500ee000939d093a036c72780dd00663c7c9df885311ba02942598f1b00760204055808a8077000406e8033273a02943248f1301b6393c78f93bf10ae439c2598f1b291e053c24e91c704ea09fc46a803908ca147c29181a52572113c429901110b6210469b8f01007615bc792806b0c36276c9599626815f193c3208296815b5d1400085fd0af2036c72780dd0066127425c84b31e263c6c931893d1e0e212446f91c704e2001404093a7015759847934005aa5a4ae486686170a3a4c048af80050389029600080291e463c7c0108e4f034a127404293bf10ae439c0528f1309824aec23d8f25018e0cf401d40a59e4612b48d58f1a80ff2b0c7df403b800203740198021074a4e7411b80a500763a1c7e7872b1f9619242598fa32cc63ee201dc001093a03740199345007639f41b18e8e807712749a2815100764ef49d6885703ae147491f840700fd029600080dd0066008478f8e4f1e023c9c01c93bd0ade215c42e90e7014a3c8c8d580c6814b12cc5bc8f1a812f025c73e40a39cfa3d944d5909a812f3d944d58c8a8117000430093a681072cdc5af81fd16b50206110800080ef57ec59d406b85921a3a031cb49061a2d3202bc0110002161451981e10a0217f488f8305274e254418886dd1ad208bc1d74053888e4402028c7f114710126000802981ba00ca013c0dd0001008606d80008033262caba948e802302bc000c04900520084028802714da17dc27a86d7287a00644948001081e07441ed805309d202c40f882ff0022159c2c3858902ce42e41c0405380a200042078019004224a41ed80450052009c25f8a6d0bee0134a3d9747295a21640a680e300de44ac82880112a8234741f7851d18ca5bba013c3fb00520214029806300920144000840f1256009a029c021019200a2024c029004212fc9ce80c2804f0144010801912520f6a010c021004e0bcc24f804900a2000420780530022030ca58856909ca06942fc885d02ce045495c87cd0d8e4122029c021004e0bcc24f80510002103ca5882af261e05d41fd4049804e0144000840f054e009c028800100de103a013c02707b600648998028804f0a141ed8027005309ec028402780a2006411684f50dae50f4010847b0002103c88184bb195648e431c851d0a6a17844028027010226440ec402180520bcc230805100921b5c249815500424aaa024c46100ae00a417980fb010612cc9ce808500c60bf403594e90cd619c4259801900ee2554028939d21665c142788c95191a17dc000840f034a505442d8859108244ac024820f043a28ac14784b7105220744118053029a52e437b820905521b1c0e793530879012685983ab00ee014400c804d09e2000420789d500920c4c37b406ba9d219c403b90b3003201340288001081e011464685f7125218fc32197671ac21e1c54c93bd10a62164808912b09d206dc035937a810701442598c8d0bee006449486e3050604fc03b8051003224a4371813f009a000420781a507b24654297924f07ba17b421c405788c201440008603028900a602b80290032020c1ed405780a2015c000840f05d200a601483fb012e0f6c0288001081e022c21086250fc5026630b82a91165022e00884f500a21b5ca1e867f0002103c00c80a3093a168427c942303a200cc99b85f7034a01dc88a92d910b2) (q (ReplayFast.packedGroup 6 0x5c34082d1030066018e1408028803714ac20f80291c82253a003c00101b604fc00080632206001c2d885a718a611c41a282df09720a5c09040078002440c0ae8063030e041c0e681c7076a1654082867f097219245e483c3058611c416f801b002e00dc52b81df02261b14360800710521e9c4118bbb0cde150ca21875d2109044e28e815d006609c409b816712720b7c0938e8d1d0e3a24742841f09ca15a422886cd022623aa093d6e510ae042c089c87121ce2d2c5aa808f26122852085c3c902a2261c7904105a20604140858296820b018c0e6859522060414072811307ea092c090c02900ef24e40ae803300ee00cc396852a8227073441480e51046104416f810b8a0a46b2082c121024e11b40ac40638242180c083910300661474082806300b61d0c5e48a7d0f321e542b08ff70225018e08286d70c06440c019815d021612e432482df1272018c36280dd10522eec411841719d5018e031816780de0e3c40e88fb0525018e36b893905be1af4389866f05260e1c0ae80630066470c1e481a5083d042e08286d70a0a440c0ae8603006646b416f8939052e03746758e53189e20a45dd8823082d0416000851d0c06041c88182910a2214148d6847500b6057440094af0a861e243bd81670d1e05d414b8c4f1eea394c0828f2d1d36042c5918b2f1e8e2cb20bad10308ea016c0b3868f02ba46b435e86c505be24e43378293070e105c6758b1e82cf11d402d91ad2206059c35e86c505be24e43378293070e105c675944a82cf0a5c0accc4f0051051e17680008183030412141459fee00a2083c601020d050e1a882992aa104fe02d81278a0a11d2090c50508e1041e040910300665c340938c53292247ac14b815d020e071c1d2802900760a040908b1d171e2eec5c34107802202048af930106620714206840b127200a401d8281167630bc0838c32824f046c256970d08da034e000801109ee202c16e80d101a617c42f784db02865ec2090c1b90051046e85b8000822734446e180ed1b8d04167ef8e9b130e3f9206ecb83174a023458f40898002034c135828a80df098c35890f480d7069c2c682810cfe021422183b500d61274517927108ea0a5c02d81cd171501ae000872b1d1e08540d38281010a110c81f82370e1e1bd43f3806b00de14144118695197d01be33f8c4b0d2a416c663406b998a141465e40578e5a013e3958fda805300040908001009e00a47ba82c10086003c0358fd122363d440c580bb10b601bc02b8fd680df000400880291eea0b04021804f001e01ac7e8911b1ea2062c05d885b108236bc6d6811b06623e3495a8fd880d7000406e8029020a01ac7ec8a4f000201ac7ec804f00523dd400784f71b5e36b40448f510316493a035c001009e00a47ba82c10086003c27b8daf1b5a01ac7eb80891ea2062c05d885b10a6225c80887af25e501ae02780291eea0b04021800f016e216c02bd5030c2e473447f404f800200a47ba82c101663c8c02782df01ba0a5c082815d07962cea027c01100523dd4160800f033a013c7a891a71fa20cc4035404f800200a47ba800f0ec601aa014c0010022003c27b8daf1b5a00a40278fd7258602247d38f5128f6216c42988412022015c7c6956d28223f441988fd880af004416a8112809f00a402b804f1011015e00082c9001e13dca0b94611ea229947d3404f80020044366804f0052016400784f71b5e36b4429901100ae3e340e0833b00de3d44a6c857f21c23352037c001002217044c69011001e13dc6d78dad2b3a33b40718fbd025a180c03e937706e5015e000800f09ee0ed4ab689fd1ea1013e0008011059200a400784f71b5e36b47e8857907f2446c7a8941710b623243948fd90dbe1b7466a83a926023e343e6838c805302cc0278fd100523f5c1648f232746215c4388041001e1ca47ec802700ae00cc7a88ec90a3a05fa014c001001e15e41a280a50051013e791804f25f23d42027c001001e13dc6d78dad0fb2013c28e81271fae4ebc7d382af2882127403741279012004400082c9009e147400784f71b5e36b429f8fa715a65102027c001001e13dc2bf8f23033a049c00d8017009e017401983cb1f4e113c96c885310b244ac09f8fd70e523f640ef8a431f1a0eb422191f8827f000400784f70fb21b1c92487631f1a3f6422194ff09d614b41034127801e15fc0938fd70c064eaa093c0011e46049c7d385c1001e1b8c01380330796598c7de813f093a5714a72413f833a4b6442b887121ce02cc95c9265012a185c0048271224a0cac5218f38824f000406e8473296e0514019400f8002004427b8daf1b5a3f2c0108e8b001e3f440938fd70592261ca88851d10a604fc0a38f23234e5cfc7a88fa723be017417f94b70d8e352c7de4147827e00847458fcb024e3f5c164951110b244ac4299011001e3f444c3851d0bf215a40f78f8d29b2016419d937b1ea105163848fbc827f00847458f7500863f2c0938fd705925444429885b001e3f444c3851d0d9a540c6a5861711fe530c7de41278002003c7e88fcb00423a2c0d281272a22086c42d87cd112e04fc7ba8043249e3f6410a861727520374082413f827e3e340108e8b001e3f447e581a5024e086c3e689870a3a0b5491f93e31f4e24ac7ec413f800200847458fcb024e54444299011001e3f440d2821b0f9a) (ReplayFast.packedGroup 6 0x12b408c9709032214749e28fcd01da3f4c0eb8056846300e47e68fbf07d24ef2117c72d00df00ac014406d80621592015c027006601bc01c802b277a216c44b80070c82192430b806d2d5a009c019806f007200ac9de8853000e190432484b91eee1ca43668f792dd604dc7b98d4b1edd08b601d8f20802300443e34001800200441cb422785220002112c29d000102fe05f800084430b5c000421d87f2000207ac0f50001052e0a580008433004429041038022040c00040cd819a000210ac0110529065e0cb800084130044136420388ae00020f8c0110b6507be008871683bf077c00041eb80220dca0f4d51f0001079ea63800083c7092400041e18e3200020eec7630001076e00883b880eb004403a40d581aa00020ecc2550001075e1bd800083a300441bb41c98022317a0e1c01106e906fe0088cd4837b28cc00041b980225d4a04fc011013d04e60088138836f0d1400041ab80220d0a0d4d3a700010686b598000832b5b240004191aa0a00020bfc011066105f6a7a800082f70a1c0004177abf200020bad30d0001059ea3c800082b74c4c00041599ac600020a2c26f000101c603880008287004418f413fa27e000209bd4e10001049e0088308824b00441834121a7a2000208cc011273d044e4af8000820b3fe400040d781ae0002068c0d1000101e603c800081cb140c00040df80220bfa06dc2f5000100d60088034819f078400040c183ce0002053c0cf000101f627e800080f713dc000407780fa0002037c02b0042001c32080270066185c037803d1d1a5bac744856900ee3a1422884e5116d01de00086411d1a24948b0406f80421924735402b80560084743800109720b62015c0070c8200ac037935b1f9901be01580070c8219247bb8027000e190434780330072185c13c82c12a1100c642d8e5710ad00ae32484b9004e00cc0038617005600c4ae280378792322c7b840318c92009c019917910b600e4003861726b6540c7b8402b8e5200ac9ad8fce8057009c01980070c2e1ca4324919119163de200dd7d508960d448a840078002006c01480db000e10cc0008037003600a40039103006613dc03780770056029c23a847100b63c6c01d807b0061029e8818033000e006c014803700de12b41a7402b80ee440c0198007003600a401b806f007203fc0a880a7093a12b404a802b1f71029e881815d003600a400391ad08e20a5cb878b43167e0b14342947f168a00c433b4077803600a48e6872b0002440c0198007003600a401b806f1f823c9c0a5834b1ef101be01c80690946471c264884910aa4ef47e791cd1e4e0abc0ce830e806f041400dc00101b6001c881803309ee12e43248bc908e2005c01b805b0a3a01dc06b96eb22ee43b4a5e85f72e1e51e44bf87a70f522eec414882300361b04138829313da073c037841f1d0e3a14727806929f501be31181cf00de1bfc15480a680df073c060401b839e01bc00d40c1814e0aa4a218e78814f02ec08590948037057428e803300361bfc15480c1021629dc7e78f1f014e3dc2060ce6b083e3a3c13c82eb167901de00084b909ee43b40008bc900b612e42388649000e440cb8796eb00ee3fb41359479024e51fc1ab82930d8901de36086bd04be1ea4149401b80222862003c021000e5c3403b80df0226030400d80e500520b7c083cc390d2a30ea072c0110002006c03b8007284612b4b86805d18a6039408c80291fee1e642e180750cf61b74386970e8037037c03b8007284612b4010970d020e440c01982972f2e30f42b085f300ba314c09084d7024a04dc00d86df278904de1ae8142824b000414b84d7284613dc148871f0e36144417a87d702860962090c001284613dc84581210eaa1b7441982910b5208c411a92c92e1d030600080df00ee001ca1184ad00425c3488184f70552049414b8c3d0ac2017406096e304c60932060c011052e017432d8c532f2e17cc2b08c3d00660304126825f04c203ac38f85130dba2482060c25d04321f5c9f88805278a006e00d80c100510496003970d00ee508c256802101be0494b718144824b0aa4b688938821f147407640e5800200444408c5300ee001c27b91d70a62039441995d70b521202072d1cd00ba037c01080e50fe22a1c79c40e58022000462985311102017406f80770042001c27b97a110560ffc402821902ee0bc412740df8042051c008800109ee085418386d712be0d14a1f903f05521fbc6018077000e508c256849d00425c340839103006601746299543153a1444118815b032a1b0c166956700ea0184067914902fa09c43eb8187061e01ae0148e8700d639ca03bc001000e508c25680212e1a039403b82150fce205c82d8537028e5b8cb5840778002041c0039423095a5c342b180e50f2a0084881803309ee01dc8e6805b23d614f482e95132de60d441aa8353071629f4148823101e650c42c48125068e05e40d9817b05ca3d841df8f8b1c02399c0878c350b8e303a03bd1030066001cb868021284612b400d80e5026e417406f824b00ed037e003970d026e4174a11846d220600cc01084ad0036057407282df049e5b8c06f8028826f440c01980072e1a0084a1184ad0036039462982df00ef0a5c0ae893900ee2d2c59d963f16a5049e00084ad298648cca3c40fd885610bc07e96108243098c3eb4113800e))) (q (ReplayFast.packedGroup 6 0x1fa052c0811d1e569c063409f90da393c01f858d1cba15bc48f851d08ca48bca0688d111b600248088851299607ec831406b804e00cc0148281000e008473e800f007e0534b99906b012a2124469900108ce3a3430b845522ea01aa03fc5f90042009c019858d000e39f40078029050201e44368e4f00fe016401f8d071a164d2c28e809f0b1253643968e8d29aa01ac8ba872b02561be474781131e75027e72e891f03aa0534445407f8b1a160428885190b0e3a2448f8e5d0bf205340c781d5111501e600380211cfa009c0198e6b04f24e0474680791d0a40bc2c188490c2e227c735950b028e3a3a03cc021000e39ac03b807f00f205547478089800e008473e86d12a16229c9ce8e8909d6045203cce7d00f239aa03fc021000e39f473584b300f3350401440758bfa01dc03c90cf014e0482039c52b083e0b244b589aa80df12cc014400f894a003a00fc01f025501b69df885920a2214c05c83cf1a95018e808877109ca33b467384850c0e1edc478405d8ee201a427294c1090a21ac302857311e1016e0e0805080af06cc0444043896604da000c13f09660654135800109b628b201ed73720c500c601880211d0900c6024803100f6426c24e90ec8063001c01e909b093a09e404280430582001c9df80311f32117c076939d2be100f60428f9b2bde426a01bc6dd0a5100ae0ba85ee800f008401580270066018cafd8037000e185c02d807300ae0254424889100ba39ac746803d2c99017602d806f0042018c0138033006e01747358e85208a3a3a02ec0070c72009c01580370042016c039803300c657ec02b8095108e23cc04f807b0dae5d3c3fd81b7287e192c31c8d071d0a3a2406c91bb09ca39743dc957080af016c04f806f0042018c0138033006e00ac003807b083e39ac6838d0b1d0a3a24960904509ca211c74788f300fe18e402b80d90dae5d3c3dc89af1cb9016e04f802100c600dc013803300b6107c03d80070056018c0ac84ad02ce0654305809f2e0a016c03a80a500de009c01995fb00da479402e406d806e009c019802100c6027c02d8e4f1cd600f474484ad02ce5c140ac802b2bf6001c30b807b00da3a1c1558cb90a123a3c06c8e5c80eb1e1490782192665016e256816707560654003805b035601d4bb340a5895a059c013815d20ea5c2204fc021006e001c03d807f014a056425681670aaa341c04f40a580fe01bc01080270066018c01b80071cd6341c6858e85208a0724747407f806e008412b806e80e700cc74584a31d09018e03780070c9e00dc0108256806f00ac013803300c600da036c0070c9618e403d91bb0432074430185b680af001c327807b021e040a01bc02b005200dc0158027000e01ec02b872d00fe11ac3c2853100da009c019802b000e185c6d98db71e4a25dc7bb81d9029601ca036c15d006602bc31c806d02a25a6c69c814280db18e432780b30c2e2cfc25180a500da068426c8d9b028502962bc81b9014901fe0138057006e00cc05980070c2e01fc32780c90fee492498080d300db54b40368f071ee64be4798406d80720b0403640d393e254b4160856510b6225c61540c98c064eac3f6963a80ff015c3968027006600e4295807f055e3c3c7c780bb0886216c42b8859115a439c89583172356081c1738fbf039e04fa03fc0570e5a009c01b80070c061fc42db857d0af6185c03f86510c7a36cc6db875e80ff00cc7bb89771e4901760158027000e017414b8989168e157425686a1167d0176015800700ba52dc0f782332dc6032202bc0370056009c01990fb2e1614e424e805722be52a40c3807e80af015c01b90fb093a14e401380330072001c03d80d3029a02544248855048252fc0b096930206106c7c741038a7218e4325818081a7015c01b85392e1643ec02d800700f644ecb4f80d30c72192c0818119030346ec93a81428233016c003807b06d60d641b2874d0ea21e543cb97d5128607b4132812b0046035c2828180820743ec3fb850513d5034e01b805b0a7244ec015802721f61274b858033083654bc03fc2af061e01a403f4057806e14e4b85805b000e043c02b81ef2ca208e4a444057806e001c03d970b0206037c306805700b600ac2fe821501a61b82087c00700f65c2c08180df0c1a015c29c802b13124c84980855c820715e42da40578a7243ec003807b03a214142db4037800e01ec02b864f021e0564256819502ce00dc02d9709032214d404f855f12f606aa01bc0570206001c32780270066185c01b41038232009c019806f034a043c0038057015e193c059807b1ab6040c4f8815d163a071c06c872b1ef1040e003864f1ab6056431c802700665c244dc851d020603b47b94119800e185c877410f805600a400380570c9e009c0198039021e46244248855277a3dc401380330072043c8c488491122001c30b81d6821f3ee408c805b000e015c3278027006600e430b93bd10ae3dbc1608183093a4e74239810f1f75046600380570c9e009c0198617023208bc78d80270066001c327861712ee3dba117c039016601a48c484a31092215444893bd045e0674348830e845f3c240ebc2c11855046600380570c9e00ac30b90ef1ee9015e02b822f004e00cc00386170a56322c0378231095a059c6d98f7700ba18d202bc02b0052016c11780270066001c118807702b2) (q (ReplayFast.packedGroup 6 0x63c00a8e8d01261b3446f844f1a0a13943dc89191a964d2c24392310a9a234429183a3042e119a080c1e71016282426d81808197141403c8e6b0092001c73e80851d0e02949a28e4f00fe3a14034803f017a212404982710122053419d802f0d561abc12588d7081a100205ec07f1d0a01e47358049000e39f40428e87014a4d14727833b00b20ed4017867f007e0054746844f1a12341444f88d308ce1194313861b0a3a147c35c8e5d05621b342b7818f274a05a493e84e507460e7c7478e89023e2474b76880b115e25644bc892d066a1e7c4018213195e1abc658407f810a3a1c017801500fe3a32052c0851d0e00bc02480151d1a001c73e84a10149027e1aa91a88113112403c8e6b066e0054746872d00521ea41c940798092027c00a8e8d000e39f4314827905f20292013c72d005100560038e7d010a00547358049004e00a40078d40804f00547358049000e39f40138e8f010a3a1ca8588a121ce01e48178e8480f312cc0444015802a021474385ed005d009e00a80270cce39aa013c1b7000e39f40428e87043e0aac1088049120e00a40a58e85094201e200ac0071cfa02147438d071a1639cc00a8e6b057e0b6c0138e8f27c640fc3e6861702ba3a240d3904f1226225c65d82790091009e00a8e6b042239cc15f80071cfa542c4508893205200a40658026802b39cc0428e87000e005472785410cc206b40e68443047605440244015810a3a1c01780bd1d1e0bac3688e73010a3a1c0d382ad000e39f42278643002a3a2427581b10f72294cb2e81151cba221c3e688a701e6453c37b93f5039e136cb3240158202005474241019d1e39cc15680851d0e01ec11f8e5d0c02033205ec0851d0e39cc0d3821f000e39f46838d0b036e1b5c2b3809f0cfe009c021915b0c8600fc74293d509421f341e385230a3e02f42fc8e890b020d3205ec2ad000e39f40428e871a123414b8e859d0202242c48a8d4b14363a240408e5c813f02140178e86810b001c73e8d070c060214257809f1d1a078c0ee817f017a00a472e8e891ce61eb40f08e6a813f001c73e860300920214257803f00f6341c68593811cd60ac439680290086456c74286cd013e185c3238467126e46ec46d87cd01be21442db86df291e039420f409f810a001c73e8603009212bc9c08e6b0dc6062473982e1033e09c4158807b1b96068404f818d13fa39720d0c19f04e202140038e7d0092180c25793811cd606247398443056201ec1258dcb0656027c4fe8e5d06160a8a04fc0491ce6110c3968029083e052404f8b4c833f012404280071cfa180c25793811cd6062473984430e5a00a40218e8500d205ec8ad82b10dc600fc03d8d071a160be404986eb0c2e212442788c511a622b423283170a3a0b9c871818707ca0f8419582e10736092c9fb8e5d051a077c07340bd809206247358279010a180c0038e7d1a0e078c0ee94230fee05fc0148e5d2efa4f8c7448625017a0aa42df94db0382393a0c4c0851a0e342c0c48e8d0fee22740db4189810a01243018d071a161cb436680292846010c8ad849d1d0a01a40c4819f1c9e4adc423822b0376397467682251d11067e0e0895b0b7d06260038e7d009200fc301807b1a0e342c28e846511b62144a47841f038207aa042ce8f010a06247478049000e39f43f8813709663a148b08e8d05c639ac603902e83133a3c1bc872b00523a3c1688049026e12cc7428069093a06240038e7d007e180c6838d0b0c861fb4b349253113a16ec36882eb0a3a177c0c38e4f083e07d495b41899ce601240658e6a817b067c3018c8d009200a428e8d071a1602f42ef82270b52089c646804900520a040038e7d094a341c685889d0dee1bec73586170f9502f60038e7d094a397472781890179067e0ee8e8f0c063234042c72b0051017e042805e8337021414c404d810a0a5a019c04d00650646931825080db0694036402d877a00b2072c0e5037d060627983d281fb0d8407e4173834a086a0b5c19b04b50586aef89f882bb45c40db415589e608520a5c4db0925050e07287a4826f01ec876412181b64c7a060c0c112a1046627985f0804f009c111411389e6445a087c0e52879040e03b937681b305646cf407d80ee01f424d40d3800e3612063c0071b0d02e60038d88815f05646cd40a7800e3eaa04fc0270066107c0038e7d013e2124a4780a59d0a01fe03b807e813f393c739819f087e001c73e80270066107c0ae803f00f6234c04f8017004a018403b80a714624d1423380911d0e185c4268c5b2256112ca7f8207085210bc631912116621724744409f91a610fc0038e7d0dc6009c019803f00f601fc5188e8508ce523c30b884d2256081c0e780d72f5e0dfc1c3825280ff05548b0406b9ce63a341638e5d05c227141cd908d174100be00380211cfa1634013803300f600a4007828110da01e4727806b005e038c0798e5d031e01fc73981cb088608241cd8bd10b7a2e2203fc18f0ade21b47278281007e341468483b500fe185c233865302e6234446d901110a2532c83181d302a607ec032872d281a5c744b48523289101fe62c825680d7163400380211cfa009c019800f00f200a44368e4f00d601fc0c381a702d650da03fc58d000e008473e80270066003c03c802910da393c035803f013e1cb474680a51d121cac74781b70dae) (ReplayFast.packedGroup 6 0x12407e96e510b62324023860322be01245d585b90b7e15ec3e68071174600bc21197a91f16157c5d44071840a07f458f807116d900be5d183e5005e04ba023c51d008e180c05f807b04122e8407e80070ee612bca2040478a3a008400a80bf00fa010405f807b04122e8400380470e523d0a00dc07b041202fc0108033000e0d641aa8353003615e451c801522be049428e80e505f601f4b418ba100ea2e7203ed44100f3127409b407585d6011ea4b8f8480370d4c1aa835906ae01ec10480bf0066001c02480fb00ea011c1bf838b0c0604cc09480d70a7614cc91981eb2afa006c08195c501be5df42d4867f00f22c7c1ea80bd175501e603c8b3303ee2d4203cc1f304023062023c07506a60d541ac8357017e012403c8bcf066e0ce4023828117062cec0ff8c30808f01e419c8385066e0d641aa835706a62f3c03a80fb008202fc01080070092011c28295c9013d01e603a80fb06a60d541ac807b006604cc09480d70a7614cc17d915101be168c023407581f60d4c1ab807b041203fc02080bf000e01240a68739226e0e0c1c883c11f1e3e2c03a807904f20c5463a831b190501e661d8a15185d01d614085930142303a038c13b2ead01060208071013601e202dc029094a032a020c041055e00cc00380710c06290c024811b093a099c02d80750bea078c6468f6d1e923e8413c818b066501d6301811b093a099c024803900e2290c01980070fee3ed47a293d503c2062c30b8f75028202ea02dc6030236127413380710fee0abc003807500b6185c9ea840680eb012414086030236127413380711486029c1338049007200cc003817f03c23cbc7b4818b01760c3c42980092022567202dc0490c06046c24e826700e2290c15780070306215c2b2818b1e8101063808033000e01ec03887f7008201243018a4302365e8424e82670e5601d402d945f0382177c29981eb24a61d543058633136a01f4b794075800e01c404d8e451e2e493c2fa8f0480830abc020819d0176216c42b88591082439c895902b001601240a8808f256e127408d85f7062a0832038c7ed000e00cc01080dd0bfa08742bc817f2e8a4c0451c8113023a177c03a81c500e2022c03f820281bb0084019807b0fda180c06e882b134603c49f181e105b503763f681270042001c06e814480fb0d5c2af807d2ef9037630197a10066078444e822702721b6c06e41458ed60b6c3bc848e82735e8444e96f30b6d049e010803300f61fb403a87950c0604dc3d487a70d6a1abc35d86f70ed6334c67b85c509b64a3c2ef85130b762efc0e292e7028a573c98c80d6824304e439c411f82a208b208ec033000e1e542fe93011472177c5d881a9038903761a9838b2489027e73080dc80eb01ec01981e30c061fb4bd0802113464f34415844b01e2027c10e94a91472179c03a8203038904568a8822681a708b4ac08f2681a31f349ea40ad84e20534ab240358c2e51c2019c035037a0454024811b0042001c06980151a92062c01980710052049c1b8832d1ab60164b4d40338066045408d849d004200540698035037a35240c592b90c2e15e449e8849009212cc6cc966324c6471c0568b171ab500d6019811502360d443a5811f0f5612cc35a93ff000e0084024849d0eba0c8c08e85452cd200d4125812105c100d605f835106be5d5c193832900be0b7c01a969b01a22f9208ed6c10239047e0198115004201241a8811b093a0d6c08f844b02430ca41928bf906a20d7cbab832301a636a400a8d49055e07542ba910d2882514c69a411f80660454010804906a20d7cbab811b093a0c8c41987f10fda0b8405f80d3002a35bc6d9896b08864e046418b4d0ed231d208ac603006700840248115006617dc0698da3002a03b40cc8da9037a3522019c11b022a00840198187093a005486680d2822b0d44024835f2eae00840198187000e5b7c1918329022a04ac02c811f024212cc0698d5b002a0dc401441218236001c0108049023e0d441ae811506be5d5c19496df064604ac00b835b0eba01ec2828167032a5c1483b85d701ae089c38982fa823f04541a8835f2eae0ca4b6f83230256016408ec0d31ab636649318014822b3514069403386520c8c1af8351000e5b7c0198021009234d41a8835f06520c8cb6f803302be034c6a28015033a5a6c5944033825204b4bab803281fb008400a40eb81fa10b40f440cb89463e6205fc021017d011602284a1238e534c15c40c9843a17f400381550dc21fc402d81e5260102fe15780148023004405f4005800a005205ec1fb02a22dc450a8b7c8157010c01440a5a38e3efa044c2c92232215c87391c71f81021695f862080ff17f400380c90fda02aa017c42307125d5a00ac0151d1a00bc8b0406b819e2772017c0851d0e00bc0218e8500f239cc22181a7002a3a34366948b1d1202040e5806a80f30214743802f000e39f4024803f00f239ac00a8e8d1a0e02949a28e4f067601fc7428069017a2124049809104e2053496487291d1e0454044915b1d12008c06892e7123e03ac08e829a811301e47358049000e39f40428e87014a4d14727807f1d0a01a401f80bd1092024c1388091029a02240178d071d1e048408a8e892dda18040658100822b021474380791cd601240038e7d014a4d14727803f00fe3a1403480bd109202440a692c91cba)))) (q (q (ReplayFast.packedGroup 6 0x3dfc7d287ef0bda025c009809f8c2e4f54053408b800e18047d48f7f0bda046c24e80a280230024008804300cb1ca40534011800a012401e82c9007202dc42b90e70116001c01083df088a110443880090cfe027c18a818500220194047408b8092001c4d5406580d2019c6c088b502dd00f601080071cf900260108015007a0024006c005000e3e8a004c005009200e40148281007a11042218445000e00841ef93bd10b6215c42090e710e2027c01380c713563ea47898f7f011e1fbc005800900ca449400688af055e40ac3ba832f014e022c3f1409fa27234b2042c7cf29a100f601480210092110c042841f0079022e30b93d4807b022c252803f20c62124469809f268a00f42338e4b1c92185c218409f800a2244140803f1cea027c3958e94813f00143f796ef27aa0aa416a8617275239b2045c005094a107c2c98e93268a3952042c00500921294010800701160214039832c81170124221803f011607fc41e90628117129494c832d2572185c0a889f108623c2a03ec7eb0f1501e601986010ab6203a03ac0051f9d018e031810480df0d841a9819a80c70b9c05f831680bb113c46e80390942598c02e9202808f4efc42b88d501da00e428f926300da0ae2020c02105c10046049809500d22032002c063004201bc00881870092010400a92d9065a215c01490e72c0604dca47849d1f7e025484d82c904e23dbc03a8f87038206ec02380051f7501d6024806f007e00840088187002a4b6442b90e700c60cb40148137093a0244030800b291e580c0208fbf10b244ac42d884100f6110c10381cf01ae0b9c9ac406380de00840248011030e005496c885711aa214c808885b108200fc03d804100f206d40e082af00c600a414084a520020c3c7a98f8f00c2065a031c021009200540378041002201e40e082af00fa14740da818725b2215c873885311ba216c4648151029a1634b018137093a4ae430b80751ea63efc6d88f8f014a01a4931844304e2018c7bb94711fa60cacaff930080eb580c0088079038206d40378021030e005496c8853202201d47a58f87011655b47dd408b826e1274010804900de4e04b018f6f002a00440c392b90c2e01040e0872901ea3f0203ac02100920054008818700de04dc24e92b90c3601e40e082af00fa1dc430b867f036a4b6442c912b10a623740a8814f02a6180c01f844f0b1a01a44c5813d04e209d403a854f19ea122432f879112921afc4968933126a24c43d488f9124622ec4be87330bf6106422087fd0416112c66494cf200632ca03ac77111ba01242c684e500ba01d4a02407980de00840248011030e005496c885711aa214c46e8151089e01042c6852b023e34cc164900100fa00a4b018137129e127427292b900ba5014313861b00e901be003806f004239f2037c00700823ea402480390022001c8bc885310ae4044438806f038206ec7a08f13202e3b247d2851d0fe24c02037c049000e45e403c8f7f002201bc0da88530592061c7a08f99026e12749cb830b2b6501e63969603005101be0038f130092001c0378f9900f24eb2037c0071efe01248bc8859225624442fb872d00de046a03fc48500eb1b2c47840718cd60652017c18b02e10046008802f0c0601ec00887d90afe00cc00385b927ce07949a18a430e7900be52180d4803b3f043948fbe8023008400a80210022001c00e8e45009202fc01c96e510ae21c40178011000e02fc0268051234e3c4a028c0071e8101360038fa4805f001c024915f0a3a048c01d401d817e03f400e915f0a3a02a4a20401d80820044024801d045a3f4cb31872d0e523eec01480431fa9007602080bf28c2215c46a885311ba012401f844f0b1a00bc8008029003a011c03496630942480c09e90910d9a0172023cf1b234e3d2a00ec043003900be79291a71ea500763948f55234e3c9a008c0210022005200dc36b06b25d5a008c0210082004416f805905c20cec05f801b28c2214c00e802f005212cc028898d02cd00bea30885721ce012483184a5029a510428e9524803b113c010804100220b7c1708007009200bc00e977d2b8900be02080c9005e3f6c7a996491fa500be3948f551f82151c7ea401da2b600bc00e810f1a9a02bc3e98daa803b456c02c8bf3067600cc03d895b008e01340e19525003a18dc090824e809b00cc29d85a30229011e019807b03d616fa017c0330af217f408983a88037012401c80410042004417082df0066001c7d480b91e821b34a5f872910a6029c00d8f991c8233b403a80288037001c0208fa90086009a008c0bf009200bc00d960300520a045c180110099006e0108015005e012402080bf2dca216c01c801b000e011c7cc8fbf2a8a3dbc03c8070808f00bc02480bf2dca215c8738069008e01e4b8f4047809200e40178041017e5b9442b90e7231200a4429801b0066001c0238fa901723d047b286cd0e5233b405380759f4a456c1d4404780925b944298039136e01a409e885711aa237407f858d0942480c98d80710a3a3cc48af80631ee500be00d80bf009200bc01f804701fa062c7a584a124c63cc4038c9ff28c1011e01780bf0042001c0089603008d004603d80770022006c19d87f10829011e024804102c657ec0268c3902c2062c737402f800e3d04010818b0029006e00d80212a5e005200dc01b017e) (q (ReplayFast.packedGroup 6 0x3dfc4e681cb0ee61ab446b4013800e0014004803900063e8c6d28da10942498cb318f711e3e4a0442d88571192439c46a91ab2b56523c9018467005209c413a827f029a053c28e86170ee217b4a388f89055e0cac0d18d3d073a0f92001c0051f9a002407e8003003a1284034926d089e00e4a3694b104e209d413f885310ae237409e90e711aa523c0c8920305720534295854b0f2604d47bb851d0c2e51c402381a5017e0cac19d8fd30f423e3c30089091a7a06a445d83991ea5000e7df80310156001401880d901fa007400d849d001e06540b38fcd1fb619c4001802d00263f4a016c0330ab6014c0164003800a03f400e8fcd2962216c42080b3055e3e3c001892b27ea3d4c7e9839500d5006e00d800901fa0abc0208fdb005212cc1758195190231bc338957c8037001400480bf01fa007488c92952882216c30b869d115a210400d8fdb034a493c81582eb1eee083c18b8059200900c606c804f000a03f400e84a5253200c47ca961d1eee001405f94410a3a536434e4031801203f41408077007202d442d8859115a44ac03181cf2302001c00480fd0072007405a885b115a0a0425292b90c2e02cc1968073006a02fc18b82e700ee018c866851d029a508c004800500b20a0433f80770166284401881f1007a01bc0ef8b8b28e2045c48f403d800a00cc03d80592ad2247c095833701cd00c603d80050cfe02cc075956900624b2448f4035803a19fcad64031800a02cc157844b06aa0e1c1c5837f020e19f416f401d800e3ea200dc0051f9900460028fb88017518442b88d521ce00e4250948f1316480c05692948013001c221801100163dfc7b2801b014e199c7d48027000a002c00380090092008400a84431efe00447b28fa30676006c05386671f521b349df88592256214c8088033087e02640bd8d4b01063e9200dc7290e563ea42f6802880170c540028021002a01242218031055e518442b88d521ce216c42084410072006c6b68f871f1235c40d2801d001e00a48668093012a4ae423186190a3e002c0338205035e24742b686d501621ecc152401d800a3e240108015009200e402184b31f220fc49ce8f8a803700140108015001201242218011000e006c01882af28c2215c8738035007a00740078029012a4afc0fc81ff000a3f34866851d29b21ef47a9401d800a00c401a801d1f7202847e6401d8092008400a8011000e0024221801b006200d401e82af28c2216489588532022216c01c801d0133002419d80490042005401c8033087e05ec02180791f76020e300880b2dda20c435a87a90d761abc973810080f30cec02c85f90aa21474a6c937b1e950076420801d00120cec02c843f096600b40b38195131a06ac0d9820f20563f547aa85510a3a064a01ec005007210fc7b88f6f1eee06943968029008600b47bc83f11ee500d600280090092008400a84430022001c00d8031007210fc3f780351ee23dbc0d2803d1ef20fc43958f73005a00a201ac0050fde002421f82d50bda3274a55800f05dd00c6010801500920c54a36401b800a585c0578da71abe02e46b9801b09420694a36833b257209c401a4011809209e4010801521de001400880070092008400a8039058209e42218f7f1f464efc42d8897108200c47d4821f11fe01940028049004200540038fa3277e215c873885300863e648e3849d2dda3e94038c1730dd2352a018c7ef2752542c04f4011809209e401080150582110c004926328c2216c44b884100223e1c01881f900e23efc3f788772a16185c9ea8fc080e300149318031029a3ee4160946110b6225c13c862901ee258c0d98f4a8023008400a80490582518442b88d523ce00a442d80390086004403895451fb501c60108083002900b625981950ce2059c03880330aaa442c03c4011800a008400a80490582518442b88d523ce00a4021885b10820eec010801500920b04a30885711aa479c0148c8d0bee12cc0b3854b0086214c2278443005a3e440089720805b008400a80490582518442b88d523ce00a4259939d0086216c420889704f2087c01c800901fe1fbc0418fd510ee08440b986170c5608a437f86f7005a0912041c2c10b2e518202fc03928da0ae4a4780ad240500f602193d527c602647ba401191e615a452984eb0e0a173a004c00500420124003843f0a82052401e85c10c0200ec08f8015033a00240418b29019e071a004c0050022008401e8015009200ecb318601001200cc21f852508863e247dc84b300e2059c0ca85550ab619c44de403d800a01240038541002200fc0048021002a00f402f869d059202dc42b90e7012e523c04580051f720286021899c81170b2401f80b710ae439c04b948f10a6113c292808b01a5025e00282c9007e02dc429844f02a20f2408f8d371a66034c023808b80863c6a02fc00500be14ac164810a80bf052402f80051f9a3c7c16489d10dd606742218b4f16c22ca42068f8880bf00fca0a81a50aa2215c11690e710e2043418a9372807b004400480210092001c18c808b0886025c7858d37045a17b4023805f007a3c6a04bd4b110ae21c487381a50a4a5cfc2cc8f8b0bda3dca045c011001200840248443000a001c78f8f892cc617b47dc805f007b12cc01e4011800a001c0088fa2807b01c40be4011800e012401e801100420024221808b1f52) (ReplayFast.packedGroup 6 0x2600380010dc600240108015000606948bc885711aa0b242e080811016002c018804102862ed45d0878f0aa65bb418e87b512f21274a628fe90a46147c8c3400b8012202c00b860107ae00dc0038001004200548bc885711aa0b240018011008e5d0c08c849d09b653147f48a0900a6147404586170d5e0cfc03e400780020024010801500060694002917910b24144429901110b6210416480b900361144005804d0102202c028856f009605acb138007072a004c00780178cde036c38e40138c02202c008803700061f3401a859f0b02147406080f900aa00f4aee40118f52565a007c80b0c0200dc535882b10f2111c22487a70056005c02780f90039002e002801b08a200040108015000613942b4804a8013002401080050002000c005801522f2214c008844f0942003a005c015000a00048bc88530006002c008c0a70036055c026400b800245e442b88d50592000c227904d28824a5428f800f034a002a007c005000245e442980031f8256047dd400b800601a48db800b1faa36ec0364009800a000400185c10042180400781a9002600548bc82c9034a214c008827504fe00640049441252a186c0888793000245e4429801910b2414442b90e72022000c034948f236e053cac38917121215b404288bb0e5207ec7aa83a1005d006600280010006014405393ef0035004e24e811a801f170400080650a960014000800909420442004c005000600049c09345002a08b48bc82c9034a5104007885b10ae3fa428e85230a3e23248738617002200242c887291f823de400c832b067656e47c84009800245e442c905110a6237430287910006069401f844f00120214043813d11da085c4988cf50cc9004600280010e520222007c00122f2214c46e8729000a029c7e084a101d100160008005111221548bc80fc800b02fc00180010e5a1ca400281a50052010c0108e8e800b008400a800d0966059c0ca804300060004394917910b2414405380051faa0eac2fc8987299200940458f91039e075409f80571ea900160008729008645e4429901110b6232442084b3032a19c40b3802102b2000c0168f91013a0e54002816b1ea9000e001800d804e0002001c00d00060042006c04300ea002e3948000800700340018029001e007c010801509420004371800f0042004c300806922f20b24b31944110a6215c7f4898b0ee22374873861704e2523c01d814f0016153c19d833719ea122403a865f02f64534019401380024e04009400f80420034250800109ca01a4011801522f20b24b31944110a6215c7f4877111ba235430d807f00b9000e3968001800600040074007800e3dfa002c00500d500ce0198100805700cc015405580660602029c03303b5013e00380051ac10026004916a808f00cc0ba403d8066056a01ac033221500c600281ca804b00241054023800a368200fc0051f910076019875e8037001c7cc401780660db2009c0051ee1003e04d8014800300140038003002600047d180051f7201dc940885b1082003c2598043191a4e740ca8fcf0bee3f2432f80172a163dc200bc005001213ac94088592256216c49f844f0bda3e2417586d1250a0154869400f80f60014940885711aa439c429901110b6210401c800f0052119ca62929920c6185c28e8f71029a0f2437980591f12065c3958f4d1f9e03cc00f903e8003002400280010006004ca58885711aa0abc00b8281005209fc13c827504e22164895885b1192217418c844f007202cc00d934508ce531430b851d0a3e00742598f1b1ede17b402c8f87004651c42e6812d029a072c8b585f70bf208847dd402380120694057832b06820f9469e87cd0b220e541cd86f704163d2c0e78d7e803b002430b81a5023605b4362916b041620a4411881d0262330c660878f084e163c5f588b511ea2504385872e8037002424e808d02da45aa00bc0072962215c46a80390166006c0d2801700b65df40148467273a1cac30b80e101a23f0200bc00900f600cca58885711aa006c0d2885b115a0c5c17380af10b244ac8738039016600740e780d70046005c01280612222023c24e814d129e4e747dd80e103de03b40ea87cd0a3a3d2c09580c3293e11a408486f708061daa00ec00900f6069410582070bee05b42fc894f093a3eec3df80cd1e95006e00494b110b622b418b82e710b244ac09f81cf003600a4259816d2b51006e00494b110b622b418b82e7027e073c42b88d510b244ac2529299104e1cac3df8009006604fc0e781a5041617dc2fc811b045a05dc50881b71e9e3dcc0bc80c48003001c004800300263e640d293bf10b6214c42c88ad11e644ac000802905020abc18b872b05ce029c09f8527039e4d8c7d240018012001c2598043273a05b40b380a71f4a082c2a583ab0ba2073c0008f40802700140348451007202cc0018013277e214c42b88dd027a439c46a91ab003612849319663291e064415c9203029a053c3c9850b0c2e1dc428e8047045a1e844828901124e18bc3048605107653ac07180ef02ca247c0a38f788037002403d800700664efc42b90e7235600a442c90512256214c0d280b900363e942fc8d4b2b76082c36387cd03aa037c37b87071e81006e03d8005000e00248d5802900d200e4059939d0c0212749369265238e02447b2803b04e205342f68643019a))) (q (ReplayFast.packedGroup 2 0x45e442c912b10a6404442d803900063eec0769545011601e47b7400b800a00048bc885920a2000c3718041001612847dd94c91f0d002e00181a5000a00048bc885920a2214c16489651fd2002c0b994c90dd2352c7c3400b800a00048bc885711aa439c42d88c90592000c7dd8f8b1ee601143e8832b2b71) (q (ReplayFast.packedGroup 1 0x340108015000e0024000917910ae2354873803900160014903948f0572025c0018f730676017a001c00122f2214c16480710005001600580050002) (ReplayFast.packedGroup 0 0x92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40536 : (runProg 6 (evenMask 217) (s40536,get4 s40536 0) p40536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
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
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h56 h72 h80 h85 h102 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3234 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z790 16),Z4226,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1540,Z5181,Z1540,Z1540⟩,⟨(R u128 (R u104 Z2469 104) 128),Z6795,(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩⟩,⟨⟨(R u65 Z130 65),Z3446,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1008 24),Z4424,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1774,Z5454,Z1774,Z1774⟩,⟨(R u56 Z2648 56),Z6997,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨Z462,Z3718,Z462,Z462⟩,⟨(R Z1199 u88 88),Z4676,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1999 101),Z6058,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2806,(R (R Z7181 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z668,Z3915,Z668,Z668⟩,⟨(R u91 Z1422 91),Z5072,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),Z6535,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2978 121),Z7691,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u128 Z3300 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z894,Z4280,Z894,Z894⟩,⟨(R u27 Z1565 27),Z5221,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2554,(R (R Z6849 u44 44) u108 108),Z2554,Z2554⟩⟩,⟨⟨Z181,Z3521,Z181,Z181⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4480,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1822,Z5536,Z1822,Z1822⟩,⟨(R u56 Z2664 56),Z7042,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨Z501,Z3760,Z501,Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4907,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2126,(R (R Z6143 u44 44) u108 108),Z2126,Z2126⟩,⟨(R Z2856 u120 120),(R (R Z7273 u44 44) u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u16 Z684 16),Z4094,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1463,Z5090,Z1463,Z1463⟩,⟨(R Z2355 u38 38),(R (R Z6629 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7739,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z925,Z4326,Z925,Z925⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5341,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2579,Z6887,Z2579,Z2579⟩⟩,⟨⟨(R Z298 u102 102),Z3593,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1107 24),Z4544,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1868 u108 108),Z5715,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2696 u120 120),Z7086,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3826,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1353,Z4945,Z1353,Z1353⟩,⟨(R Z2165 u108 108),Z6225,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7355 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z716,Z4140,Z716,Z716⟩,⟨Z1506,Z5108,Z1506,Z1506⟩,⟨Z2382,Z6658,Z2382,Z2382⟩,⟨(R u121 Z3142 121),(R (R Z7780 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z88,Z88⟩,⟨(R u91 Z970 91),Z4364,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1727,Z5403,Z1727,Z1727⟩,⟨Z2600,Z6928,Z2600,Z2600⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3645,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4612,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5910,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2748 u85 85),Z7134,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3862,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1387 91),Z5027,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2220 u108 108),Z6377,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2946,Z7519,Z2946,Z2946⟩⟩,⟨⟨Z765,Z4180,Z765,Z765⟩,⟨Z1524,Z5137,Z1524,Z1524⟩,⟨Z2418,Z6743,Z2418,Z2418⟩,⟨(R u128 Z3188 128),Z7838,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3241 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4244,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1544,Z5190,Z1544,Z1544⟩,⟨(R u57 Z2497 57),Z6800,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z150,Z3470,Z150,Z150⟩,⟨Z1025,Z4436,Z1025,Z1025⟩,⟨Z1789,Z5471,Z1789,Z1789⟩,⟨(R u56 Z2652 56),(R (R Z7017 u44 44) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z478,Z3724,Z478,Z478⟩,⟨(R u24 Z1206 24),Z4690,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2064,(R (R Z6075 u44 44) u108 108),Z2064,Z2064⟩,⟨(R u56 Z2813 56),Z7209,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u16 Z672 16),Z4060,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1426 91),Z5076,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),(R (R Z6544 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3309 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z904,Z4292,Z904,Z904⟩,⟨(R u91 Z1580 91),Z5305,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R (R Z6864 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨Z187,Z3545,Z187,Z187⟩,⟨Z1095,Z4504,Z1095,Z1095⟩,⟨(R (R Z1843 u40 40) u44 44),Z5587,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2675,Z7051,Z2675,Z2675⟩⟩,⟨⟨Z508,Z3780,Z508,Z508⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4912,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2138 u44 44),Z6152,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u56 (R u24 Z2863 24) 56),Z7279,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨Z688,Z4112,Z688,Z688⟩,⟨Z1483,Z5094,Z1483,Z1483⟩,⟨Z2361,(R (R Z6634 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u128 Z3096 128),(R (R Z7751 u44 44) u108 108),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,Z4336,Z930,Z930⟩,⟨(R u128 Z1645 128),Z5365,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2583,Z6903,Z2583,Z2583⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3603,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1111 24),Z4560,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u37 Z1883 37),Z5737,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2703 37),Z7092,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3830,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1357,Z4952,Z1357,Z1357⟩,⟨(R Z2169 u108 108),(R (R Z6266 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2933 121),Z7360,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4148,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1510,Z5113,Z1510,Z1510⟩,⟨Z2392,Z6678,Z2392,Z2392⟩,⟨(R u121 Z3150 121),(R (R Z7818 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3390,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z979 91),Z4380,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),Z5417,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2621,Z6949,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z415 1),Z3656,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4624,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z1971 37),Z5973,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2758,Z7142,Z2758,Z2758⟩⟩,⟨⟨Z628,Z3873,Z628,Z628⟩,⟨(R u91 Z1391 91),Z5048,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),Z6497,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),Z7526,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4192,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1528,Z5152,Z1528,Z1528⟩,⟨Z2427,Z6750,Z2427,Z2427⟩,(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3251,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4254,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1548,Z5197,Z1548,Z1548⟩,⟨(R u121 Z2525 121),Z6830,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z163 u8 8),Z3489,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1035,Z4448,Z1035,Z1035⟩,⟨Z1811,Z5479,Z1811,Z1811⟩,⟨Z2656,Z7023,Z2656,Z2656⟩⟩,⟨⟨Z484,Z3746,Z484,Z484⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4708,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u121 Z2096 121),Z6088,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2832,Z7248,Z2832,Z2832⟩⟩,⟨⟨Z676,Z4072,Z676,Z676⟩,⟨(R u91 Z1430 91),Z5081,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7716 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R Z3315 u120 120) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z4312,Z911,Z911⟩,⟨(R u91 Z1590 91),Z5316,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2565,Z6870,Z2565,Z2565⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3564,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z4516,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨Z1848,Z5651,Z1848,Z1848⟩,⟨Z2682,Z7059,Z2682,Z2682⟩⟩,⟨⟨(R u27 Z518 27),Z3789,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1330,Z4920,Z1330,Z1330⟩,⟨Z2148,Z6196,Z2148,Z2148⟩,⟨(R u57 Z2914 57),(R (R Z7313 u44 44) u108 108),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z702,Z4126,Z702,Z702⟩,⟨(R Z1498 u85 85),Z5099,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2368,(R (R Z6641 u44 44) u108 108),Z2368,Z2368⟩,⟨(R u57 Z3110 57),Z7760,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z4344,Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5377,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2587,Z6911,Z2587,Z2587⟩⟩,⟨⟨(R u72 Z332 72),Z3632,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1115,Z4578,Z1115,Z1115⟩,⟨(R u101 Z1895 101),Z5788,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7121 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u16 Z576 16),Z3839,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1378 91),Z4959,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2195 u44 44),Z6277,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2937 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4156,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1515,Z5127,Z1515,Z1515⟩,⟨Z2404,Z6726,Z2404,Z2404⟩,⟨Z3178,(R (R Z7823 u44 44) u108 108),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3415,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z4394,Z989,Z989⟩,⟨(R Z1759 u102 102),Z5422,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2630,Z6956,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z434 65),Z3666,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1162 21),Z4644,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6003 u44 44) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2778 u38 38),(R (R Z7154 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z642 u5 5),Z3877,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1397 27),Z5060,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2287 37),(R (R Z6507 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2954 57),(R (R Z7546 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4204,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1532,Z5162,Z1532,Z1532⟩,⟨Z2432,Z6760,Z2432,Z2432⟩,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3293 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z866 65),Z4264,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1553,Z5215,Z1553,Z1553⟩,⟨Z2544,(R (R Z6841 u44 44) u108 108),Z2544,Z2544⟩⟩,⟨⟨(R u72 Z172 72),Z3496,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1040 u88 88),Z4468,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1815,Z5494,Z1815,Z1815⟩,⟨(R u56 Z2660 56),Z7028,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z495,Z3752,Z495,Z495⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨(R u121 Z2109 121),Z6134,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2852,Z7254,Z2852,Z2852⟩⟩,⟨⟨Z680,Z4084,Z680,Z680⟩,⟨Z1450,Z5086,Z1450,Z1450⟩,⟨(R Z2350 u38 38),(R (R Z6574 u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7734 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z918,Z4320,Z918,Z918⟩,⟨(R u91 Z1597 91),Z5321,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z6876,Z2573,Z2573⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3575,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1103 21),Z4528,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u104 Z1856 104),Z5685,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2689,Z7064,Z2689,Z2689⟩⟩,⟨⟨(R u91 Z541 91),Z3816,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1349,Z4930,Z1349,Z1349⟩,⟨Z2161,(R (R Z6208 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u57 Z2923 57),Z7347,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z706,Z4132,Z706,Z706⟩,⟨Z1502,Z5104,Z1502,Z1502⟩,⟨(R Z2377 u102 102),(R (R Z6646 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3132 121),(R (R Z7776 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3376,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z945 27),Z4352,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5387,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2591,Z6921,Z2591,Z2591⟩⟩,⟨⟨(R u72 Z380 72),Z3639,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1141,Z4592,Z1141,Z1141⟩,⟨(R u101 Z1899 101),Z5841,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2732 101),(R (R Z7130 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z605,Z3858,Z605,Z605⟩,⟨(R u91 Z1382 91),Z4970,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2211,Z6364,Z2211,Z2211⟩,⟨(R u121 Z2942 121),Z7385,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4166,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1519,Z5132,Z1519,Z1519⟩,⟨Z2412,Z6737,Z2412,Z2412⟩,⟨(R Z3182 u64 64),(R (R Z7828 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3433,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),Z4410,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1763 u102 102),Z5443,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2642,Z6989,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z447 65),Z3708,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4656,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),Z6014,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7161,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z648,Z3882,Z648,Z648⟩,⟨(R u27 Z1402 27),Z5065,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2304 101),Z6513,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2974 121),(R (R Z7550 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4212,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1536,Z5172,Z1536,Z1536⟩,⟨(R u16 Z2439 16),Z6774,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z793 16),Z4228,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1541,Z5182,Z1541,Z1541⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6796,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩⟩,⟨⟨Z139,Z3447,Z139,Z139⟩,⟨Z1013,Z4428,Z1013,Z1013⟩,⟨Z1775,Z5461,Z1775,Z1775⟩,⟨Z2649,Z6998,Z2649,Z2649⟩⟩,⟨⟨Z471,Z3719,Z471,Z471⟩,⟨(R u24 Z1202 24),Z4684,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2000 101),Z6060,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2807 56),Z7182,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z669,Z4050,Z669,Z669⟩,⟨(R u91 Z1423 91),Z5073,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),Z6536,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2979 121),Z7693,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 Z3302 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z4284,Z896,Z896⟩,⟨(R u27 Z1566 27),Z5229,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2555,Z6853,Z2555,Z2555⟩⟩,⟨⟨(R u72 Z184 72),Z3522,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4490,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1828,Z5579,Z1828,Z1828⟩,⟨(R u56 Z2665 56),Z7044,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z504,Z3762,Z504,Z504⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4908,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2134,(R (R Z6144 u44 44) u108 108),Z2134,Z2134⟩,⟨(R Z2857 u120 120),(R (R Z7274 u44 44) u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u16 Z685 16),Z4096,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u21 Z1467 21),Z5091,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2356,(R (R Z6630 u44 44) u108 108),Z2356,Z2356⟩,⟨(R Z3076 u44 44),(R (R Z7748 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z4328,Z926,Z926⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5352,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2580,(R (R Z6894 u44 44) u108 108),Z2580,Z2580⟩⟩,⟨⟨Z300,Z3598,Z300,Z300⟩,⟨(R u24 Z1108 24),Z4548,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1879 37),Z5716,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2698 u120 120),(R (R Z7088 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3827,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1354,Z4946,Z1354,Z1354⟩,⟨(R Z2166 u108 108),Z6237,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2930 121),Z7356,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z717,Z4142,Z717,Z717⟩,⟨Z1507,Z5109,Z1507,Z1507⟩,⟨Z2386,Z6660,Z2386,Z2386⟩,⟨(R u121 Z3143 121),Z7787,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z4366,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1733 u38 38),Z5405,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2616,Z6929,Z2616,Z2616⟩⟩,⟨⟨Z406,Z3651,Z406,Z406⟩,⟨(R Z1146 u85 85),Z4614,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1958,Z5958,Z1958,Z1958⟩,⟨Z2753,Z7135,Z2753,Z2753⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3863,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1388 91),Z5039,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2221 u108 108),Z6381,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2947 57),Z7522,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z766,Z4182,Z766,Z766⟩,⟨Z1525,Z5139,Z1525,Z1525⟩,⟨Z2420,Z6744,Z2420,Z2420⟩,⟨Z3192,Z7840,Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3245 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u16 (R Z801 u8 8) 16),Z4246,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1545,Z5191,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z6801,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z156,Z3472,Z156,Z156⟩,⟨Z1029,Z4440,Z1029,Z1029⟩,⟨Z1791,Z5474,Z1791,Z1791⟩,⟨(R u56 Z2653 56),(R (R Z7018 u44 44) u108 108),(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨Z480,Z3742,Z480,Z480⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4692,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u57 Z2067 57),(R (R Z6076 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2814 56),(R (R Z7241 u44 44) u108 108),(R u56 Z2814 56),(R u56 Z2814 56)⟩⟩,⟨⟨(R u16 Z673 16),Z4062,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1427 91),Z5077,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,Z6552,Z2325,Z2325⟩,⟨Z2998,(R (R Z7713 u44 44) u108 108),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R Z3311 u120 120) 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,Z4296,Z906,Z906⟩,⟨(R u91 Z1584 91),Z5312,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,(R (R Z6865 u44 44) u108 108),Z2561,Z2561⟩⟩,⟨⟨Z191,Z3547,Z191,Z191⟩,⟨(R u24 (R u21 Z1096 21) 24),Z4506,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5596,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2676,Z7054,Z2676,Z2676⟩⟩,⟨⟨Z509,Z3784,Z509,Z509⟩,⟨Z1307,Z4914,Z1307,Z1307⟩,⟨(R Z2140 u44 44),Z6177,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u56 (R u24 Z2866 24) 56),Z7280,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨Z689,Z4116,Z689,Z689⟩,⟨(R Z1494 u85 85),Z5095,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2362,(R (R Z6636 u44 44) u108 108),Z2362,Z2362⟩,⟨(R Z3102 u108 108),(R (R Z7752 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,Z4338,Z931,Z931⟩,⟨(R (R Z1653 u80 80) u88 88),Z5366,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2584,Z6906,Z2584,Z2584⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3604,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1112,Z4564,Z1112,Z1112⟩,⟨(R u37 Z1885 37),Z5774,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2708 37),Z7093,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z560,Z3833,Z560,Z560⟩,⟨Z1358,Z4953,Z1358,Z1358⟩,⟨Z2170,(R (R Z6267 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z2934 121),(R (R Z7363 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4150,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1511,Z5114,Z1511,Z1511⟩,⟨Z2398,Z6693,Z2398,Z2398⟩,⟨Z3155,(R (R Z7819 u44 44) u108 108),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3403,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z980 91),Z4382,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1752,Z5419,Z1752,Z1752⟩,⟨Z2623,(R (R Z6952 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z417 1),Z3661,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4628,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z1972 37),Z5974,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2764 56),Z7143,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z630,Z3874,Z630,Z630⟩,⟨(R u91 Z1392 91),Z5057,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2281 37),Z6500,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2951 57),Z7528,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z772 u80 80),Z4194,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1529,Z5154,Z1529,Z1529⟩,⟨Z2429,(R (R Z6757 u44 44) u108 108),Z2429,Z2429⟩,(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3257,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4256,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1549,Z5208,Z1549,Z1549⟩,⟨(R u121 Z2529 121),(R (R Z6832 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z164 u8 8),Z3491,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1036 u88 88),Z4452,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1812,Z5480,Z1812,Z1812⟩,⟨Z2657,Z7024,Z2657,Z2657⟩⟩,⟨⟨Z485,Z3747,Z485,Z485⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4724,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u121 Z2100 121),Z6092,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2845,(R (R Z7250 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z677,Z4074,Z677,Z677⟩,⟨Z1446,Z5082,Z1446,Z1446⟩,⟨Z2342,Z6560,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7719,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 (R Z3316 u120 120) 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z4314,Z913,Z913⟩,⟨(R u91 Z1591 91),Z5318,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,Z6871,Z2568,Z2568⟩⟩,⟨⟨Z247,Z3570,Z247,Z247⟩,⟨(R u21 Z1100 21),Z4520,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u104 Z1850 104),Z5656,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2683,(R (R Z7061 u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u27 Z520 27),Z3791,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1331,Z4922,Z1331,Z1331⟩,⟨Z2150,(R (R Z6205 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u57 Z2915 57),Z7317,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z703,Z4128,Z703,Z703⟩,⟨(R Z1499 u85 85),Z5100,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2371,(R (R Z6642 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u57 Z3112 57),Z7763,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z4346,Z935,Z935⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5379,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2588,Z6913,Z2588,Z2588⟩⟩,⟨⟨(R u72 Z334 72),Z3633,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1138,Z4580,Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z5796,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7122,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u16 Z582 16),Z3840,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1379 91),Z4960,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2196,Z6357,Z2196,Z2196⟩,⟨(R u121 Z2938 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z727 16),Z4160,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1516,Z5128,Z1516,Z1516⟩,⟨Z2405,Z6727,Z2405,Z2405⟩,⟨(R Z3179 u64 64),(R (R Z7824 u44 44) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z990 24),Z4398,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1760 u102 102),Z5431,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2632,(R (R Z6985 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z437 65),Z3668,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1164 21),Z4648,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6004 u44 44) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2784,(R (R Z7155 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R Z643 u5 5),Z3879,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z5061,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2290 37),(R (R Z6508 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),(R (R Z7547 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z778 16),Z4206,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1533,Z5163,Z1533,Z1533⟩,⟨Z2433,Z6761,Z2433,Z2433⟩,Z3201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3294 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z872 65),Z4268,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1554 27),Z5216,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2547,Z6842,Z2547,Z2547⟩⟩,⟨⟨(R u72 Z173 72),Z3512,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1041 u88 88),Z4470,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1817,Z5496,Z1817,Z1817⟩,⟨Z2661,Z7031,Z2661,Z2661⟩⟩,⟨⟨Z497,Z3754,Z497,Z497⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4904,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,Z6136,Z2112,Z2112⟩,⟨(R Z2853 u120 120),(R (R Z7258 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z681,Z4086,Z681,Z681⟩,⟨(R u21 Z1455 21),Z5087,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2351 u38 38),(R (R Z6576 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7735,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z4322,Z920,Z920⟩,⟨(R u91 Z1598 91),Z5324,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,Z6878,Z2574,Z2574⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3579,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1104 21),Z4530,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u104 Z1857 104),Z5700,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2693,Z7066,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z544 91),Z3817,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1350,Z4937,Z1350,Z1350⟩,⟨Z2162,Z6209,Z2162,Z2162⟩,⟨(R u57 Z2924 57),Z7349,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z707,Z4134,Z707,Z707⟩,⟨Z1503,Z5105,Z1503,Z1503⟩,⟨(R Z2379 u102 102),(R (R Z6647 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3136 121),(R (R Z7777 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z954 27),Z4358,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5388,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z6922,Z2592,Z2592⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3641,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4596,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1901 101),Z5854,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2734 101),Z7131,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z612 u80 80),Z3859,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1383 91),Z5003,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2214,(R (R Z6374 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u121 Z2943 121),Z7392,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z739,Z4168,Z739,Z739⟩,⟨Z1520,Z5133,Z1520,Z1520⟩,⟨Z2414,Z6738,Z2414,Z2414⟩,⟨(R Z3184 u64 64),(R (R Z7830 u44 44) u108 108),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3441,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1002 24),Z4412,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨Z2644,Z6990,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z450 65),Z3712,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4664,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),Z6016,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7163,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z654,Z3883,Z654,Z654⟩,⟨(R u27 Z1403 27),Z5066,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),Z6517,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2975 121),Z7554,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4216,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1537,Z5175,Z1537,Z1537⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6775,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3239 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u16 Z796 16),Z4230,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1542,Z5184,Z1542,Z1542⟩,⟨(R u57 Z2490 57),Z6797,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z141,Z3449,Z141,Z141⟩,⟨Z1018,Z4432,Z1018,Z1018⟩,⟨Z1787,Z5462,Z1787,Z1787⟩,⟨Z2650,(R (R Z7002 u44 44) u108 108),Z2650,Z2650⟩⟩,⟨⟨Z472,Z3721,Z472,Z472⟩,⟨(R u24 Z1203 24),Z4686,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z6073 u44 44) u108 108),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R u56 Z2808 56),Z7205,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z670,Z4052,Z670,Z670⟩,⟨(R u91 Z1424 91),Z5074,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),(R (R Z6542 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2980 121),Z7695,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 Z3303 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z4288,Z898,Z898⟩,⟨(R u27 Z1571 27),Z5233,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2557,Z6854,Z2557,Z2557⟩⟩,⟨⟨(R u72 Z185 72),Z3524,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4492,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1834,Z5584,Z1834,Z1834⟩,⟨(R u56 Z2666 56),(R (R Z7046 u44 44) u108 108),(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z506,Z3763,Z506,Z506⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4909,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2135,Z6146,Z2135,Z2135⟩,⟨Z2858,(R (R Z7275 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u16 Z686 16),Z4098,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1470,Z5092,Z1470,Z1470⟩,⟨Z2358,(R (R Z6631 u44 44) u108 108),Z2358,Z2358⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7749 u44 44) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3341,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z4332,Z927,Z927⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5354,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2581,Z6895,Z2581,Z2581⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3599,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1109 24),Z4552,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u37 Z1880 37),Z5732,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2699 u120 120),Z7089,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3828,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1355,Z4947,Z1355,Z1355⟩,⟨(R Z2167 u108 108),Z6249,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2931 121),Z7358,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4144,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1508,Z5110,Z1508,Z1508⟩,⟨Z2388,Z6665,Z2388,Z2388⟩,⟨(R u121 Z3144 121),Z7792,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3386,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z973 91),Z4368,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1734 u38 38),Z5409,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2618,Z6930,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z408 1),Z3652,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1147 u88 88),Z4616,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1969 37),Z5961,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2754 56),(R (R Z7138 u44 44) u108 108),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,⟨(R u91 Z1389 91),Z5042,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,Z6393,Z2222,Z2222⟩,⟨(R u57 Z2948 57),(R (R Z7524 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z768,Z4184,Z768,Z768⟩,⟨Z1526,Z5141,Z1526,Z1526⟩,⟨Z2421,Z6746,Z2421,Z2421⟩,⟨Z3194,Z7843,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3246 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4248,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1546,Z5192,Z1546,Z1546⟩,⟨(R u121 Z2519 121),Z6803,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z161,Z3475,Z161,Z161⟩,⟨Z1030,Z4444,Z1030,Z1030⟩,⟨Z1799,Z5475,Z1799,Z1799⟩,⟨(R u56 Z2654 56),(R (R Z7019 u44 44) u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z481,Z3743,Z481,Z481⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4700,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2086,Z6080,Z2086,Z2086⟩,⟨(R u56 Z2815 56),Z7242,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u16 Z674 16),Z4064,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1428 91),Z5078,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,Z6554,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7714 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R Z3312 u120 120) 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z4304,Z908,Z908⟩,⟨(R u91 Z1585 91),Z5313,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2562,(R (R Z6866 u44 44) u108 108),Z2562,Z2562⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3550,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z4508,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u104 Z1845 104),Z5606,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2677,Z7057,Z2677,Z2677⟩⟩,⟨⟨Z510,Z3786,Z510,Z510⟩,⟨Z1324,Z4915,Z1324,Z1324⟩,⟨(R Z2141 u44 44),Z6193,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7287,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨Z690,Z4122,Z690,Z690⟩,⟨(R Z1495 u85 85),Z5096,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2365,(R (R Z6638 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3105,Z7755,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z4340,Z932,Z932⟩,⟨Z1659,Z5372,Z1659,Z1659⟩,⟨Z2585,Z6907,Z2585,Z2585⟩⟩,⟨⟨(R Z326 u5 5),Z3613,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1113,Z4568,Z1113,Z1113⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5776,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7118,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z565,Z3835,Z565,Z565⟩,⟨(R u27 Z1363 27),Z4955,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2181,(R (R Z6268 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u121 Z2935 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4152,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1512,Z5115,Z1512,Z1512⟩,⟨Z2401,(R (R Z6724 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3158,(R (R Z7820 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3412,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z982 91),Z4384,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1753,Z5420,Z1753,Z1753⟩,⟨Z2626,Z6953,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z424 1),Z3663,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 Z1158 24),Z4632,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1973 37),Z5985,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2766 56),(R (R Z7152 u44 44) u108 108),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z639 u5 5),Z3875,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1393 91),Z5058,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2284 37),(R (R Z6505 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2952 57),Z7529,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4196,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1530,Z5158,Z1530,Z1530⟩,⟨Z2430,Z6758,Z2430,Z2430⟩,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3263,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4258,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1551,Z5211,Z1551,Z1551⟩,⟨Z2537,Z6835,Z2537,Z2537⟩⟩,⟨⟨(R Z166 u8 8),Z3493,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1037 u88 88),Z4460,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1813,Z5482,Z1813,Z1813⟩,⟨(R u56 Z2658 56),Z7025,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z488,Z3749,Z488,Z488⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4728,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u121 Z2102 121),Z6096,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2847,Z7251,Z2847,Z2847⟩⟩,⟨⟨Z678,Z4076,Z678,Z678⟩,⟨Z1447,Z5083,Z1447,Z1447⟩,⟨Z2345,Z6562,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7720,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z914,Z4316,Z914,Z914⟩,⟨(R u91 Z1592 91),Z5319,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2570,Z6874,Z2570,Z2570⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3572,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1101 21),Z4524,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u104 Z1851 104),Z5661,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2687,Z7062,Z2687,Z2687⟩⟩,⟨⟨(R u27 Z522 27),Z3792,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1332,Z4926,Z1332,Z1332⟩,⟨Z2152,(R (R Z6206 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u57 Z2918 57),Z7343,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z704,Z4130,Z704,Z704⟩,⟨Z1500,Z5101,Z1500,Z1500⟩,⟨Z2374,(R (R Z6643 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u57 Z3118 57),Z7764,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z4348,Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5383,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2589,Z6914,Z2589,Z2589⟩⟩,⟨⟨(R u72 Z335 72),Z3635,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1139,Z4584,Z1139,Z1139⟩,⟨(R u101 Z1897 101),Z5805,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7124,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z589 u44 44),Z3841,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1380 91),Z4963,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2207,Z6358,Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4162,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1517,Z5129,Z1517,Z1517⟩,⟨Z2406,Z6732,Z2406,Z2406⟩,⟨(R Z3180 u64 64),(R (R Z7825 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3420,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z995 24),Z4400,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1761 u102 102),Z5432,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2639,Z6986,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3670,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1193,Z4650,Z1193,Z1193⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6005,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2797,(R (R Z7156 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R Z644 u5 5),Z3880,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1400 27),Z5062,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),Z6509,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z780 16),Z4208,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1534,Z5165,Z1534,Z1534⟩,⟨Z2434,Z6762,Z2434,Z2434⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3296 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z878 u85 85),Z4272,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z5217,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2551,Z6844,Z2551,Z2551⟩⟩,⟨⟨Z175,Z3517,Z175,Z175⟩,⟨(R u21 Z1044 21),Z4472,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1818,Z5497,Z1818,Z1818⟩,⟨Z2662,Z7037,Z2662,Z2662⟩⟩,⟨⟨Z498,Z3756,Z498,Z498⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4905,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R (R Z6141 u44 44) u108 108),Z2117,Z2117⟩,⟨(R Z2854 u120 120),Z7259,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u16 Z682 16),Z4088,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u21 Z1456 21),Z5088,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2353 u38 38),Z6585,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,Z7737,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z4323,Z922,Z922⟩,⟨Z1603,Z5331,Z1603,Z1603⟩,⟨Z2577,Z6879,Z2577,Z2577⟩⟩,⟨⟨(R u72 Z284 72),Z3589,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u21 Z1105 21),Z4532,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1860,Z5711,Z1860,Z1860⟩,⟨(R Z2694 u120 120),Z7084,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3823,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1351,Z4938,Z1351,Z1351⟩,⟨Z2163,Z6217,Z2163,Z2163⟩,⟨(R u57 Z2926 57),Z7350,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z714,Z4136,Z714,Z714⟩,⟨Z1504,Z5106,Z1504,Z1504⟩,⟨(R Z2380 u102 102),(R (R Z6648 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3137 121),(R (R Z7778 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z964 91),Z4360,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,Z5389,Z1712,Z1712⟩,⟨Z2593,(R (R Z6925 u44 44) u108 108),Z2593,Z2593⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3642,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4600,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1902 101),Z5866,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2738 101),Z7132,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3860,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1384 91),Z5005,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2217 u108 108),(R (R Z6375 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2944 121),Z7512,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z761,Z4172,Z761,Z761⟩,⟨Z1521,Z5135,Z1521,Z1521⟩,⟨Z2415,(R (R Z6741 u44 44) u108 108),Z2415,Z2415⟩,⟨(R u128 Z3186 128),Z7834,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3443,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z4416,Z1005,Z1005⟩,⟨Z1770,Z5448,Z1770,Z1770⟩,⟨Z2646,(R (R Z6994 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨Z455,Z3713,Z455,Z455⟩,⟨(R (R Z1197 u85 85) u88 88),Z4668,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),Z6017,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2804 u102 102),Z7168,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z665,Z3884,Z665,Z665⟩,⟨(R u27 Z1404 27),Z5070,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),Z6518,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2976 121),Z7559,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4220,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1538,Z5177,Z1538,Z1538⟩,⟨(R u104 Z2463 104),Z6776,(R u104 Z2463 104),(R u104 Z2463 104)⟩,(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3240 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4232,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1543,Z5185,Z1543,Z1543⟩,⟨(R u57 Z2493 57),(R (R Z6799 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z149,Z3469,Z149,Z149⟩,⟨Z1019,Z4434,Z1019,Z1019⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨Z2651,(R (R Z7016 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z475,Z3722,Z475,Z475⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4688,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R Z6074 u44 44) u108 108),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u56 Z2811 56),(R (R Z7208 u44 44) u108 108),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z671,Z4054,Z671,Z671⟩,⟨(R u91 Z1425 91),Z5075,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),(R (R Z6543 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2981 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3306 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z901,Z4290,Z901,Z901⟩,⟨(R u27 Z1572 27),Z5261,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2558,(R (R Z6863 u44 44) u108 108),Z2558,Z2558⟩⟩,⟨⟨(R u72 Z186 72),Z3525,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4496,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5586,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2667,Z7047,Z2667,Z2667⟩⟩,⟨⟨Z507,Z3776,Z507,Z507⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4910,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2137,Z6150,Z2137,Z2137⟩,⟨(R u56 Z2860 56),(R (R Z7276 u44 44) u108 108),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u16 Z687 16),Z4100,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1476,Z5093,Z1476,Z1476⟩,⟨Z2359,(R (R Z6632 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u128 Z3089 128),(R (R Z7750 u44 44) u108 108),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z929,Z4334,Z929,Z929⟩,⟨(R u128 Z1636 128),Z5361,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2582,Z6901,Z2582,Z2582⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3602,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1110 24),Z4556,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u37 Z1882 37),Z5735,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2700,Z7090,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z557 91),Z3829,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1356,Z4949,Z1356,Z1356⟩,⟨Z2168,(R (R Z6265 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u121 Z2932 121),Z7359,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4146,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1509,Z5112,Z1509,Z1509⟩,⟨Z2389,Z6676,Z2389,Z2389⟩,⟨(R u121 Z3149 121),Z7794,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3388,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z977 91),Z4372,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1735 u38 38),Z5410,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2619,Z6948,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z411 1),Z3653,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1148,Z4620,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z5965,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2755 56),Z7140,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z621,Z3868,Z621,Z621⟩,⟨(R u91 Z1390 91),Z5044,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,Z6494,Z2276,Z2276⟩,⟨(R u57 Z2949 57),Z7525,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z770,Z4188,Z770,Z770⟩,⟨Z1527,Z5151,Z1527,Z1527⟩,⟨Z2424,Z6748,Z2424,Z2424⟩,⟨(R u128 Z3195 128),Z7844,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3247 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z830,Z4252,Z830,Z830⟩,⟨Z1547,Z5193,Z1547,Z1547⟩,⟨(R u121 Z2523 121),Z6804,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z162 u8 8),Z3488,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1031,Z4446,Z1031,Z1031⟩,⟨Z1801,Z5478,Z1801,Z1801⟩,⟨Z2655,(R (R Z7020 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z482,Z3745,Z482,Z482⟩,⟨(R u24 Z1212 24),Z4704,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u121 Z2093 121),Z6086,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,Z7245,Z2824,Z2824⟩⟩,⟨⟨(R u16 Z675 16),Z4068,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1429 91),Z5079,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2335,Z6556,Z2335,Z2335⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7715 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R Z3314 u120 120) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z4308,Z909,Z909⟩,⟨(R u91 Z1586 91),Z5314,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2563,(R (R Z6867 u44 44) u108 108),Z2563,Z2563⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3563,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z4512,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨Z1847,Z5646,Z1847,Z1847⟩,⟨Z2681,Z7058,Z2681,Z2681⟩⟩,⟨⟨Z511,Z3787,Z511,Z511⟩,⟨Z1329,Z4918,Z1329,Z1329⟩,⟨(R Z2143 u44 44),Z6194,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R (R u56 (R Z2880 u40 40) 56) u64 64),Z7310,(R (R u56 (R Z2880 u40 40) 56) u64 64),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩⟩,⟨⟨Z691,Z4124,Z691,Z691⟩,⟨Z1496,Z5097,Z1496,Z1496⟩,⟨Z2367,(R (R Z6640 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u57 Z3106 57),Z7759,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,Z4342,Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5376,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2586,(R (R Z6910 u44 44) u108 108),Z2586,Z2586⟩⟩,⟨⟨(R u72 Z331 72),Z3620,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨(R u101 Z1894 101),Z5780,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),Z7119,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u16 Z570 16),Z3837,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1377 27),Z4957,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2193 u44 44),Z6269,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2936 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,⟨Z1513,Z5125,Z1513,Z1513⟩,⟨Z2403,Z6725,Z2403,Z2403⟩,⟨Z3166,(R (R Z7821 u44 44) u108 108),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,Z4388,Z985,Z985⟩,⟨Z1754,Z5421,Z1754,Z1754⟩,⟨Z2627,Z6955,Z2627,Z2627⟩⟩,⟨⟨Z429,Z3665,Z429,Z429⟩,⟨(R u21 Z1160 21),Z4640,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1974 37),(R (R Z6002 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2768 56),(R (R Z7153 u44 44) u108 108),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z640 u5 5),Z3876,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),Z5059,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),(R (R Z6506 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),(R (R Z7532 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4198,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1531,Z5159,Z1531,Z1531⟩,⟨Z2431,Z6759,Z2431,Z2431⟩,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3291 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z859 65),Z4260,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,Z5213,Z1552,Z1552⟩,⟨Z2541,Z6837,Z2541,Z2541⟩⟩,⟨⟨(R Z167 u8 8),Z3495,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1038 u88 88),Z4464,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨(R u56 Z2659 56),Z7027,(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨Z491,Z3750,Z491,Z491⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4730,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u121 Z2106 121),Z6126,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2850,Z7253,Z2850,Z2850⟩⟩,⟨⟨Z679,Z4078,Z679,Z679⟩,⟨(R u21 Z1449 21),Z5085,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2348,Z6564,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7721,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨Z916,Z4318,Z916,Z916⟩,⟨(R u91 Z1596 91),Z5320,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2571,Z6875,Z2571,Z2571⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3574,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1102 21),Z4526,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1854,Z5670,Z1854,Z1854⟩,⟨Z2688,Z7063,Z2688,Z2688⟩⟩,⟨⟨(R u27 Z531 27),Z3813,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1347,Z4928,Z1347,Z1347⟩,⟨Z2160,(R (R Z6207 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u57 Z2921 57),(R (R Z7346 u44 44) u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z705,Z4131,Z705,Z705⟩,⟨Z1501,Z5103,Z1501,Z1501⟩,⟨(R Z2376 u102 102),(R (R Z6644 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3123 57),Z7766,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z944 27),Z4350,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5385,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2590,Z6918,Z2590,Z2590⟩⟩,⟨⟨Z352,Z3637,Z352,Z352⟩,⟨Z1140,Z4588,Z1140,Z1140⟩,⟨(R u101 Z1898 101),Z5837,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2729 101),Z7126,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z593,Z3854,Z593,Z593⟩,⟨(R u91 Z1381 91),Z4968,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R u121 Z2940 121),Z7384,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4164,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1518,Z5131,Z1518,Z1518⟩,⟨Z2409,Z6734,Z2409,Z2409⟩,⟨(R Z3181 u64 64),(R (R Z7827 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1000 24),Z4404,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1762,Z5441,Z1762,Z1762⟩,⟨Z2641,Z6988,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z443 65),Z3706,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1194,Z4652,Z1194,Z1194⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6009,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7159,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z647,Z3881,Z647,Z647⟩,⟨(R u27 Z1401 27),Z5064,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2294 37),Z6512,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2973 121),(R (R Z7549 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4210,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1535,Z5171,Z1535,Z1535⟩,⟨Z2435,(R (R Z6772 u44 44) u108 108),Z2435,Z2435⟩,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3297 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4276,Z883,Z883⟩,⟨(R u27 Z1564 27),Z5220,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2553,Z6845,Z2553,Z2553⟩⟩,⟨⟨Z176,Z3519,Z176,Z176⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4476,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1821,Z5508,Z1821,Z1821⟩,⟨Z2663,Z7039,Z2663,Z2663⟩⟩,⟨⟨Z499,Z3757,Z499,Z499⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4906,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,(R (R Z6142 u44 44) u108 108),Z2122,Z2122⟩,⟨(R Z2855 u120 120),(R (R Z7272 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u16 Z683 16),Z4092,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u21 Z1461 21),Z5089,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2354 u38 38),Z6592,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7738,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,Z4324,Z924,Z924⟩,⟨Z1606,Z5338,Z1606,Z1606⟩,⟨Z2578,Z6881,Z2578,Z2578⟩⟩,⟨⟨(R u72 Z287 72),Z3591,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u24 Z1106 24),Z4536,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z1863 104),Z5714,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2695 u120 120),Z7085,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3824,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1352,Z4942,Z1352,Z1352⟩,⟨(R Z2164 u108 108),Z6218,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2928 57),Z7351,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z715,Z4138,Z715,Z715⟩,⟨Z1505,Z5107,Z1505,Z1505⟩,⟨(R Z2381 u102 102),Z6657,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3138 121),(R (R Z7779 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z87,Z3382,Z87,Z87⟩,⟨(R u91 Z967 91),Z4362,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,Z5401,Z1726,Z1726⟩,⟨Z2594,Z6926,Z2594,Z2594⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3644,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4604,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1903 101),Z5868,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2740 101),Z7133,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3861,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1385 91),Z5022,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2219 u108 108),(R (R Z6376 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2945 121),(R (R Z7515 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z764,Z4178,Z764,Z764⟩,⟨Z1522,Z5136,Z1522,Z1522⟩,⟨Z2417,Z6742,Z2417,Z2417⟩,⟨(R u128 Z3187 128),Z7837,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3445,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1006 24),Z4420,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1773,Z5452,Z1773,Z1773⟩,⟨Z2647,Z6995,Z2647,Z2647⟩⟩,⟨⟨Z459,Z3716,Z459,Z459⟩,⟨(R (R Z1198 u85 85) u88 88),Z4672,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),Z6019,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7178,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z666,Z3885,Z666,Z666⟩,⟨(R u91 Z1421 91),Z5071,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z6525,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2977 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z789 16),Z4224,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1539,Z5180,Z1539,Z1539⟩,⟨(R u128 Z2464 128),Z6777,(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R Z3233 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40536 ok40536)
