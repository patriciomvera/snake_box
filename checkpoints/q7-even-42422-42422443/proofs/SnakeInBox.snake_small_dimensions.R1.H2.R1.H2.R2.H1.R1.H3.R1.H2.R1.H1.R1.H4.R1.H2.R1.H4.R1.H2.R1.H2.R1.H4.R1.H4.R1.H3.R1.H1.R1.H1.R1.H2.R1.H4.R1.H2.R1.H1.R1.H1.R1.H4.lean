import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s24004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978478823964700) (lf 57349) (lf 57349)) (node (lf 15906218149) (lf 9297969755648862617644) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 9445615748240659480588) (lf 14295916691) (lf 14295916691)) (lf 16980582645)) (node (node (lf 1269899) (lf 1008911878976176192) (lf 1269899) (lf 1269899)) (node (lf 1515687) (lf 9127780360) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 120957285662756) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 6862900449933387776138) (lf 810734804009386014) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399665309) (lf 891820486345408580) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504007331) (lf 8117459195324550135844) (lf 15504007331) (lf 15504007331)) (lf 3293467)) (node (node (lf 55528894308389) (lf 8486285986010308657180) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 8117306057544056471560) (lf 1630279) (lf 1630279)) (lf 1639378441399468076) (lf 3309923))) (node (node (node (lf 1335431) (lf 1134993976845107230) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 1135039059036438572) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206597) (lf 9445732841830971326476) (lf 134705007206597) (lf 134705007206597)) (lf 2023655)) (node (node (lf 1216014783430770703) (lf 1026938372113596502) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 738667312688955404) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 140750642741316) (lf 139103053717661) (lf 139103053717661)) (lf 9445881518900173848766)) (node (node (lf 103914386186381) (lf 131952939237420) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 140754065293392) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705543946405) (lf 8781541999571487998020) (lf 134705543946405) (lf 134705543946405)) (lf 3326251)) (node (node (lf 8412526040113556504708) (lf 1080980469271134236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 663561) (lf 990866690986868744) (lf 663561) (lf 663561)) (lf 9298240007367613317292) (lf 3473785))) (node (node (node (lf 11074117765) (lf 810742500255236140) (lf 11074117765) (lf 11074117765)) (node (lf 12953428113) (lf 8412724209487914467392) (lf 12953428113) (lf 12953428113)) (node (lf 15101255893) (lf 8781388847497343172622) (lf 15101255893) (lf 15101255893)) (lf 17114816699)) (node (node (lf 14161207443) (lf 1117018061242564708) (lf 14161207443) (lf 14161207443)) (node (lf 4094124059) (lf 12617932860) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424395685918) (lf 129757271130206) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358772929)) (node (node (lf 52228882915343) (lf 131956697333860) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 78074452492296) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 9445723866517553774662) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227973)) (node (node (lf 3825541157) (lf 1144046257217454108) (lf 3825541157) (lf 3825541157)) (node (lf 1794243) (lf 8707502790911056789516) (lf 1794243) (lf 1794243)) (lf 9372026984762365821102) (lf 95667176431662))) (node (node (node (lf 13356032135) (lf 963869285632622644) (lf 13356032135) (lf 13356032135)) (node (lf 1466531) (lf 1135039062526099552) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 8707854072781503954958) (lf 6241869907) (lf 6241869907)) (lf 139105067180253)) (node (node (lf 1261038683667218440) (lf 774704907478728732) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 33539064504349) (lf 891811142845382682) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 999883785980477466) (lf 70925010329681) (lf 70925010329681)) (lf 3178765)) (node (node (lf 6509813785) (lf 6346436651858344083484) (lf 6509813785) (lf 6509813785)) (node (lf 581699) (lf 9127460872) (lf 581699) (lf 581699)) (lf 876643) (lf 3539285)) (node (node (lf 1342130966965370924) (lf 8412490009113151242280) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6375989319) (lf 6936714439023520940044) (lf 6375989319) (lf 6375989319)) (lf 2023603) (lf 1035911486507892760)))) (node (node (node (node (lf 155655) (lf 774706006654812190) (lf 155655) (lf 155655)) (node (lf 103915460010125) (lf 8265006130714777223212) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 8781541968785162420236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549861)) (node (node (lf 147337511141389) (lf 1116998270033264704) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466535) (lf 891811141637423112) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 12617121852) (lf 68725718556701) (lf 68725718556701)) (lf 70927023726687)) (node (node (lf 8043618172539877081226) (lf 1026907586123563038) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021021) (lf 108863664291910) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778806341) (lf 1071946878650286116) (lf 6778806341) (lf 6778806341)) (lf 3277089)) (node (node (lf 99517145063587) (lf 7084360458003596869660) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035941177349128326) (lf 7231970428395444469768) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507057823949) (lf 3342701))) (node (node (node (lf 1335443) (lf 810740301231980584) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 7084387492795500675124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104419007622332438) (lf 108861181181966) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 13872528070710259515448)) (node (node (lf 113811198828687) (lf 1135024763170685014) (lf 113811198828687) (lf 113811198828687)) (node (lf 12953526453) (lf 891789700019830796) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811278492) (lf 129755660517446) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841377)) (node (node (lf 103364630364300) (lf 1116994971833925690) (lf 103364630364300) (lf 103364630364300)) (node (lf 8523358271) (lf 5239505895649074839560) (lf 8523358271) (lf 8523358271)) (node (lf 1099004218327990436) (lf 1153029265336959044) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506485)) (node (node (lf 6912548903) (lf 9371909845535072895004) (lf 6912548903) (lf 6912548903)) (node (lf 876611) (lf 8707863076682223829000) (lf 876611) (lf 876611)) (lf 13503516619794991923246) (lf 3416479))) (node (node (node (lf 1006706695) (lf 1008900883859898412) (lf 1006706695) (lf 1006706695)) (node (lf 16174817449) (lf 9371954901322555981888) (lf 16174817449) (lf 16174817449)) (node (lf 15101255833) (lf 882783597659455502) (lf 15101255833) (lf 15101255833)) (lf 2072701)) (node (node (lf 2080579607) (lf 1117019160754192486) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 655411) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 738675006653104154) (lf 140202699612319) (lf 140202699612319)) (lf 9482770506747171700960)) (node (node (lf 122606218043535) (lf 138554572406908) (lf 122606218043535) (lf 122606218043535)) (node (lf 8657575999) (lf 7231763262812585050120) (lf 8657575999) (lf 8657575999)) (node (lf 991335) (lf 1153042459476590672) (lf 991335) (lf 991335)) (lf 3260747)) (node (node (lf 92919941079177) (lf 6862963501421172195358) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925259) (lf 103363488743436) (lf 1925259) (lf 1925259)) (lf 17248952559) (lf 125357412974692))) (node (node (node (lf 92919001325703) (lf 131953476067380) (lf 92919001325703) (lf 92919001325703)) (node (lf 11363716799950966136882) (lf 9372081019704308629600) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8255168603) (lf 8781650056275731136526) (lf 8255168603) (lf 8255168603)) (lf 141304224719069)) (node (node (lf 1269787) (lf 954848892573876252) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 1112511164086730778) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838173) (lf 7305757420083579682852) (lf 8657838173) (lf 8657838173)) (lf 3293453)) (node (node (lf 6510092317) (lf 8412471988117571960860) (lf 6510092317) (lf 6510092317)) (node (lf 1630403) (lf 130851011411976) (lf 1630403) (lf 1630403)) (lf 16846266603) (lf 3539287)) (node (node (lf 4094009381) (lf 9371954888128416448552) (lf 4094009381) (lf 4094009381)) (node (lf 6375989263) (lf 8117306059743079727116) (lf 6375989263) (lf 6375989263)) (lf 1859795) (lf 1143997877564981272)))) (node (node (node (node (lf 548883) (lf 837756401438113822) (lf 548883) (lf 548883)) (node (lf 1062952877763625100) (lf 8265096202707324796972) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1531287650685304900) (lf 1071933684510752780) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16443547829)) (node (node (lf 7526974222789667537028) (lf 1008922874092453972) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2023615) (lf 999897532694511624) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 130854501072956) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358887647)) (node (node (lf 6241361947) (lf 1144001176435408926) (lf 6241361947) (lf 6241361947)) (node (lf 106115557073053) (lf 1112511167039520838) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778560549) (lf 8781650068370359042084) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 125906229469349) (lf 7084387479601361141788) (lf 125906229469349) (lf 125906229469349)) (node (lf 581701) (lf 7305793433487435923464) (lf 581701) (lf 581701)) (lf 139104127590605) (lf 3309935))) (node (node (node (lf 872488965) (lf 963862688562855976) (lf 872488965) (lf 872488965)) (node (lf 12953444521) (lf 9298023803242437673012) (lf 12953444521) (lf 12953444521)) (node (lf 14430134423) (lf 6936669404126758780942) (lf 14430134423) (lf 14430134423)) (lf 2056315)) (node (node (lf 7600842271574581174410) (lf 131956428857440) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12953526441) (lf 1112511163147206668) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 14898937936) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969)) (node (node (lf 990895282651873420) (lf 1135023663994601556) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575611) (lf 6936606350433440595976) (lf 12953575611) (lf 12953575611)) (node (lf 7449927779) (lf 9445732872617296904260) (lf 7449927779) (lf 7449927779)) (lf 3424567)) (node (node (lf 15503532199) (lf 9298167905236374257692) (lf 15503532199) (lf 15503532199)) (node (lf 1679555) (lf 9445804897225986129928) (lf 1679555) (lf 1679555)) (lf 140203907735783) (lf 3441023))) (node (node (node (lf 9597689991) (lf 1116987274916986924) (lf 9597689991) (lf 9597689991)) (node (lf 1080959579624636560) (lf 1080987070099095636) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 16711852185) (lf 8781532962685419290638) (lf 16711852185) (lf 16711852185)) (lf 70926889492541)) (node (node (lf 10671562903) (lf 138554572365948) (lf 10671562903) (lf 10671562903)) (node (lf 1126003273486450842) (lf 14765416540) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 8117414153830718210074) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9482770504547611443392)) (node (node (lf 999903581552459926) (lf 1080987066072563736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575613) (lf 8707502788712033533960) (lf 12953575613) (lf 12953575613)) (node (lf 8120999977) (lf 1153051255569743952) (lf 8120999977) (lf 8120999977)) (lf 3211601)) (node (node (lf 101716168319113) (lf 9371783745845017919518) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758931085) (lf 120955675049996) (lf 13758931085) (lf 13758931085)) (lf 111830139851395718072385586) (lf 756688309610414104))) (node (node (node (lf 6198790635083801870468) (lf 963872584167505978) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 846777897163571364) (lf 1117024664419237990) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16846135515) (lf 108861986488346) (lf 16846135515) (lf 16846135515)) (lf 141304224522429)) (node (node (lf 10404368998033204142098) (lf 1035913685866692636) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723839311917) (lf 1112497970618089508) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821471) (lf 8781496945983028166692) (lf 17248821471) (lf 17248821471)) (lf 3260687)) (node (node (lf 303139) (lf 6641602571436743295004) (lf 303139) (lf 303139)) (node (lf 6778691653) (lf 693629114774667272) (lf 6778691653) (lf 6778691653)) (lf 1941613) (lf 3293533)) (node (node (lf 7315365933) (lf 1080990365681238056) (lf 7315365933) (lf 7315365933)) (node (lf 13893165199) (lf 7305757406889440149516) (lf 13893165199) (lf 13893165199)) (lf 8389599349) (lf 783712106397941788)))) (node (node (node (node (lf 1204357) (lf 1035914785042776094) (lf 1204357) (lf 1204357)) (node (lf 61027123585039) (lf 9298167914032467279916) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510330785989) (lf 8781641047976964751372) (lf 121510330785989) (lf 121510330785989)) (lf 974951)) (node (node (lf 1171471) (lf 1117009265149542484) (lf 1171471) (lf 1171471)) (node (lf 9076653869361316282518) (lf 12013633548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766869) (lf 120959433146436) (lf 139103053766869) (lf 139103053766869)) (lf 140203773386943)) (node (node (lf 4093878285) (lf 131952670801960) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971869) (lf 120954265763920) (lf 139100905971869) (lf 139100905971869)) (node (lf 125909316706469) (lf 8781641074365243818044) (lf 125909316706469) (lf 125909316706469)) (lf 3162411)) (node (node (lf 6641602578041397330052) (lf 9297996768450533867548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581641) (lf 9445615746041636225032) (lf 581641) (lf 581641)) (lf 9298240007368016167084) (lf 3391859))) (node (node (node (lf 4630814725) (lf 131952670761000) (lf 4630814725) (lf 4630814725)) (node (lf 16174817455) (lf 1080969476167958586) (lf 16174817455) (lf 16174817455)) (node (lf 122609976631495) (lf 738668409583337486) (lf 122609976631495) (lf 122609976631495)) (lf 16980599003)) (node (node (lf 9731956873) (lf 1144037459983581280) (lf 9731956873) (lf 9731956873)) (node (lf 16711622825) (lf 98415820800014) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 122060555403356) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926620958785)) (node (node (lf 6375596059) (lf 131956428898400) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 8190984947447971807240) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 1071965570347958342) (lf 131407143297191) (lf 131407143297191)) (lf 3309885)) (node (node (lf 15503581351) (lf 1080990364875931676) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 7305550241306580729868) (lf 1695939) (lf 1695939)) (lf 140203773452463) (lf 86871082819614))) (node (node (node (lf 10134610055) (lf 1008901983371526190) (lf 10134610055) (lf 10134610055)) (node (lf 434227) (lf 1080989269927690336) (lf 434227) (lf 434227)) (node (lf 1117015867253227672) (lf 8707754993589701623822) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 114852675792889672658419772)) (node (node (lf 10671546503) (lf 1144052853146370172) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026797) (lf 15973376110) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 9445615755937240875034) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 2080612377) (lf 7895918118056491204636) (lf 2080612377) (lf 2080612377)) (node (lf 17248559293) (lf 90169080578056) (lf 17248559293) (lf 17248559293)) (node (lf 7449976939) (lf 9445732885811436437596) (lf 7449976939) (lf 7449976939)) (lf 3375445)) (node (node (lf 7181033517) (lf 9371954882630858309662) (lf 7181033517) (lf 7181033517)) (node (lf 5436465223) (lf 6936669403027247153164) (lf 5436465223) (lf 5436465223)) (lf 2007251) (lf 954846693215076376))) (node (node (node (lf 756688309946753158) (lf 1135009370007896122) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1098981675319574692) (lf 806221308240166920) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967070875) (lf 103365099356196) (lf 14967070875) (lf 14967070875)) (lf 139104127525053)) (node (node (lf 87421711769747) (lf 1144000076923781148) (lf 87421711769747) (lf 87421711769747)) (node (lf 95509714830349899919622172) (lf 999902483382517820) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 106993846205060452603936802) (lf 8191237164420267802660) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3408153)) (node (node (lf 1017911383462019235) (lf 8264916049926136627228) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 954875284410613892) (lf 8781343808202534502408) (lf 954875284410613892) (lf 954875284410613892)) (lf 1639378441399517284) (lf 3277151)) (node (node (lf 59926403915789) (lf 1144046258022760488) (lf 59926403915789) (lf 59926403915789)) (node (lf 184724396580942) (lf 882782498147827724) (lf 184724396580942) (lf 184724396580942)) (lf 8389566549) (lf 1008892087766876188))))) (node (node (node (node (node (lf 155653) (lf 1134992877333479452) (lf 155653) (lf 155653)) (node (lf 12684992653) (lf 7084387488397454164012) (lf 12684992653) (lf 12684992653)) (node (lf 14698602707) (lf 891789697402585100) (lf 14698602707) (lf 14698602707)) (lf 16712114405)) (node (node (lf 1155085) (lf 1026926277485690944) (lf 1155085) (lf 1155085)) (node (lf 1515671) (lf 806229004821676040) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 130852890460196) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 8043492070650799079562) (lf 837756401773658142) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021045) (lf 1112497972765573188) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772442787) (lf 8707755005684329529380) (lf 15772442787) (lf 15772442787)) (lf 3326235)) (node (node (lf 55528894341157) (lf 9150368772665060474908) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 8191093033839028895752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104396091627) (lf 3178861))) (node (node (node (lf 1204363) (lf 1144001176099864606) (lf 1204363) (lf 1204363)) (node (lf 16040452239) (lf 1144046258291195948) (lf 16040452239) (lf 16040452239)) (node (lf 1098999269653364932) (lf 84671925010446) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023639)) (node (node (lf 9961593105864873598982) (lf 1035945571368353878) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3825541145) (lf 846775145632071692) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344076) (lf 13288210502) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9408965512754617893054)) (node (node (lf 121506572230797) (lf 1116987275252531244) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298010295745849426076) (lf 1112511168515915868) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008066820260036) (lf 9445624786226239815748) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375413)) (node (node (lf 8412526040113757855876) (lf 9298113862040845713436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 999873890375827464) (lf 745551) (lf 745551)) (lf 1957999) (lf 3187075))) (node (node (node (lf 13221601413) (lf 837764098019508268) (lf 13221601413) (lf 13221601413)) (node (lf 16174817453) (lf 1080987068756918336) (lf 16174817453) (lf 16174817453)) (node (lf 16711868629) (lf 7305757407988951777294) (lf 16711868629) (lf 16711868629)) (lf 16846250171)) (node (node (lf 14161240211) (lf 1135032459752079460) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 13154803780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658223678075989245982) (lf 130857722298476) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 141304224751809)) (node (node (lf 87421577519247) (lf 1117018061578109028) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 5682236760618164142088) (lf 17114325151) (lf 17114325151)) (node (lf 8121016421) (lf 999920069864292432) (lf 8121016421) (lf 8121016421)) (lf 3162439)) (node (node (lf 2751766537) (lf 9298275991627431346204) (lf 2751766537) (lf 2751766537)) (node (lf 1925315) (lf 8781289767206029213708) (lf 1925315) (lf 1925315)) (lf 9372026984762097385646) (lf 102264246198330))) (node (node (node (lf 1122313) (lf 1008905281906409524) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 1144046261780856928) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 8781641049076476379150) (lf 8255152219) (lf 8255152219)) (lf 139105067180221)) (node (node (lf 10268893321) (lf 783712106733486108) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 1112497969947000858) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338129) (lf 1062934181703188506) (lf 6510338129) (lf 6510338129)) (lf 3195149)) (node (node (lf 6510092319) (lf 6420223628153316507676) (lf 6510092319) (lf 6510092319)) (node (lf 680003) (lf 120955406614536) (lf 680003) (lf 680003)) (lf 1007723) (lf 3359063)) (node (node (lf 1342130966965354530) (lf 1080958479843557416) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449731143) (lf 7231862344203410636812) (lf 7449731143) (lf 7449731143)) (lf 2056419) (lf 131951597019160)))) (node (node (node (node (lf 286727) (lf 878296495940796446) (lf 286727) (lf 286727)) (node (lf 130304812884133) (lf 1080969475228434476) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 990868890010124300) (lf 1744981) (lf 1744981)) (lf 16980549845)) (node (node (lf 1206988891270258692) (lf 1135012668542779456) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466519) (lf 1112497968739041288) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 120958896275516) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 115457138711704186634747966)) (node (node (lf 1286173) (lf 131951999713310) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 135802974240838) (lf 106115557138605) (lf 106115557138605)) (node (lf 7852630117) (lf 1153011673150914596) (lf 7852630117) (lf 7852630117)) (lf 3326241)) (node (node (lf 125905424130211) (lf 8264952078723155656732) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575395639430) (lf 7305757404690416893960) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507057823917) (lf 3162479))) (node (node (node (lf 1597603) (lf 837761898996252712) (lf 1597603) (lf 1597603)) (node (lf 11745468585) (lf 1080966177230372916) (lf 11745468585) (lf 11745468585)) (node (lf 12618104422856248573974) (lf 9530114062) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712114361)) (node (node (lf 6420178585566483398790) (lf 1144031962425442390) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416622761) (lf 1112497969007476748) (lf 12416622761) (lf 12416622761)) (node (lf 9298154428528259072156) (lf 130855172161606) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841345)) (node (node (lf 120956816408716) (lf 1135009370343440442) (lf 120956816408716) (lf 120956816408716)) (node (lf 4228341807) (lf 76974940848136) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 8191345268403510935620) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522869)) (node (node (lf 11342766243) (lf 8412724189696705167388) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 8781650052977196253192) (lf 876635) (lf 876635)) (lf 13503584176538449985582) (lf 3441021))) (node (node (node (lf 1543626759) (lf 1026915282369413164) (lf 1543626759) (lf 1543626759)) (node (lf 16174620817) (lf 1117024661869101120) (lf 16174620817) (lf 16174620817)) (node (lf 16711868569) (lf 8117450176030667472910) (lf 16711868569) (lf 16711868569)) (lf 70926889607261)) (node (node (lf 5838675991) (lf 1135033559263707238) (lf 5838675991) (lf 5838675991)) (node (lf 138001528610971) (lf 1466448) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699579551) (lf 8117306067439661121562) (lf 140202699579551) (lf 140202699579551)) (lf 9482770506747171700928)) (node (node (lf 122608365592719) (lf 139654084034686) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575929) (lf 7305550239107557474312) (lf 4362575929) (lf 4362575929)) (node (lf 8121016361) (lf 1062971565098647632) (lf 8121016361) (lf 8121016361)) (lf 3293515)) (node (node (lf 11342766217) (lf 8412490003615593103390) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478226382986) (lf 107761535320076) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 17248952557) (lf 16107307147))) (node (node (node (lf 84122371432581) (lf 1116991672963498036) (lf 84122371432581) (lf 84122371432581)) (node (lf 11363716797751741530148) (lf 1080990369707769956) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376087579) (lf 8781713106670514438158) (lf 6376087579) (lf 6376087579)) (lf 141304224719037)) (node (node (lf 32437673631771) (lf 963856091828633628) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221977629) (lf 1062947928685772826) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838161) (lf 846766895268331556) (lf 8657838161) (lf 8657838161)) (lf 3326221)) (node (node (lf 6510092313) (lf 8486258964412544385052) (lf 6510092313) (lf 6510092313)) (node (lf 1728707) (lf 6051225685288554807304) (lf 1728707) (lf 1728707)) (lf 16040943843) (lf 3178845)) (node (node (lf 3020201997) (lf 8486529186987256873000) (lf 3020201997) (lf 3020201997)) (node (lf 7449731087) (lf 8191093036038052151308) (lf 7449731087) (lf 7449731087)) (lf 1859763) (lf 711654512359882780)))) (node (node (node (node (lf 548899) (lf 837756396606275614) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 9298113870836938735660) (lf 1433647) (lf 1433647)) (node (lf 1531287651155091524) (lf 1152998479011381260) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16443416757)) (node (node (lf 7527046280383705464964) (lf 1026937272601968724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1368215) (lf 1112518859460280328) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 140750105870396) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358887615)) (node (node (lf 33537051025421) (lf 774711504548495400) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472877) (lf 1062958375723958342) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162274341) (lf 7305793462074738245692) (lf 59930162274341) (lf 59930162274341)) (lf 3326245)) (node (node (lf 125905424130181) (lf 8264979100320919928860) (lf 125905424130181) (lf 125905424130181)) (node (lf 4765294601) (lf 882780299124572168) (lf 4765294601) (lf 4765294601)) (lf 139104127590573) (lf 3342703))) (node (node (node (lf 2483101701) (lf 1008898684836642856) (lf 2483101701) (lf 2483101701)) (node (lf 11745435793) (lf 9371810779537410097204) (lf 11745435793) (lf 11745435793)) (node (lf 14967038151) (lf 7231817309306648477710) (lf 14967038151) (lf 14967038151)) (lf 8389615675)) (node (node (lf 7600842271574514024582) (lf 131956428505155) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526425) (lf 1071955127001006092) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 15838576720) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590881)) (node (node (lf 120958896808076) (lf 1008923973939626070) (lf 120958896808076) (lf 120958896808076)) (node (lf 12953575599) (lf 7231754255613330292744) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 990900775847329862) (lf 7449927751) (lf 7449927751)) (lf 3522871)) (node (node (lf 11745419427) (lf 9371954881531346681884) (lf 11745419427) (lf 11745419427)) (node (lf 1794253) (lf 78074720927756) (lf 1794253) (lf 1794253)) (lf 132507192058063) (lf 83572548526104))) (node (node (node (lf 10134560903) (lf 1144008872681259052) (lf 10134560903) (lf 10134560903)) (node (lf 1080969475363537040) (lf 1144046260975550548) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 16711950489) (lf 891790796914212878) (lf 16711950489) (lf 16711950489)) (lf 70926889361469)) (node (node (lf 10268893319) (lf 139654083993726) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 14899634270) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 7305793443383040573466) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482761497348356702400)) (node (node (lf 999903581552459918) (lf 1144046256949018648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197744829) (lf 8781289765007005958152) (lf 141300197744829) (lf 141300197744829)) (node (lf 827433) (lf 1153052355081388112) (lf 827433) (lf 827433)) (lf 3260753)) (node (node (lf 12416524425) (lf 8265006123018195828766) (lf 12416524425) (lf 12416524425)) (node (lf 15906611405) (lf 122055186694156) (lf 15906611405) (lf 15906611405)) (lf 2023669) (lf 774702708119928856))) (node (node (node (lf 684626317392527492) (lf 1008908580441292858) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 9002857885867424759972) (lf 1135043461646352504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853147) (lf 10335420442) (lf 14832853147) (lf 14832853147)) (lf 139104664527069)) (node (node (lf 10404369013426501156891) (lf 131951865495580) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661785629) (lf 999897534573559844) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248821469) (lf 7305793448880598712356) (lf 17248821469) (lf 17248821469)) (lf 3293455)) (node (node (lf 811043) (lf 6862963500321660567580) (lf 811043) (lf 811043)) (node (lf 11953940565910645915652) (lf 8117261021547782684680) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68726792478821) (lf 3342685)) (node (node (lf 7315234829) (lf 9150620980841263448104) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 8117414146134136815628) (lf 16040845519) (lf 16040845519)) (lf 8121131093) (lf 810733704162213916)))) (node (node (node (node (lf 1335429) (lf 131951999672350) (lf 1335429) (lf 1335429)) (node (lf 11745419407) (lf 9371954890327439704108) (lf 11745419407) (lf 11745419407)) (node (lf 14832804037) (lf 9445723834631716569100) (lf 14832804037) (lf 14832804037)) (lf 974935)) (node (node (lf 1215997190170861574) (lf 1135023663659057236) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515577) (lf 16577036300) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 122058944790596) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099734106334)) (node (node (lf 6241361933) (lf 1116985076229275688) (lf 6241361933) (lf 6241361933)) (node (lf 139100905906333) (lf 135804450734160) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079493) (lf 891820483728162884) (lf 134706081079493) (lf 134706081079493)) (lf 3195179)) (node (node (lf 8412526040113757855906) (lf 8265006121918684200988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 663621) (lf 891787498379329544) (lf 663621) (lf 663621)) (lf 8855504637150434525356) (lf 3539315))) (node (node (node (lf 9463472261) (lf 1116985075893731368) (lf 9463472261) (lf 9463472261)) (node (lf 16174669969) (lf 9298023806540972556346) (lf 16174669969) (lf 16174669969)) (node (lf 118211661586583) (lf 8117306060842591354894) (lf 118211661586583) (lf 118211661586583)) (lf 16980598971)) (node (node (lf 9731940489) (lf 1144037459110920259) (lf 9731940489) (lf 9731940489)) (node (lf 16711622809) (lf 12013748250) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 129757136912476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002361)) (node (node (lf 2080563215) (lf 1135030261064368224) (lf 2080563215) (lf 2080563215)) (node (lf 12819325087) (lf 8707493781512778776584) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846534) (lf 1153030364848586822) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3350935)) (node (node (lf 15503515783) (lf 9150620974244193681436) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 639588118269378572) (lf 1794255) (lf 1794255)) (lf 9372026984762366017742) (lf 107212988088350))) (node (node (node (lf 11208351879) (lf 131953073414190) (lf 11208351879) (lf 11208351879)) (node (lf 483379) (lf 9150612004428334268512) (lf 483379) (lf 483379)) (node (lf 136354475966616) (lf 990869989521752078) (lf 136354475966616) (lf 136354475966616)) (lf 114852565098911132447113276)) (node (node (lf 14429708439) (lf 702645114417414168) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026781) (lf 806234503587856410) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051153) (lf 891797393983979546) (lf 53332690051153) (lf 53332690051153)) (lf 3514795)) (node (node (lf 4362330141) (lf 8264852999531353325596) (lf 4362330141) (lf 4362330141)) (node (lf 17248559289) (lf 103363220307976) (lf 17248559289) (lf 17248559289)) (node (lf 8255283307) (lf 8781713150650979549278) (lf 8255283307) (lf 8255283307)) (lf 3391829)) (node (node (lf 7181131821) (lf 1144046257351671838) (lf 7181131821) (lf 7181131821)) (node (lf 6376005711) (lf 693631313797922828) (lf 6376005711) (lf 6376005711)) (lf 2007219) (lf 963853892469833752))) (node (node (node (lf 756688309946753156) (lf 1144016569262653498) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 93696104730989123072213014) (lf 1112466082901360648) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 107763145932836) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131228)) (node (node (lf 102815008792731) (lf 756691608480841758) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557187765) (lf 1112511166368432188) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 8781532974780047196196) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 1351717) (lf 1080958479038251036) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 9445426594857286320136) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1639370194860933164) (lf 3293535)) (node (node (lf 59927477723149) (lf 6862999537914772619308) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839167571) (lf 8117450174931155845132) (lf 5839167571) (lf 5839167571)) (lf 8389566517) (lf 1026906486276390940))))) (node (node (node (node (node (lf 286725) (lf 1144000076588236828) (lf 286725) (lf 286725)) (node (lf 15906349229) (lf 1080966176693501996) (lf 15906349229) (lf 15906349229)) (node (lf 14430134419) (lf 8117459182130410602508) (lf 14430134419) (lf 14430134419)) (lf 16712114389)) (node (node (lf 147336437276676) (lf 1035933476740448320) (lf 147336437276676) (lf 147336437276676)) (node (lf 2023609) (lf 846775145363636232) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 107764756545596) (lf 53332555767837) (lf 53332555767837)) (lf 9445872510601273245884)) (node (node (lf 8043618172539944263818) (lf 963857191340261406) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399599773) (lf 135802840023108) (lf 103916399599773) (lf 103916399599773)) (node (lf 8634112179769926238370) (lf 990882084149657636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178785)) (node (node (lf 88255274378863047984037892) (lf 9297942725255005323292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865442498) (lf 8707601867903835865096) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139104127639781) (lf 3195245))) (node (node (node (lf 1335435) (lf 774711504212951080) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 1080987067548958766) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 103363622961166) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 96217938927759) (lf 131955757768790) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 1112496869495832588) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 120959567364166) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2105473)) (node (node (lf 121508719730843) (lf 1116988374764159022) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808193998979228) (lf 1062971569863491678) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008066820260004) (lf 990899676335702084) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391797)) (node (node (lf 1368103) (lf 8265105201110486532124) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 1062924286098538504) (lf 876623) (lf 876623)) (lf 69826438324271) (lf 3219847))) (node (node (node (lf 13221798021) (lf 864785695783780396) (lf 13221798021) (lf 13221798021)) (node (lf 16174653585) (lf 9150593972437638709312) (lf 16174653585) (lf 16174653585)) (node (lf 14430150809) (lf 8117414147233648443406) (lf 14430150809) (lf 14430150809)) (lf 16846119099)) (node (node (lf 945853788618670227) (lf 1144039659006836836) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105016045559963) (lf 13289021510) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 6936714446720102334490) (lf 140202833862815) (lf 140202833862815)) (lf 141303956250817)) (node (node (lf 105014032031887) (lf 131956831551590) (lf 105014032031887) (lf 105014032031887)) (node (lf 9371810785588751483038) (lf 6051171642093026263048) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 843877) (lf 1062970465587003472) (lf 843877) (lf 843877)) (lf 3162443)) (node (node (lf 10920724715757726105608) (lf 6346436652957855711262) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 84671790792716) (lf 1925339) (lf 1925339)) (lf 141303419363565) (lf 105562781081664))) (node (node (node (lf 2751668233) (lf 1026919680415924276) (lf 2751668233) (lf 2751668233)) (node (lf 1482805) (lf 9298276029010826690656) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 9445723835731228196878) (lf 6241869851) (lf 6241869851)) (lf 139105067049149)) (node (node (lf 12416393353) (lf 810733704497758236) (lf 12416393353) (lf 12416393353)) (node (lf 33539064438813) (lf 135800021450778) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838175) (lf 1153006175592775706) (lf 8657838175) (lf 8657838175)) (lf 3244301)) (node (node (lf 4362313753) (lf 6862945485923151052828) (lf 4362313753) (lf 4362313753)) (node (lf 811075) (lf 122054918258696) (lf 811075) (lf 811075)) (lf 16040960235) (lf 3408215)) (node (node (lf 1342130966965370914) (lf 1080980470076440616) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5302181903) (lf 7305649320498383061004) (lf 5302181903) (lf 5302181903)) (lf 2056403) (lf 1116976279800709144)))) (node (node (node (node (lf 548871) (lf 783713205909569566) (lf 548871) (lf 548871)) (node (lf 130303739076749) (lf 9298023798844391161900) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509879364) (lf 999876089399083020) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980549813)) (node (node (lf 95118293082253) (lf 1144019867797536832) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564839) (lf 135798813491208) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 122058407919676) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 115457138711704186634616894)) (node (node (lf 1946378253) (lf 1116979578671136798) (lf 1946378253) (lf 1946378253)) (node (lf 106115557138589) (lf 1112510067527876678) (lf 106115557138589) (lf 106115557138589)) (node (lf 7315693637) (lf 8191345250811324891172) (lf 7315693637) (lf 7315693637)) (lf 3178789)) (node (node (lf 125906229436579) (lf 1080962877084827676) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 8117414143935113560072) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104396091597) (lf 3260783))) (node (node (node (lf 7158066364012550996100) (lf 864783496760524840) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953444525) (lf 9297996781644673400884) (lf 12953444525) (lf 12953444525)) (node (lf 14967038163) (lf 120955809267726) (lf 14967038163) (lf 14967038163)) (lf 17249018041)) (node (node (lf 7600770206283894702214) (lf 1026943869671735392) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622745) (lf 98415686582284) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 140750776959046) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023808609)) (node (node (lf 120958896808090) (lf 131954281414720) (lf 120958896808090) (lf 120958896808090)) (node (lf 4228341791) (lf 5682227753418909384712) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820014244) (lf 8781641078763290329156) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359031)) (node (node (lf 11745435815) (lf 1080987066340999196) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972610) (lf 8781713103371979554824) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 13503584176538181550126) (lf 3383707))) (node (node (node (lf 2617368583) (lf 1035922481624170540) (lf 2617368583) (lf 2617368583)) (node (lf 16174817425) (lf 1135039060378615872) (lf 16174817425) (lf 16174817425)) (node (lf 16711950549) (lf 8191237152325639897102) (lf 16711950549) (lf 16711950549)) (lf 68727732019293)) (node (node (lf 5838725143) (lf 1144040758518464614) (lf 5838725143) (lf 5838725143)) (node (lf 855787295844221082) (lf 974928) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 8191093043734633545754) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9482770506747171569856)) (node (node (lf 855771350710796430) (lf 1080949682676662296) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8657575997) (lf 639585919246123016) (lf 8657575997) (lf 8657575997)) (node (lf 843817) (lf 1071978764487606352) (lf 843817) (lf 843817)) (lf 3342667)) (node (node (lf 12416524453) (lf 1080958479172468766) (lf 12416524453) (lf 12416524453)) (node (lf 14832738501) (lf 108861046964236) (lf 14832738501) (lf 14832738501)) (lf 140753663541484) (lf 136349106659448))) (node (node (node (lf 92918464454789) (lf 1144013270727770164) (lf 92918464454789) (lf 92918464454789)) (node (lf 103916265447589) (lf 9150621013826612281444) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967087323) (lf 90170288537626) (lf 14967087323) (lf 14967087323)) (lf 141304224653533)) (node (node (lf 50031738724379) (lf 1008892088102420508) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311925) (lf 1112496871106445348) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321437) (lf 8117414159328276348964) (lf 15101321437) (lf 15101321437)) (lf 3162383)) (node (node (lf 1297089471254331416) (lf 1080956280014962716) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1859779) (lf 7231817306008113594376) (lf 1859779) (lf 1859779)) (lf 16846282987) (lf 3195229)) (node (node (lf 7315234853) (lf 1080989266169593896) (lf 7315234853) (lf 7315234853)) (node (lf 14966972615) (lf 8781388846397831544844) (lf 14966972615) (lf 14966972615)) (lf 9224480056518695862450) (lf 756690508633669660)))) (node (node (node (node (lf 1106053) (lf 864777999202385950) (lf 1106053) (lf 1106053)) (node (lf 4228243471) (lf 1080987067414741036) (lf 4228243471) (lf 4228243471)) (node (lf 14832804051) (lf 8191345237617185357836) (lf 14832804051) (lf 14832804051)) (lf 991351)) (node (node (lf 7527046286980976582794) (lf 1035944471856726100) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2023591) (lf 1153019920025387016) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 108864805060676) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 140204578824415)) (node (node (lf 51129237069837) (lf 783718703803252776) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472861) (lf 1112519963132674118) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681093) (lf 8117450201319434911804) (lf 130307497681093) (lf 130307497681093)) (lf 3375401)) (node (node (lf 125906229502117) (lf 1080966175619760156) (lf 125906229502117) (lf 125906229502117)) (node (lf 663623) (lf 8191237149027105013768) (lf 663623) (lf 663623)) (lf 130307497500845) (lf 3482023))) (node (node (node (lf 2483134469) (lf 1026913083346157608) (lf 2483134469) (lf 2483134469)) (node (lf 16174669993) (lf 1080987067951611956) (lf 16174669993) (lf 16174669993)) (node (lf 14967038103) (lf 693632413309550606) (lf 14967038103) (lf 14967038103)) (lf 17114833147)) (node (node (lf 79724190736521) (lf 1117015862219309152) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711688377) (lf 1153019920293822476) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 15972810832) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590849)) (node (node (lf 1302559) (lf 1144031962760986710) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 630578719991365640) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 999907975236288582) (lf 131407143526599) (lf 131407143526599)) (lf 3440955)) (node (node (lf 15503515811) (lf 1080989265364287516) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 6051171644292049518604) (lf 1925325) (lf 1925325)) (lf 132507192058031) (lf 85771571781660))) (node (node (node (lf 11208302727) (lf 864786795295408174) (lf 11208302727) (lf 11208302727)) (node (lf 1080969475363504272) (lf 1080987070233313366) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 136354475983060) (lf 8117459183229922230286) (lf 136354475983060) (lf 136354475983060)) (lf 68727329366109)) (node (node (lf 10671546515) (lf 1135043454868357240) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 15839158380) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 882790194729222170) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3318163)) (node (node (lf 999903581552427150) (lf 6346391615862070296604) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17248559295) (lf 9445372551661757775880) (lf 17248559295) (lf 17248559295)) (node (lf 991273) (lf 8707863122861712195676) (lf 991273) (lf 991273)) (lf 3293521)) (node (node (lf 828755251310133384) (lf 1080969474288910366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832738445) (lf 130851279847436) (lf 14832738445) (lf 14832738445)) (lf 2056437) (lf 810731505138958360))) (node (node (node (lf 756683911430455428) (lf 131953878720570) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1098981675520925874) (lf 1144050660901109880) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967070931) (lf 120956614574106) (lf 14967070931) (lf 14967070931)) (lf 139104664527037)) (node (node (lf 10404369013426366930962) (lf 1116978479159509020) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570810925) (lf 1062947929356861476) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589668572) (lf 882795692287361060) (lf 140752589668572) (lf 140752589668572)) (lf 3326223)) (node (node (lf 11208532131) (lf 7084324429206577840156) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 8191047997842755108872) (lf 125908377247941) (lf 125908377247941)) (lf 68726792478765) (lf 3162463)) (node (node (lf 33538124849165) (lf 1117024660258488360) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972559) (lf 8781496932788888633356) (lf 14966972559) (lf 14966972559)) (lf 8121131061) (lf 837755301926486044)))) (node (node (node (node (lf 1138823) (lf 131954482855966) (lf 1138823) (lf 1138823)) (node (lf 16040452263) (lf 9150611975841031946284) (lf 16040452263) (lf 16040452263)) (node (lf 16443482325) (lf 8707863078881247084556) (lf 16443482325) (lf 16443482325)) (lf 2040055)) (node (node (lf 1216014782356905990) (lf 1144030862913814612) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3825639465) (lf 738667308125552652) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 129755526299716) (lf 123709890928797) (lf 123709890928797)) (lf 9445881521099734106302)) (node (node (lf 6241624093) (lf 1008900884195442732) (lf 6241624093) (lf 6241624093)) (node (lf 7084401006900703232156) (lf 135805524607056) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079461) (lf 8117459212916736180292) (lf 134706081079461) (lf 134706081079461)) (lf 3244331)) (node (node (lf 8412490009117514285188) (lf 9298023790048298139676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436383241) (lf 8117459179931387346952) (lf 5436383241) (lf 5436383241)) (lf 9298240007368015970476) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1134999474403246120) (lf 11074084997) (lf 11074084997)) (node (lf 11611218065) (lf 1080987068354265146) (lf 11611218065) (lf 11611218065)) (node (lf 122609976533143) (lf 8191093037137563779086) (lf 122609976533143) (lf 122609976533143)) (lf 17114816747)) (node (node (lf 79724123619464) (lf 1035953267949748324) (lf 79724123619464) (lf 79724123619464)) (node (lf 9150449853405299277976) (lf 16577151002) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664186910) (lf 130856648556636) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 141304359002305)) (node (node (lf 4228112399) (lf 1144037460319125600) (lf 4228112399) (lf 4228112399)) (node (lf 17114325179) (lf 8781280757807751200776) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846502) (lf 8191345269503022563398) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 1117024659453181980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 8117206980551277395980) (lf 1925327) (lf 1925327)) (lf 9372026984762366017710) (lf 92368641548328))) (node (node (node (lf 13355835527) (lf 1116988374428614702) (lf 13355835527) (lf 13355835527)) (node (lf 1482931) (lf 9371972933313251541088) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 999877188910710798) (lf 1794139) (lf 1794139)) (lf 141304224768221)) (node (node (lf 7895918115861830975622) (lf 711654512695427100) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 846775146571595802) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 8117459189826991996954) (lf 70925010329693) (lf 70925010329693)) (lf 3547567)) (node (node (lf 6509813789) (lf 1080950782456741916) (lf 6509813789) (lf 6509813789)) (node (lf 1153027620231151800) (lf 107761266884616) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 893035) (lf 3424597)) (node (node (lf 1342104577880981538) (lf 9372080983420424912926) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449747535) (lf 8117261023746805940236) (lf 7449747535) (lf 7449747535)) (lf 2056439) (lf 1008889888743620632))) (node (node (node (lf 1155211) (lf 954868683447631936) (lf 1155211) (lf 1155211)) (node (lf 1515699) (lf 1112467182413004808) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 108862657576996) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131196)) (node (node (lf 120407194837147) (lf 774706006990356510) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557187741) (lf 891820483057057843) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772459235) (lf 9445615761434799013924) (lf 15772459235) (lf 15772459235)) (lf 3195163)) (node (node (lf 29140078370853) (lf 9150359765465805717532) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 6936714436824497684488) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1639378441399517228) (lf 3318163)) (node (node (lf 12684992677) (lf 7084360466799689891884) (lf 12684992677) (lf 12684992677)) (node (lf 14430150867) (lf 8191237151226128269324) (lf 14430150867) (lf 14430150867)) (lf 7852564533) (lf 1035913685531148316))))) (node (node (node (node (node (lf 548869) (lf 756691608145297438) (lf 548869) (lf 548869)) (node (lf 15906218125) (lf 9297996777246626889772) (lf 15906218125) (lf 15906218125)) (node (lf 14698569875) (lf 8707754992490189996044) (lf 14698569875) (lf 14698569875)) (lf 16712114357)) (node (node (lf 147337511018500) (lf 131954281373760) (lf 147337511018500) (lf 147337511018500)) (node (lf 1564851) (lf 882803942382665736) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 108864268189756) (lf 68725987057693) (lf 68725987057693)) (lf 2089087)) (node (node (lf 8043618171440365453450) (lf 1008893187614048286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021037) (lf 1071964475467087940) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 999889283538616356) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 88255274414894044026257412) (lf 6862999529118679597084) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963883583311200390) (lf 8781388844198808289288) (lf 963883583311200390) (lf 963883583311200390)) (lf 139104396091621) (lf 3309933))) (node (node (node (lf 1597579) (lf 783718703467708456) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 1144046258425413678) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248672278) (lf 107761669537806) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658034745)) (node (node (lf 113811198713999) (lf 1117010364661170262) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639513) (lf 891789696731340812) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 122059079008326) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841401)) (node (node (lf 121508719730829) (lf 1008908580776837178) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592315) (lf 1153057309192093790) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 999906875724660804) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424565)) (node (node (lf 3154452519) (lf 1080981568782778396) (lf 3154452519) (lf 3154452519)) (node (lf 745539) (lf 1152996279988125704) (lf 745539) (lf 745539)) (lf 13503584176538450182222) (lf 3391869))) (node (node (node (lf 1105927) (lf 954857688331354156) (lf 1105927) (lf 1105927)) (node (lf 12953395345) (lf 9298167925027583557696) (lf 12953395345) (lf 12953395345)) (node (lf 16711950551) (lf 7305793436785970806798) (lf 16711950551) (lf 16711950551)) (lf 9372081034554964132026)) (node (node (lf 1237015) (lf 131956831510630) (lf 1237015) (lf 1237015)) (node (lf 138001528627387) (lf 16577511494) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612375) (lf 7231862351899992031258) (lf 140202699612375) (lf 140202699612375)) (lf 141303419248833)) (node (node (lf 122606218076303) (lf 136355549151352) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 6936615357632695353352) (lf 1581121) (lf 1581121)) (node (lf 6913040425) (lf 1071977664975962192) (lf 6913040425) (lf 6913040425)) (lf 3195211)) (node (node (lf 11342766245) (lf 6641602572536254922782) (lf 11342766245) (lf 11342766245)) (node (lf 1794187) (lf 90169349013516) (lf 1794187) (lf 1794187)) (lf 16175194349) (lf 123154967126112))) (node (node (node (lf 84122371432583) (lf 1035926879670681652) (lf 84122371432583) (lf 84122371432583)) (node (lf 93091568025198314593337380) (lf 9372063005305799114848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087635) (lf 8707863079980758712334) (lf 6376087635) (lf 6376087635)) (lf 141304224719085)) (node (node (lf 101165338640520) (lf 837755302262030364) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860077) (lf 999897533902471194) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 7231970443788607258660) (lf 6510321745) (lf 6510321745)) (lf 3260685)) (node (node (lf 6509797401) (lf 8264898035527627112476) (lf 6509797401) (lf 6509797401)) (node (lf 1614019) (lf 129751499767816) (lf 1614019) (lf 1614019)) (lf 15906726115) (lf 3424599)) (node (node (lf 1417261) (lf 1080987067146305576) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 738667310071709708) (lf 7449862223) (lf 7449862223)) (lf 2056371) (lf 1134990678310223896)))) (node (node (node (node (lf 286739) (lf 810734803673841694) (lf 286739) (lf 286739)) (node (lf 130304812884109) (lf 9371810775139363586092) (lf 130304812884109) (lf 130304812884109)) (node (lf 1531274456545771588) (lf 1062926485121794060) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 16443547861)) (node (node (lf 6346382602072256233604) (lf 963886877818667092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1564823) (lf 990890333439754248) (lf 1564823) (lf 1564823)) (node (lf 105181121531399715726983196) (lf 129754989428796) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 141304358985967)) (node (node (lf 4093878299) (lf 1134993977180651550) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472885) (lf 999907980940656710) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693605) (lf 8781641061171104284708) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 125905692598437) (lf 9297969746852769595420) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436399685) (lf 8781496930589865377800) (lf 5436399685) (lf 5436399685)) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 1089541) (lf 954855489308098600) (lf 1089541) (lf 1089541)) (node (lf 11745468561) (lf 1080969475765305396) (lf 11745468561) (lf 11745468561)) (node (lf 14430134471) (lf 129751902421006) (lf 14430134471) (lf 14430134471)) (lf 1153058410315284664)) (node (node (lf 7600842263877932630150) (lf 1035951068926492768) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622837) (lf 990890333708189708) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 14764703824) (lf 1826911) (lf 1826911)) (lf 70927023808577)) (node (node (lf 990895282651873420) (lf 1008922874427998292) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 6051162634893771505672) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 8781650085962545086532) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 11342766215) (lf 9150593952646429409308) (lf 11342766215) (lf 11342766215)) (node (lf 1695949) (lf 9445795890026731372552) (lf 1695949) (lf 1695949)) (lf 132507192090855) (lf 3408255))) (node (node (node (lf 4764852231) (lf 131952939196460) (lf 4764852231) (lf 4764852231)) (node (lf 1080969475363537064) (lf 1144046259633373248) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 15101239449) (lf 8707745986390446866446) (lf 15101239449) (lf 15101239449)) (lf 70926889492573)) (node (node (lf 10268893331) (lf 136355549110392) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065261234) (lf 2023504) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 7231970438291049119770) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9482770506746634698944)) (node (node (lf 999886538786652302) (lf 1080950782188306456) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8657575993) (lf 8190993954647226564616) (lf 8657575993) (lf 8657575993)) (node (lf 991333) (lf 1071986461069115472) (lf 991333) (lf 991333)) (lf 3178833)) (node (node (lf 11342749833) (lf 9371720695450234617886) (lf 11342749833) (lf 11342749833)) (node (lf 15906480325) (lf 9395896332) (lf 15906480325) (lf 15906480325)) (lf 958547) (lf 138548129915004))) (node (node (node (lf 92919001391241) (lf 864793392365174842) (lf 92919001391241) (lf 92919001391241)) (node (lf 134702859460773) (lf 1117024664285020260) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853203) (lf 103364428267546) (lf 14832853203) (lf 14832853203)) (lf 141304224653501)) (node (node (lf 10404224882845128286226) (lf 1026906486611935260) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221912093) (lf 891811143516471332) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490653) (lf 8707709969688055742500) (lf 141302345490653) (lf 141302345490653)) (lf 3211535)) (node (node (lf 1297089473536049180) (lf 9150341751067296202780) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1613893) (lf 7305604282303086018568) (lf 1613893) (lf 1613893)) (lf 1126030764565946594) (lf 3277149)) (node (node (lf 4094009357) (lf 9150611973642008690728) (lf 4094009357) (lf 4094009357)) (node (lf 16040714439) (lf 7231970430594467725324) (lf 16040714439) (lf 16040714439)) (lf 2007157) (lf 774704907143184412)))) (node (node (node (node (lf 1138821) (lf 1008893187278503966) (lf 1138821) (lf 1138821)) (node (lf 7449468943) (lf 9150593961442522431532) (lf 7449468943) (lf 7449468943)) (node (lf 14295916741) (lf 8707854071681992327180) (lf 14295916741) (lf 14295916741)) (lf 1040503)) (node (node (lf 7527046286980775231620) (lf 131955623551060) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2023575) (lf 806222408020246540) (lf 2023575) (lf 2023575)) (node (lf 139103322218715) (lf 13153992772) (lf 139103322218715) (lf 139103322218715)) (lf 140204578824383)) (node (node (lf 51131384569883) (lf 837761899331797032) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971885) (lf 120952453726259) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 8117459208518689669180) (lf 130307497681061) (lf 130307497681061)) (lf 3457321)) (node (node (lf 125906229436549) (lf 9150422815860589019164) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436399625) (lf 8781532959386884407304) (lf 5436399625) (lf 5436399625)) (lf 9298240007368016167116) (lf 3359091))) (node (node (node (lf 4630618117) (lf 1035920282600914984) (lf 4630618117) (lf 4630618117)) (node (lf 12953444497) (lf 1144046258828066868) (lf 12953444497) (lf 12953444497)) (node (lf 14430036119) (lf 7231862345302922264590) (lf 14430036119) (lf 14430036119)) (lf 16980599019)) (node (node (lf 9731956877) (lf 1135030260728823904) (lf 9731956877) (lf 9731956877)) (node (lf 12416524441) (lf 12013649934) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 17180917840) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 2080595983) (lf 1026943870007279712) (lf 2080595983) (lf 2080595983)) (node (lf 17114341567) (lf 8117197971152999383048) (lf 17114341567) (lf 17114341567)) (node (lf 127008828350631) (lf 1062958370958999622) (lf 127008828350631) (lf 127008828350631)) (lf 3522875)) (node (node (lf 11745419399) (lf 9150611967044938924060) (lf 11745419399) (lf 11745419399)) (node (lf 1679499) (lf 7231763265011608305676) (lf 1679499) (lf 1679499)) (lf 140203907735727) (lf 86871083409438))) (node (node (node (lf 13355786375) (lf 963865987097739310) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475229286544) (lf 1144046261109768278) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 123159665344664) (lf 8191246159524894654478) (lf 123159665344664) (lf 123159665344664)) (lf 68726792364093)) (node (node (lf 14429642899) (lf 1144050654123114616) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 16577822828) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 8191237158922709663770) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3416479)) (node (node (lf 8191210140077751713934) (lf 6862900449926877265948) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559225) (lf 84671522357256) (lf 12953559225) (lf 12953559225)) (node (lf 1925227) (lf 8781650099156684619868) (lf 1925227) (lf 1925227)) (lf 3342673)) (node (node (lf 3959808045) (lf 1080987066475216926) (lf 3959808045) (lf 3959808045)) (node (lf 15906480269) (lf 140746884644876) (lf 15906480269) (lf 15906480269)) (lf 2007267) (lf 864774700667502616))) (node (node (node (lf 756688309476966532) (lf 1116994971498381370) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1098979476296319140) (lf 1144052859924365436) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846151899) (lf 122056126218266) (lf 16846151899) (lf 16846151899)) (lf 139104664395965)) (node (node (lf 10404369013426501148690) (lf 1134992877669023772) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570745373) (lf 891816092325429308) (lf 68723570745373) (lf 68723570745373)) (node (lf 6913040483) (lf 8117450188125295378468) (lf 6913040483) (lf 6913040483)) (lf 3375385)) (node (node (lf 15235063971) (lf 7822194192156302082076) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839618) (lf 8707556831907562078216) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 68726792429613) (lf 3211615)) (node (node (lf 59927477723173) (lf 1135039058768003112) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040714383) (lf 7305793435686459179020) (lf 16040714383) (lf 16040714383)) (lf 8389566565) (lf 864776899690758172)))) (node (node (node (node (lf 1204359) (lf 1116979578335592478) (lf 1204359) (lf 1204359)) (node (lf 12819226767) (lf 1117024660526923820) (lf 12819226767) (lf 12819226767)) (node (lf 16443416773) (lf 8781650055176219508748) (lf 16443416773) (lf 16443416773)) (lf 2089207)) (node (node (lf 1216014783430647814) (lf 1008923973604081750) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825639449) (lf 806234502648332300) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 130855037943876) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099733975230)) (node (node (lf 51131384569869) (lf 1026915282704957484) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401697964) (lf 135805658841168) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497435301) (lf 8191246189211708604484) (lf 130307497435301) (lf 130307497435301)) (lf 3309867)) (node (node (lf 8412526037914533249156) (lf 9371810766343270563868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565257) (lf 8191246156226359771144) (lf 565257) (lf 565257)) (lf 9298226494919463764140) (lf 3449251))) (node (node (node (lf 13221568645) (lf 1144006673658003496) (lf 13221568645) (lf 13221568645)) (node (lf 16174653609) (lf 1144046259230720058) (lf 16174653609) (lf 16174653609)) (node (lf 9076798001593970114710) (lf 8707601871202370748430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114816731)) (node (node (lf 10403111059) (lf 131956697292900) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 12013830180) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 140752253354076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358969537)) (node (node (lf 6375596047) (lf 1035953268285292644) (lf 6375596047) (lf 6375596047)) (node (lf 12819226783) (lf 9445363544462503018504) (lf 12819226783) (lf 12819226783)) (node (lf 1108012517094375590) (lf 8707854103567829532742) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3195205)) (node (node (lf 1384489) (lf 1135039057962696732) (lf 1384489) (lf 1384489)) (node (lf 1695883) (lf 8190993956846249820172) (lf 1695883) (lf 1695883)) (lf 8855513644349823500462) (lf 94567664803884))) (node (node (node (lf 13355901063) (lf 864790093830291508) (lf 13355901063) (lf 13355901063)) (node (lf 1532083) (lf 1117024664016584800) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 8191345238716696985614) (lf 6376104027) (lf 6376104027)) (lf 141304224768189)) (node (node (lf 1253401) (lf 756690508969213980) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 882803943590625306) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338141) (lf 990876586591518746) (lf 6510338141) (lf 6510338141)) (lf 3383707)) (node (node (lf 4362330137) (lf 9371657643955939688476) (lf 4362330137) (lf 4362330137)) (node (lf 565315) (lf 108860778528776) (lf 565315) (lf 565315)) (lf 909419) (lf 3490133)) (node (node (lf 1342130966160048162) (lf 8264916056523206393896) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436465167) (lf 8191048000041778364428) (lf 5436465167) (lf 5436465167)) (lf 2023651) (lf 1026904287253135384))) (node (node (node (lf 1171595) (lf 963875882702389312) (lf 1171595) (lf 1171595)) (node (lf 1564857) (lf 12013600776) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 11006509092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345000124)) (node (node (lf 120407194820755) (lf 783713206245113886) (lf 120407194820755) (lf 120407194820755)) (node (lf 139101174472891) (lf 891820490371940420) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772475619) (lf 891802891542118436) (lf 15772475619) (lf 15772475619)) (lf 3277083)) (node (node (lf 55528357437477) (lf 9297933718055750565916) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 7231862342004387381256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13429788191944845590572) (lf 3342687)) (node (node (lf 11611185293) (lf 1080962878158569516) (lf 11611185293) (lf 11611185293)) (node (lf 14698586323) (lf 8781532961585907662860) (lf 14698586323) (lf 14698586323)) (lf 7852433461) (lf 131951865454620))))))
set_option maxRecDepth 524288 in
private def p24004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e5a3d6c7ad0aa622b23d6c7ad0d6e154c46147e18f521be23d6c3b7078e128c43e88811106222c0c0848319011e5e36f87970ba11bde3b184268c331eb437b437185760ad4140827f02ae109430e84f7077e009c00e838706e2113430c854d0fc2221441b855311051f861df801d004e0e1c14088170fc2206441b88af0d62233241bc4fb0a7d20662a988c50d6222b240bc8c70a7e13ec2a988be8fc30a043ed816b115d1f6e2d885408c331f5c6de87dd0d621f8c3f486350d3a16c42a687e086e3055c00e8017057601dc27b83710c311f663d487248c3301fc03e8dcc86e3005c1db802706f20dc222bc6410d3d0dc621283bf003a009c1c3883a82af187427b83bf076e009c00e801706e218bc15d8157089a111c1bc87db064f0e1c03b883a82af18741b8862f064e0aec15a827f09ee007400b807702ae110c43f889f0d6e1ac445488a5115618d434e85b10a9a228a0abc61d0c5e0aec141827f076e020403f8027002e115c1bc86190fba03240328b5d02ae205a30cc61d0c5e0aec22b82b5050609fc30c8017076e009c1bc861d0c5e0aec15a828304fe020403f87d90fae032403288371029055e40c81568fb3005c1db802706f21874317828304fe1ac43ec854d1bb51f66040807f01921f644118065106f055c5ae8819886620da3ecc6350d3a1a7c265881b0a9a16c440c4619878e0edc040807f1b7a128c06486190fb2222c41086b102ae132c46c461991361adc43e437189ee180c30383710b6b154c4324371804a181c00b8603033e181430084f7078e0edc00e8619088e112c03b84a306e216d42a988928b6b16d40c087df11861f66241806516c516d62da85530fbd1f56012801d0d3a1a7c2db85b1086a372230cc6030c02175430e84f7114222a430c889f0d6e1aa443f88a511560cdc2a3869d0b62228a30cc603114206040128607002e067c00e84530fb601dc2dac06516b10c9e15a82bb064e110c226887f0fb605ac44f43278b6a0aec15a83270fb2223c43e844702d622422dac2af05760ad43ea885f10c2111c0b58862864f005c15d84f7003a0c9c30c8ddb00ee01945404327856a0a0413f84f700fe35fc42c887f10e20c9c0d38857045216d4452485989ee35fc00b82af0c560ad41db8027004a0de442c8553110e220c27d8b7f8a52148c2c5819890b3005c00e82bb00ee111c27b8d7f0a9a376c141828104fe18741df808100fe009c42c85e30a7e36840ab816b16fe205a6bfc54d05760a0c13f808100fe35fc0ab8dbe90b309fc13e808105a6111c27b854d1bb60a0403f816b10e60c9c45881a710b216d41144ddb85760ad413f861d0fae1f843ed84470fba36f435887e30fd218d42d8869c90e309fc13e808110e20b4c320863b11561aac4544dbf803a005c3f0881900ee2dfe0328b7e9aff005c15d83b7004e00742a687e1114610cc03b8379107701945ae883787222d7a193c5ff04b20a6c19382d7106309ec39686df0e4609a227bc83b0c3a376c41984f7105a36fc300862f057605ac3e844f79bb620cc41c861d0102009400e82b50c5e17542ed85ef0c0618043028607106a20f441788290d52096441f83370d3e1a7416984af0b6e16c44158837037a18cc30c84f70532031c21a883107f635fc2134ddb803a005c6ed4ddd837216d42a04ddb88a61ef403b8dd29bb318043174dd7866e18d46cb869e9bab0c5409745e78bce0a626e9c07f00fa02f26cbc3c7077e020403f8027004a007400b84cf1b2e05326e8c0bd0f99373e30882769b9b02f43d94dcb810201f40954b7f810201fc5a08b6502822d5a1b8c3b7002e009c1bd87dd112222b4431837103022dfa6e4c1bd0531371e08d8bc49b8b04340888bd09b87020403e8b57021a2caa6e0c4cb02ad212e45a83c7077e22246ce86b70c3e235431a869b0d3a0d0c2674841908205fc0be88649083212c0c0884084e70974139427784ba09da6dfc83d105a1adc4194dbd8fba1f9c35b87d69b7707cc6dcc55d0af91eb63d687629b6f18d434e4b7f80ca2dfa6dac175037936ce239810284e3097413846858d0a17543404db184be18ec1684daf8c121a0c6d6c5e30a4936ae12f82cc9b53182c341452d8c4206d4280853c8a4f149c2eb852c9b4f09fc14681d494e7292c53986ab14e9369630785228d831b0419b869e9b470d6c1aa82989b4310cc1c3479d80fa08341eb804101251d063ce87408857186c2154d638086358a1c4c3690711367e03e804307a2024a6cec8d7116a1ac44444d9b83fe024a6ccc1b10a81365e06880cf099e0f1c0164d9580fe02ba6c9c5490aaa20da6c8c1b909f614f2426c84d0a9620926c7c07f015a02bc03a807301b60cfc15b8d668e331e8c38c4d8d8a1a15ea6c5c2a906b93626373876f8f1e1dba38fc50f0386061236ac6d50e3d361e2b283ca8e231df43884d8588ea17b238dc7a50e35360e04f8d719ae21c6a6c0c479079535b601a8d6d010d35fe2e887650f331ea43cc47438f461d0a6bec1cf00e935ee38c87a30dc135e6027809e9aef0e940ef4d758dc21bb63d186ec8df71e8c37d4d738dfa35c63d286ee9adf1e1c3be86e89adb06146b5c6e50e1f1e743874d698a1e15ea213c3fb084d359e31081b1053135961fb80b28327062c0c9802c9ac70f441bd4d6194e2151c4fa4d5f836214f26aec05f0719) (q (ReplayFast.packedGroup 6 0xb322a3c7170f2a1e82284c84f049a1efa14ec25d055209d2013c3c7076e020403e8027025212a46d8829d0a121b642a3871502ce1ca63ff82430fdd1c563e986db84861f8a36cc08100fa04a443187f910e60b845e485ef821a31ba284c08100fa04a412e8275055214242a3c6ad0d72223442288870c6a163c33e429d81020edc1e3807d025212a4012801703ce0a7412e827904ea067415485090d5a1ae444688870c6a161c33e45098fba151c3fc429d83ce02041db83c700fa04a42548db1004a005c0cc829d1066218c0be86b718f10a760f38025002e0664040807d02521ab435c8509053a17bc27b429d8cc20a722f7c0811b6201f4094867d0bde05f42758ceb0d6f0bcc16f87f48bdf21a443685c70c3e0cdc34e4509810201f409485090fa1009e0ab84a10cca19e401387d1106614260b387ec804f009c28487dd10921fe4189854782ca2202284c6b909ee0c4c3f781670fa513de3eb81670fed0c5e18783170547211435c8848804f0f24013802503ce0a8c12e830f060613dc44086af116222e430f85ed0a1209dc13f869d0b62149c2824509804a005c0ce84fb0a9622ba27bc25d03ce009400b86ad0d72223443788870c3e17b427b8277033a13ec2a5888489ef187c13f869d0b6e075c42a42a383ce009400b8199053a154429388ac853b154429387fb02ce1f7a0abc3c7076e12a40b08169061a055a0b4c8330d6620f20b0c161116e1ad444041618d661ae444541578a9615440ab86b3115a22c438a88ae82af234446187151195054e040807d004a005c27b815702c221ac12c829d0f5a12040a98169054622d428484a1083604a446a82d50bf61adc444831105fa21440cc887702fa18cc13387270db21eac32d85710aee149c4604509916a1f941e383b7010201f42518129062a1422151c7e510d60964040807f00fa13b424f814f11aa207c2fd812901920b5413485470e4905a60a9808100fa04a43d681690bde055c0b0886b11aa17ec27b829d04b20f1c1db82d5054621440be82670e461ca436f86db0ec61d7c40b84a3083a1f6a40bc481010201fc276844f0892053c44c88a7103e186c1fd80cd08520e4420642a382a60c1418882a28bdf0edc01380170b17106c1bc42a382ae05a446a816109ee0edc013801711120c7c35b88b5119e113c1bc85ef0b1607f4293416982ae1eb40a9808100fe127c45a8169062a22246ce8163103e03441a1814c82d3054c040807d0251054e0ab88010f5a13dc040807f02a6106c15188b502ce05740b487e5103e22240688327866a0532151c3bf004e007400b844f08820c9c3f2415390020f1c1db808100fe1294276814f103e056c151414f829e0a3c0a947db8a9a154c46788c911821c5627d87148f9b187c6eb47ad82ae020403e812b04ca200238ac025002e2dfa37bc16d0c971b8c3d287068c0b0d0c30245478dae1be407080631ba114260b5888885471f3428488ce84cb0a8c040807d04c90a8e040807d1b8a371a132cdc518e905860ab816109ee0edc013801d002e0de41328075054622d42a988cf118218442a388d50d6e142612688888547055c27b816105461f9400b801d076e009c1bc83bf08920e1c2a68553119e2324460862109f61844284852284cb055c13245478a9a233c4648587065313ec29142a3802e007406f807704cb01fc03e8dd082c309740ab84f7077e0204013801d02c211041c3854d1192099419482a310ee0b3619882cc86530bec43b82a38c42154c46788c11bba20dc42e828d0a8d09960ab84f702c2110445383bf003a009c1c3844f0fca01942a688c90c42186c06586131112099446b86ab0652233c46a8ddd093621740d382a30cf6161c2f7c55311810a8e31082a30bc618ec29f88770502096c13d872d0dbe1c540e2817b04ed09960ab84f708820efc00e8027070e1534464862104ca17bc2d8869d0bc614ea2f7c157119d0996310828d0fb6233a0b0c61304ba055c27b88b504ca229c31183fd02c222246ce86b711aa18d42f6854d0aa6232427d88c082c3055c13288a7088a1f9445a85ef11aa1aa446b83370c0a058440f4605810201fc06d8dc08bdf0aa4309825d0c0909960ab88cf116a09741e383bf0102109413282910bba187c16984cd11ae367443b86a909622354574830f05822bea132c157116a184c12e84f704ca0aa42f788d70d522354302c30f04e917be19b85ef0d3a190443b8547047221722a3c2a90a8e0d722f7c5b710ba17bc18582fb10a2075c43b45ef8552184c2dac25d04e9151e18581d710a109962128d9d109616c42a688c882af09940ab84f706e210941df8027003a0e1c2a688670b6a18743018837050218ba1b8c61d0c0e0abc317426582ae109430e84f7077e0edc013801d002e0dc431786030c0a0dfc132845300ee0e1c2a9883b0fbd14262e3853a84cb009413280170c3a0dc43178603033e181430085ef0baa13dc0ab87ad0a12192c44d88930d52225c44e83370d3a16c42a388948c9713dc0ab861d06e218bc2f786030c0218140128265002e067c28487ad076e0f1c25185d5053a10942a988c30d5222fc46283370d3e365c3ef864b04862102325c2590c36032c1358c810e46137436f86f68a130edc1e384a3004e005c1bf829d04b2186c44888ad116e0fec0c0826b190231ec391864b0a12) (ReplayFast.packedGroup 6 0x1f1c35c87c482b308b46ce41578c3a0ae431741538c3a18ba013c15302fe1ae4356815702b2009c15382a302d20acc19b8161062a0d720b0c2b3078e0edc30f87cd066e18d422286050d3a058425287d2854f0a9c116417f82ae05640a98025002e20cc0bf88b10636152c2a888af115a13ec30485870a4a090c0cc431b82ae13dc0bfc15302b220cc0ab822d0c6a22c430f854b0aa222bc0bf88ac854f221c31a87ce845b1c5c3ed415782ae054c0ac822d04ca1fe43598802845b055c6e541618c3e0f1c1df85d50bb61a7c3ea84ce82af054c0ac81610f5a0cdc01382b3078e0edc251841b083a055c1ae415982a6020403e822d0256127c15381590aaa163a153c08100fa04a418d82a68b1f20f435a882c8637007400b807505460934122831f06361abc35a88d906230cf418845098dba1caa134c25904d108b60a9822d064f15543f6422d845a054a166c61f0c6a1a6a153cdd30aaa1ef2135c15b0f8908b6040807f04ca13b40a781670aaa201a0b3c08100fa059c5e9810d18ed059e040807f027e04e4611402782a6059c01381690d4e155441e41698aaa20fa0acc08100fa0c340944027845a009c3f1824d0f65009e116816900c6009c195808100fe01f413582a709da02f40a781590f6d0a9e013822d065605a4132826b80c601fc03e80bd0f6905a6013822d02a60a9c0b4832b010201fc07080c7019209ac19387ea84d7007400b80771b8505a60a9822d004e1be436b872502d217cc153832b09ee09ac151c555107109ae040807f04d613b40a782a304b209a416a82cd04861adc284426b8c4a096413287ed04d605f4394432b893e0caa27bc25d061e0aa4306827482d305a42aa81528657020403e8dd482d308b4013808100fa20bc24d84f7025e05a218bc621106d08b60b3802702a608b4040807d02560c5c13287f6862f01f4040812b0d5e1fa40b28804845b020403f84ed093e053c11686af0fd2057c411422d810201fc0a787f70fae056440a4167804e054c30f81670c6a0cac11684ed093e0c5c360881b0b1e1fdc0ac87d689ef0c540b4422d82a6009c0b3832b09ee13142fa822c8c4b09943f9422d8656192434387e31072221c19b87cb062208dc12087a105aa0c54187822d10d117d640d858f82be1f8a27bc6350c3e1a7c19e8341107213dc304867b0b2621d42fa885a89ef154445f432b86560c5c2aa87d1105a057c403432b8c6a192430f83370d8208e418884ed0aaa13dc36c882a82cf187c01381530b1e0cdc0b3831109da1a8419585b11b250cae43a87cb065609042fac1d7109d163e013858f0fce222c0af83171041163e0a986b506371554416416782ce142418d832b0f960c6c19582390f810cae11b824d10b50c6e18d808100fa0934189c12b06250c6e19b831103ae1f0a18bc08100fe13140a743118102097c32082d282cf059c1888243062709943ff42a3901e05643f9422d854e185412c85f504ca1fc43fa87eb034e0cac064883082d309943f641678db6059c121883882cf054c19b822d1b16090c42d81a702ce032c06488a50c0a206a0b3c2a5059a185443a825b065609ec39686df0e46234443485f105c609a2013c153004e05a40b38849054605841218714854721241898833004a005c31a88b10b1e1a0433d83170546182443187f9033e22b40c0876286271eb445c8717062622c20b3c169004e054c359831b09ee059c3af44f7907a209441c83138626163c342416782a61acc01384f70fce020403e81670256200a27bc31b02d2009c040807d004a005c31a84f7109e0c4c16686850cfe04c443a85930c1a1ffc0cf88bf10d20b840c087be89ef0c6c19b861f0c6a1a740b4802702a618942d884f708b2182c33f8313109913de18d83370c3e18d434e85b102d2009c0a9860509ee182c3e9c5c70cf513de27b86850b1e213227bc08105460bfc18988470fde210c404848501d631d218dc1530d721ab40b4802702c22114443888d0b1e18d4340831b09ed05a60a981690e2e1f4c3edc88d0d7222e23e9c15302d21f4c2aa88328fa7054c0b086350d72221c3e7c82d0c3e152c2a88885110605fe2d884fb0a7a0a3434e416982a605fc2aa81688f5b1eb445c86a7116d1eb635986ad11b11c5645886b311a105fe0a9802702fe079c0128017062a0c3c0cc87150f9e1f4c3ed86ad0f5a218a3edc7ad10d91f4e3fc86ad10091f3e30f83370c6a1a743e787ad0a961ffc2d887fc8f9f21a42d8854b10cd1eb60be8763810201f46408c6d022a2f1a38ac153004e05fc17f88330d5a20fc19b86350e2905fe0f3808100fa009400b82cd0ec61acc35687a102fe20f4415883f0d0a18d42c3867f0262067441a860d0fda20a417281830f7d05fe0f387630d661ab43d082cd02fe21e443d83370fa505fe0f387630d661ab43d087ad02fe0cdc3e9824d0f9d1efe040807d0f7d1f4e30f86850c6a161c34e85b10a96154445e417f83ce020403e8025002e201446c82e50d0a161c0ce88c502fe1efe6768cc5022a2f823d6c08100fa04ba3d0c3c9076e234c46886850c6a166c3cac6090cfd1d8e458824d0f8d1d7e35688d30486214a151c31506360a8a013c153004e189422d427984ba09e2013c153082a106c20e80268e2f1ab435788808e2b20ac41c883f0c3e1a742db86d983ae209a166c08104be))) (q (ReplayFast.packedGroup 6 0x13ec29e48879aee1eca35dc6bb0cfd20d61f58834910b0ebc1de859a91071594440c5c70b3521fe2b4856710fb105c20f85ec90f7117c24648798dd6021243bc60b0cfd21d602081ff011d21ce20080c490e3015c039486f8d22133206cc0d501b200b2436c6ff0de20272435c6490afd21a60518d7103bd205e02183d5102d219e307842290cb05c40ef486387e63602430c37910bf183c292485d80ae00b242dc445070d2166219838490af15743a34855875e0242429c1df0e421a02428c3d100860242427c21703bd213622f868090970fc402e82130165212623280f28afb15f4423c3ab0921211628c85210bd9210e30184fb0a491ec637d8465108603c213dc27b0f61210e0088730908300f40e78070907f00c4042483d8aba1cc241dc049013920e611180b0906f0fbc1c3483580921fa610b809e8f67012404f47a987e2017405947a78002027a3d2c641067a0b3a3d1c1410b1e1e7e004809c8f37072c0e982988f170fc402e80ac8f03027c00581de8efb01446c740cd8c360332346c3ed1b411a2e03e8d9a86e70d7c1b944278c36109a314c6150c5110a630d84288c2f185c34643838c2e1a2a133c3610705096612c82668ebb097c3d9473d87ea1fa2277c3f309dd1cde39e873684f71e7c13d473b8f3e1d72390c73b0e411c4e39d87128e071cec38146f58e761bd23a3c7a50e8d1dd63d487a689f31df427c47398efa1ce2398c7a30e611d2e3d1878a8e931e8c3ba45d18f36174227cc78109f10eb63a483ac8e8f1d1c1d647458e960eb2398c745075909ee398827a90670f946bc46b786ce1ada360c07d0d8120c630f8db689ab0d9c26a482f810236ca416c6211b2120ae3108d98820b0204082410181020402083c081020d04260408108871b0da41c6438586d20e12055c07f015520a603f8d64816701fc059482786d2357234dc61f0d350b4e12f82d285a3097c16846a38c3e1a8a34ec61f0d39040e040810288130dac204409580fa025204bc07d012d023e03e808e86f30d9c1bc46a18c3e1a82062c263018914fe310853e8a77188429d48258c42357a29ec6210a791506310854087170da41c5438786d20e1a282c36d0a090dde1b3837686ff0d9c1bf437d86ce0df21bdc36706f505e61308178816301fc05840ad80fe02b2049c07d0125024603e8090887f188c21f472d86ce2092057c3f7015d17862f0872c804f1a94013478f86ce358a3c6c5ab097e1e343bcc78f0ef1209602283cd084214841bf482387de0f2a3fec4710ff91e1e1e6878682c30fb40b04821843636d240fc21b05311e463be879090330f3440bc36708360dfa40ac6890b5520461fb82230b7d203e01f858b879a0d9c2c546e38f4a1b8c406480780a6201a406c1f3010d201e02a8298900b07cc045407b8ea21fc4042407980f2005403d467d8c1219f23ccc367079a106c02283788e5f195c248422589e21b420d1c27b0ba21e64397419b8346006c0cd40af80fe016c11280ae9007050c14c47fd88de17b23eac1190fa91fee36a87008e6709ec39e87328dfb1e9437e47e980fe11e40a387e88ff31fe45ec811117e51fe6086811b19a11fc63d286e28fdb0dac1e547eb86ce01141bd47e98206007c05647e78c7e1a7a3f2c6570af91f8e08c810f023a2f723f0c4e909211f7e328865718c91f761fe85ec8fb703d400781e28faf00840ce47d5821e2f6a3e9c10f18e51f463b687508f0b1e143d287508f9b0f341b387cd09451f3e1a1869e8f9b108420c87c28ecf1e7c3b342cf84be0b3a3e5c051016a36523b8c6910ee11f1e028803b016a01d23e2c4f309511c2e39d870a8f870f2c3e0c56d0ad617b23dfc367007e0dea3adc7e10eb51ef634885c08f6718ec16747ad86da17b23d0c4dd09211bae39d86ea8f0f106c25247098f1e1c223b6c7a50ed91dc627884d289df11b434884ef09a51d8e08e84908ebf0464044474d8c46187c26b473f8c46187c266472d851217ac29e472b89d63562394c1f301111bfe3c786fe8e4f17242e04725807e01da32fc65f0cd617b2391c05707111b6e36d80868e2f195c0fd811f0afa35bc04447158afa1be636b87708dbf098c130802c8dbb021436dcd6f0af91b66011801907ae025a36bc77d0f0d1b061e8809689ab01141be44d189aa0eec26844578c3e0cf422b469f8c3e1a7a35bc03f06f909d612e82ad04e91a063a683ac8c5f1bac39d87568c4b203440481d7102118163d2878482b31a940ac45f58892135a161c25b058516de141827f0299163e235814101e10cae3d2873e86371b8404243138df61b82153c7750f461d3a135c1f304cb0f94027808902cf35d404e415b8f3e1c9a0acc15b02b2009c040807f02ce13b424f814f049609243da826b0f6d059e013815b0496372c153415b82b2059c443808100fe0994276849f029e056c3ff4265810201f4189415b82b6206a0b3c32b0ffe020403f826509da053c0b3881a854f09943da40cd819a0fec2144159804e0564153822d02d10a9e0ac8027048e1f2a0d6c61d1bb1056618d815882c310cc2674159804e0564125816082b3009c116807f063605640d6885d06220a9c0eb823f10a10efe20a85ec8637092401341ad868216dc0d68228854f21dc43786b910e50a8e2f2867e845b187415c8dd882ff0d042df41699162233c35c888682c3) (q (ReplayFast.packedGroup 6 0xe2273ec3dd07f139ee0ce819b02ee09bc2f64e7987ae083c04a4e7788ca04440784e758076398a739c11d09be117c3974e718232022a737c7850af536fe22f87490dda137c469813f008e36fa2c1c3d3078a160c2554e6d8c9215e2735c3a503f215ea734c5d70845399e08d8879892221e43b94e6586260212717c05d0d193796337859891ab0d5c0e682568b9f38bc044441387a63792207c4130b9e103a02fc05f11a9398e1e883789cc301bc15b80e69cbf1e8c3704e5d8d12169a72dc46d07da133272cc1130f45395e021837e9cab0cd40a8828306b9208e1b488229ca7093471c4e51821a3872727c05d07e20e1a159c2b306b93936477855111bd392e01d8090989f0f341bf4c3f879a00fc1bf4a0d828220ea503c1f50115280e1e68376940313144fec3430d4127ee4fd8c370a1a30fa4fdc5110a1e313a4bac3d5024e025a4b9c1b1049a01d24b8c2ef05e60b9451442eb85d60b6c4b882d712e90b6e17582db05c227f2176c2011c1d0bae4b989fb05d6280a069c0d3141a280416b8a0681a7034c50182e313f9034e16e82ed13f5033e06980cf0059392633485249c8f00dc0434e3f87be027a543c39b07422a1a68dce3f1a362e4a3d1c6fb0dda0fa43d14e458b8a383a721c61304ed1ebe024809a8eeb1dd43d74e4187be0282413c535104d346e1cf83991a3538fe1cd839507422e424c5c98b13260b8c4d849b98a9626e271ec3c5077638ee310861f0b7535ce02f83888b1f35cc2c74e399c7227d42a98a6e9c7315542a789ec9c6f201c03b4e358ab20f7439841678092059a1bec57b0a0e0df2393c6910e4d38ce09a8425098138c608a846501e138be6c4848c9c5b015c1c344ad88be0f6c3a344a7894e0ecc2564e218fe21bb471080849b3300ec6cc4e2b8d1212fa714c12704060252713c03f0ef9389631783f89c471ba437980871c43000404e4e1f8aba078a70ec03701090c1e00a801f08e6048c083882f012e12a419d83070eb92156039807501a21e6a3e5c03b10aa1f2a70dc3f71b2936661eb8d988b4301dc22583868b3316641da85a09c3311e408241b3805a1b7c0d982988c7318dc31c83ca87070cbc1c14e1786ce0f341e54de1806a143c6f04e15861a0d72709c05d07e23652708c057070e11240394e0f8aca1672706c6350d3d1e8622f87a09c1711b41f983ca9c131ff433084a29c0f00d40fc80869c0b00040424e0383fe025a6f2c4f31bc9380632484a29bff155c324859c8d1701043454dfd878a166a6fdc0591b4537e620a841d117937de0188df582360212437c3f310dd03b638d87f10aba07cc3a38089010e03b400281e29be715a42b38421083217b26bacd75106937c637a87569bdf1ec43a74deb83da37aa6f6c137013937ae2ae850f1bd315ec0c287138e261e2263cc1eb18f1379e0e181eb1ad9379633684a29bc7147c100837f10fe166a454c5650b8e088c1fb80af1152166a6f0c57b1ade021a6efc4650e8d37761f4813f01411f0e1b487c29bb7007c03b4dd988f2055243ac0bb10e9375e2b285c09bab0fa423588d30dea1a020c2c1710309374e05b88749ba322b425d4dcd8c92167a6e5c81f1b9305240564dc789f617b26e2c47708ea363a6e1c04f07ca02726e0c437070d36fe25d8425070d1f0e1f787c283bf15740ef48c7820e231c081477d87e2015c1c4877d070d36f602b868d86d21a326dbc3d5024602426dac64f09d212526d9c2171065368627f838c9b3b10cc29e838c9b3712a4252860b0c6e17b219ec641067a1a726ccc0bb1b2f081c0494a81827e137c5404d9388fa11ec6c74d918ad621f2640c3d106ce01f405b814708f202b405883cb003e087c64081089b1f145428d85ec907302dc41c4d8190f6234c6bfc6f50ee535e62d487910de535de09b883a9acb06d428081789ac713b42514cc5807e0d9c1e787bf06f2145443f8cc510f9039607280e30531357e30485249abb0f9c398481f815a207c6ca4d5989da1292675c14902960a6240fc33f103d334601e8051017235f243dc4df10f5331623e83ca9903190c1674737831a00b22e8c2c30e6e1742637c27f02a131b609c846b01e1319627984a29847157c0ef4bd980b2016c14c48c5879e2312401c14510052f1e45e83ca90db119409b886d01e12dfe3e0886295f735c405048c186d22302540c8d302da236638486f091af00f40e7807691ab018414c48d387d204fc04e48d1885a1022467c04f07ca04dc08688cd813a35d404248cb8ab215ea464c56510c7020443148c786761d72462c51f1101230e1eb820d0082025a460c565104522fe1f48141014106260c4802c917b15a42b385ec9173184c13948b78332067428e85b4916b07ac427c55f02e2213a458c7fd0bda15a41e548af8a9e25ba456c7470eed22ae1b383cf079522a618b85be914f10bc20447eb879e1faa44ec3e911392296014819c8fd7147c3f5489f87a6147428b889e914711ec2f648a187a6165c3f6c6730cc21ff43f685ec913f1ff425484a50cc20efa440c5650402220244ec14101392066022851f1031226e1bd83790796145428d83ff08ee17b2438c03f10e1226633685968f031ba437086d50dda1e0244bc3cf0a3e1efa44ac2071b3d224e370808a9123011428f837e911f21f41bb488d8da61b4431a86a291170cf432086a29113) (ReplayFast.packedGroup 6 0x1e063c080869f17011c3464f898eba1e943674efb84421a4c2de41e18582044c0f088928f9f036c77d447186d2208c2e08e0b08e21f3a1dfc41d077d3e1e02e83869f0b046c3f0c64f0fc113e62398125095105ce0b984f89f07043403d4ed389be3b4a7c0c2c103c136362ac8d8c9eff0cc417f875c9e2f0f8478b4f7790061ea2732c10d1cca3dda7bec36d02ee00b20d1c46703453dee2a889b49ef311cc0844f77821a31b215ec26d057916a61ee85a89eeb0aa414c4cc19b7a330237cc3e71e2d16a62ac85a88b031be42c04f73884a04d42d24f71838606121f1c55907c61cc27b7c3370d410b4632182d09edb043c1608f109ed710b44374f69857e0be27b3c05d08660e322bec11d0af93d9634a86469ec71c6c0ef4f6184ba09840cf4f5f800639da112c691044925162a589449ebb07440e482989eb71a1c3654f598aba07b4432484b826a212a7abc02903313cbe1f88f2e9eab0e6c1c88b0a9e1b0fd40a38f0d02113d061cd8f409ea311947a84f5387222c223e4c5130f911c4e2ae81850e2615fa7a8c11109193a9e1ea8ea69e9f1dac73944a589da0f542368127094937be6f78ea09e9b02fc0844f4b827211ac25d47159ce6195c38a4f4988e604127a3c4410955374622f84df1ba13cfe2798f3e9e8b04942534f4387220e7c5cd4f418722300a737ce6f1d013cfe25484a7083a1ff279ec11902dd3cee2748f39869a05ba79bc21f01620cd41294f35821a046c63a4737832e1cda452c019114917be08c85ee9bc301446f04d899b12022a6e4c0591b913cce1d983c50b39207e02d881e9e63087c0584f2f8c42188c02e838c8b070f4c2cc85830b3d3cb608c8c8a9e57044c5ab4f2983d607bc6784f279ace01e2792c46508be2dd2791c2050cf21662790c4c50996116278fc6210719359e05c8e13043e1e2c1f885c300a2074c1c483870bc2036c6b34f1d840a3aca611c171184522c61e988b090f7046c43d4f1b87a6165c1e284a29de70ebc7794f198b960fd411185650f793c5e23587309abb117c2af8d5c9e0307347804f1588ca117c6704f1387ea014405c8dca9e2311ac09c80f29e1f098c12f81068e57138c3954f0d803e02b2451c47d11453a062718e809e170ecc784c3c50b3d3c1e3a88e829e0b18342da4f039c4a0212780c26d03353bfe1d783bd0b3d09ce30882729dfb17542f185289df703542044ef98c46036c14c4ef78736322207dc31f01f60c92745c68914350ac612882530562075240ac3e7102939763178ea09bc302e46ca42a7874a0a9a436c11110d92bee10b8afa92e30f9c72e430787aa0c1a16dc97105b5168602b85a09b3b07e46f04c8187da36721d4c3f51901045e08883a88027004c08b4e158552385227cc36509f1209e01e8e8a8f970fbc41340b5816a1f2a714c3d51c51234623a88d090730fdc41c4ef587ea052c1a080b284130f541044ec5861e3b12731c0431cc5395e1e88e569c870ab47214ef3877a1672778c55f03c53ace1e98eb29ddf16d40cd4eed842e04fc57d4eeb826a388a774c6791db93b9e1cd8ac88b4b117c25d42a788be136c2d28e83054e12fa772c4dd1c5505fe0bf85ba9d8700f4761482589f62092771c0bb1dc30f4434546c180861b0276fc4711b1d358e2368d629dbb11cc09284aa9afb00f46be4edb81ca01da76ccea10c5e3aaa76bc3ed07951c761ef87511d411c3e387871c9dab01244694ed388be12426f3c1710a22379a3d6c36b0f593b4605b8e1a9bd700cc6f54ecf8dc61d426f5c1c31bd53b361f48dbe91230f3c4484ecb807e0de2764c0430836398a747c13f07d2137c22f8e8e8ff3048c36c882e8fc7117c6ae45c380a202e470d45bd8b860ef42de409787ae025a32cc529079e14921bac3750a460f4c21145778fc61fe212cc5770cb1060e0c182589ad735ac0c24ec79af6077a762c2a90c1a09ca761c1cf03390ce604083389d830d043504ebf87be059e0b3883e83c31c6437d81e103ba0eac00780f495f70fac57d884e9d3b0fac74e4ebd8a0e102c1b942ed8b8e0bb275dc2ab0c22064413b4eb9866a0d72443c6e10dda1ba436a88869d6f0abc2da4eb58b9619bc2ce4339867236aa759c6790b393ac6006809e9d5f180c0ab4e8f9d1e12ea756c6f50efd3aae08d80889d5300f413681d10331082609382089d4f048c04b4e9f8cd23a7a752c6770bd93a8e21b8539053128361f48a0c841301041044ea189ce0fe2104c209012d3a7e32e85ec84e30ab41384e8580ba1d5474287910756169a42cc3ed10b13a762d5809e9cb710cc72d4e9b844602dc70947d18fa212421e1c3c300593a661118e129d2f07ac045413b809604ec04e4e1b8446386a74ac015011d39c60188e708faf00543eb45ab8de61e442d54e938b521e4e39087929d2313ec29d4e8f8efe1bd404e4e8d8dd21b5445a47078ea21fc41d34701875e024a1d4c465026e03ca1d3c1eb010d045e1d380110752045c16087010daa078a08bc2c1022e03d2078c3d50246392a04dc13702de1c1c38286fd0dda028404d83a3001203c2745c1c902ea066272ec55f1cb93a2628e85170bd91e360568d95026a084c3c64e8787ea02b2742c3f10eaa1d3c3c88749097e12e409a842501660e34109852f0b593a0e26d8e8187b60fe26fec3b31bf9096e12d832d0e6539fe1fb805d0a6a)))) (q (q (ReplayFast.packedGroup 6 0x37846f4c39b16b937861d08dcb80a22d846cbc39f192d2c462178b109af720ac748852d0339359e1dd84aa99a3080c6cf4c7b87322d8258fc391192d2c460618fd0960f051c0594b059fce1b92571c3f51b951df62e5877c92e3172c478493f87422caa396c0c311a114661e6872d008a313c28385190af21ff470048f189e619b41e98f1b1bf2165a27cc3d309f121561d08b588f8f106c27985cb0cda104c78d846f1dbd1df633685988e9702cc11980ac87730e641dc47078c923b721dcc3950771170e15f81088adf1e444b8449587ae365a1a5c1e906950ee60288b6086970b04778427b8ca23f5a115c00f03c902e632b849480a333440284071869609ea028c07100a2170c58f8f2f072a2c52028c3b9017201c42b780511e5e0e5455540b980e2177c2e9874a80a315bc05c805100e23cbc3be8af1006a1c1c58883f51f6237841158ae28e0f00d43838e808efb0e542b7474b9b320f4429287be8adf2b3c03843b980e23f7c5828f2f072a2c0a115c213021a07ac6bd40719fbe01442e1807f00e208ac19d8b0684570ee4038822b0b8602e47138caa8a831bac3bf43b980e2170c1ca8cb484573f7c2e18c9e80e301c403f805104560cee1b3803f0dbd08ae7ef8ac2837f00d450340b59f063a02038c071037e3f7c05a8c7a80e306fc01d80b900e21df405a8fdf192901c60df80b500e1038e27e856f0baa149205ac0b91b3e080c4288051101e1f1c09681d3039608ac40180aa80e306fc6cc8fdf193a06fc29983811b32149c01d80510172170c03f850f067602d46ca80ab075e0ee41fa80930e9601c4071828d0a8224fa3a5c82b047e29aa071c0e302a203e4016852d127d0cee02880b90b86086c10f854101ca29ac11a8070837f3f7c05c88f1037e2f8c5f38e271f7d06fe478874b03ce06fc7ef80510172359c6f48d951c2602ac1d78bf7180e00fc03a885506f63fbc0a2833b066a3aec18e4de981723f7c4788d6700a2086c10f80e518463f945fb4d6791e21d2c0df83951acd0c7618f831d0cf204aa6b3cfdf00a202e45fc8c0f007e0f3c6b38d9501560eec1de837b06f2215428a887d06760d0c7f686630c8d359e7ef8d6717f123c605c8de911e23c4c7138c7c9e273f7c63d4ea589d60fe2478c3951bd23f7c67a853311e23f7c6b38cf49bd307ac3a5cde901721d2c7138f13179937a675280b90e96389c6f48ea507ba02e43a58e2700a200d47898d671b2a0fd404387f10ea2203c7408ea11a793c4e1ca8ea5979e02e43a58e2719461d2c2998d6711e302e40288d95075e02ac713803f0b86203c1bd88551fba3a440a2812b11e1359e05c80510436087c611c03f1acd1d2e7ef80510172170c3a58cf5072a33cc1f88e1307123c9c10d821f1d491d2e02880b918460f7478983f11c261d2c29783889f9b0e545fb4f1398463f7c749c3951929308e7ef8c968e97084c2af8e93184506fe05c874b1c4e06fc0f68f1303e63efe1ca8be49e2707cc5f341bf8e9606fc63f80b91c4e37a61ca8c7c9acf039403941bf8e96156402880b91e26074c0e58d670a1e06fc2bd87830f121c643758fbf0156200c6f48fa5872a2f326f4c03501160e5463841bf8a1e1d2c78981bf0ab22f3c01a8de89e2700fc02880b900e91d2e3a581ed1fbe07cc5f1474b9fbe1d2c0e98d671e263fec64b474b81721d2c709821b043e3f323a5cfdf192e3fec1fa8de1042631ec28788cb0f061c643a58fa51fed3fee7fd88cb0a1e0e546794ffb8dae1d547408c9a936b26d44b6818113193bc60b88ef09ff307bc0f58ce69fef308c67947858f0a232a7d5c1f11f552b5e3fd80ee95ab2b5c56a82989feb15740f6857a9fe70e6c1c88ca29b930fd46e44ff1807a3eca7f7c1e917e13fb60f48c889fd707a45514fe9875612fa7f3c74106e53f9605c8f26854717641514fe38c4611627f0c1eb15e902a61dd80a902113cb608d8f2c9d4b188475244f98cf213e27efcfe1043e086c1c8839b00a202e42e18fdf19453f861c8839b0172384c6514d7b811635ec6114fdf9e5e0fc479383891d4b178407246658cca3a92395c4e70e5531c60868c709fbb046c65745e78bba179a712ce25010d33be0f98cee9fb7046c0868b729e573cac5ad40f381de03cc00783ab03c53f667668ba89faf0d3417c4fd5823632ea7e9cdd9020d33be0f78cee9fa31054204416188da058273bc1cd038e0a623cfc1370f3e39da7e7c2fd02113f3607280789f973e3c65e41b3836606dc14c4c7983de31e25bec1ef16f93f260f78c889f8f04543d14fc58ca61e826f2c2051bc93f0e1e284aa9f830f746344f8f8abe3e3a7dfc21310c933be0f58cee9f7b14a44414fbb826e39da665c1eb19952df60f58b7c9c570fac23581411c55160e33c85829f730cdc2e04fb7823230927dac11919113ebe10e8fae9f1f00dc7c74fb384ba09840cc4fb187ea051c0564faf84420a627d6c1371f553dd612e8f74904301740e38539104121be278886e9f570b0470f800f01dd3ea61ac824e9ea70e6c7a94fa788fe0f2a7d2c5330b513e8e324831e9e0307f47804fa1842e20525d3c39f174d3e7e0fe824e9f3b184413a4f9b80ae0e2a7ccc05f087a0e327cbc64f0af13e5602b8d7c9f27187430f86d09d470fbc36986cf0c5a1a4c02f83871d460e227c8c05f0d193e3e1f58f8d842e) (q (ReplayFast.packedGroup 6 0x1b84376809d008e370c3f887510f460a1c14580e9029a098401f826102d601b447e823f121505ae2f585db04c200f4295825d02d62404484818111f505ae2f585db04c200f4295825d02d6272c4e389c50303060418e416b84c201ac1228241129e05ac1fc431d95de1a34579416b82d62752130c26104c60c741c7824510362074016438f8f761edc36f431d9016202436f427d845204dc046810d0dc20f7c376809d008e370c3d18ebf15121a345484229872a08a212fc3590d0508a6114825f07422a0a12fc229011a0f7c143828b15b20c7437087f10dda1d441d08a8904be011c13e868d02a909f613e8ea1151d097e12f826316550c76085883f14fd08a604682290dc20c740408ad902160214044802f006a079c42e8f0d15dd0c765758e0715b63c340fe81e70ebe2b7213ec25f04c63de2114c6ed07be097c1318229013a234c09a87b904fa36f4573427d826a097c1318ad284530a24143827d051608a456a800d07be0a1c145825f04c62aec6de81550212117441e4229808e2b84040833b1ea62bfa046c5eb0bb6023454c807d04520c743d880bb00762174409838f008e013c19d86df16262bbc29587c915fd0e3e03e803b10ba1bb41ef825f04c602744698135071e1ee65708ac7161d0e3e1ef86ed013a04d446983610f720e3a409c1ff1e191ee612f82630212117423c87310aba2c923d8c31d07be1ec43dc804914fd1ee6376825f04c60274469813515a51ec60468aba863b08a418e438f80fa00ec42e80bb15c20e3c56f87059b3e18964288203025908a654c8ca7011b0f7c0468229155e3c3c1ef8dd884530a1c14580e9029a08a21d6c03b10b908a603e813707be09841318229017600ec3dd802d008e0274376831d8e9e2b441ef8ea084532b4453f83df026e397441d408d850e0a2c074814d051209f454c8ad5011a38a4093820301761b04543408d811a0b04560408d826e097c4818ac1021e07c44ab808d1391045e3a78e7c813737bc143828b04be097465c886b01d2053418e8a9707be04dc114811707a60eb4102867906460c7c085834706b22ad4275809b02de084c38286250dda2aca1d6c0e904be2a8c160810f0252255a08bcac3153e04dc1ef80e904be2abc2738111022e0eb41608aa3040a04ac4aa43ad9392255c102812e822f119409b825f1fd61ec408b88130dfe1bc41d681d901411ec60f38465022204dc12f825d03b6075c3d8809b0ed60d1c7d1849084530c7454b813707be0a1c145828901d2053412f80bd14f21ee4481883b05821bd4551820511fa076c0eb88ff045215942e38eb3155e1194340431d956e0434143828b01d205341ef8137150a0c740f3820501121b8437686fb0f46370c04e800901de0b0457c8dbd15ed0c76786813707be0434074825f04ba2a5437086ed0df6028404e800901de075c47e895502520c7412689cc952b021401a8abe950b043409b8ebf050e0a2c074814d04be097405e890305822a14102831d11fa0d1c1ac81d7152a13ac04d4f0f8dda1bec3cf486b997237bc4354e5d8dda37663a78ea0956717ac2ed80a11076027410b8a79008e2acc786833b1f792b66143828b04be098c0808dd91e1d2b160f78f8e95870804786486b95860f4c12f826315322adc55d83df010221ac239810b024a0424560813503de022437086ed1b860284562821711822b62561cab707be2a64568811b07362b0c3f58abf006a39740424f1b84c2097428f81a0994f329c55d4ad3821211e45694f138582272265ccd9919712cae469809d16562a42786c1cf1fe13bc61e988c09dbf1a4427886ce9d9f195c49d4e4984460fdc2b285c70b7d37be0288cb9874229fa42ec26104c60da442e4ca7824621aa636c4791e192cae09a8ac788f20422435c4731e1d1be608686f8909704446f74797801a38d23acc10d199d1936283886b0945071e02e83f11e5e071c0e6864c8df31bec37c801118d902e608e80b88c9b33ac3a54519845e1ea227fc7590f150d8e1dc805109fe2d7c27f83b91b960d8c5e683dd0f2e19342ac851919491e5e72e8df68a332b1c5628031079a11b420d84ed1ac61e1c324810b0dba20fc0fc86e918fa1b5c28c464d8062329c7678e8089ff017434684ff06c6372c0288b2b16ca138c740879708be2d8c2c5802f0c991e5e02e83f1071214bc7c3842507ba1d543a787910e9216a442584ba89ff017434684fe8eb308ec3d444ff86c6372c02e83f107ba15c403f8f8707121094297875917a6138c7408e850d121d543a78bd70f221d242d482130f5204d425d85a508ba2f4470b83cd08361e6427984ff14063924251475980a200c43ac864d87e23e1c21b805d071215c42d183cd08361e643268a0301be222441684fb0a4a0a343d486030c12054422d847309b212ac73e810b00f51d663ac8ecf1cf91d6627384e31971193602e83f1071214bc7c384370ae2168c1e6841b0f32280c444882d09f61494140828d0f52180c30480e702a2116c23984d90956042c73e87550eae1c2c3c8816d109616a21b2c4e318290d8e6e583b919462f3c02e868d15922b340288b6106de156465883e71dbe32bc7ee8df708be1b8437387310ede0d941b1887b1da617e432687970eb2104276fc5591b3a1e6463f4e279e8e12a2700c4ff0a7937860b685a50e921c126e5c0511b96) (ReplayFast.packedGroup 6 0x6c4bf8547037a09dc2eb853b070e11242418927123e332c5ee492b855a24ac073481f852a207a495c19506160c3c2cc824d12860a3414a82ad04ba201c03a490582363262241c9050905249e48680eb1c9a32fc08a8bd681d7255449380eb11da1acc47b492792561acc4934955920e1acc487490d91ea24a4075890c89a70f3c1bf44b39dfe12cc78484d292870654187830b04921662474c8e90be623d249ac5f30bf2270a457c993128626c2152c2a512dd154e49a8553115d24d64db855512d1247e491854f123d24c629f89e0925f11cc25144b591da237425a88f88a8b15144d94911875e359a482c10b125e24c225bcb73166e044c5c644b3875e0ecc26944b1896e12cc48884b1120912ce25984b5126907860f781e0928b0cd40a841b7866606dc7ba494385ce25e2499c6b3137d06760ba819c8d8b1b141b8491b87d615644aa4919876a3f0a400c7d5191112de49e8933096e241a364cf9b070e0fbc296454d8c3a187c3644195855a065430385b4832b0ab44d48195049a16d43088e388a9315342a4855513e10c9e19388008c5326f44dc896c8a8f0cd44dd4195855a065430885b4854b15242aa896a84e3102432385ec8487187c19b8f74832b0654121827113521f5c1568d7d01cd065648c82711352094448d81951281071615281c50a8e18a248cc943135208e44f78945123127be199862103723dd22a6ca710a9a27d24ddc97f029925be4b7854d1375250e48d82750c22250a48dc91b135327bc13845458a8a26a24f7c1cf13d70ab4073491b8a0e38e412685530a9e246a4f0c9e10a8a154c2a789f293c327842a4854d13dd27864f5855514d926ce535854914dd26a62a78a70934b269450e855513c126962a9891292ff3f4c08045438a863584537492f8912121c497497783f6195c36f495986620b3a055c0ab12b2269425b89b292b312d425989a88157256c4ac84b112bd016e02d821b0155120e49888ed090623a2498c8f71262121449d41af92f225fc2418976835706bc0d546598cb20de2439c8730ee51e8632787a094f30fa453c4adb8dea3b5256cc56507aa048c23982070b8e1b64463859c835706ac016463d8c7a1a6a409c3ed0d1a204c0308e0110b12b561af8d5c95a70f747504ad180fe0fdc6c34ac78e321e0c6b447fb85823db40b887fb1c3d27b62ea8dac8aff17a42f1847e8a071db4302857e82f300cc7b8402b805605e42f485e30a063e9a2a5cda704a9150e2a589ed0a8627c22a5c5510a9629aa561c3671b8a2f1a560c56507e622aa55fc3cf1d952aee2128ab787d2046c53c4ab5821a2ad208bce35022d2ad63d186e11ca10f8e22f83e31e9d1e163c28e7c8a571f042954a7383da213a20ec41d1ac528b603c807500aa0392113c2271051263e1c781151cbd261e19a815485ef0bdc16f82f505e6266217bc98f130e0bdc516498f85ce0b944c74a2985ea0b9c514490187760ef432342e985b20bc41748a2c91ff240453988ff149d2ace6478cef03da2f82557c057007e21c403a8445104a3e6a551c3670a2a22c254fc8d31be23a0254cc03f00ae01da54bc11b19152406343890091fb1abc47e416b808a05aa54ac3611e2d2a461cd8f4291ab07f446a49c58a2e27123b8c3d70ee12a3e23d8b108ac3172c6f241738ac205ca3c6c3e70f1925ce0dd897295130f9c7424a879ec239ea542c3cf1bc52a0e1e28d9a94ff18f41e5464b8c96387253ccdbf1d1e1b8470249cd88f2051c18e49cb842e38fa4e4cdbd19191cc61f486ed0e62003446943e386c20f8a393c3f30e4d0df62e786e908161b5c1be47e980021fa242dc7bf0d6e0ebc42d479f8ea21e7c3a749c7826e256a4e2c1770a0b14d428248a99c36017445449919c3602bc6fd45258bd214924c4c5bb02fe1f9a4abc4411c9d25560f98f8c8d3b0d0434e494f8032007c03a49038042006c03a490194e6240447fc6af11fd24063538a4c91ff1ad453b48fd8d4e1ab452348fb806e2c14045489b90f6046c6c08773000221ce3758df490d7048c05b88508f8b19b43e2485f89b6117c246876f0ea63a0a42ec5071cad211e72b86c10b2612aa41fc41b11e2146c28a87fd082520ee236841b1ab1207601f87bf06f2183c27e8524903713ec43e45db8ad20ef402b8ecb0bb60ff41c3481386ce005400e889a901b36f405e480b82663862404c47901020da476b47db9dfa165a3cfc6fd0dda1e7a3e4cdf31c2d1eee0408cc484fb09f434047b98d1a00542c547b7828e134a3d8c47508ee0f141f986910b8a39142cd85bb0cce371a3b8c20f0ebf19bc72247218f7e217c7654501836a140429f4717826e370a36fc0890dd21b9c36b876f0aff211c2bf467b9de61702175c9c1137a1ab44d642db85d60b6c33d898705b2262233dc2e905be2642282c5670a09035606a80f910e517ae7b186ee8bb7363c3df452b86ce0f34705433f9b2a0cfc05643ad87a619b4722438f822a021218ec3f30ee1035e20280d701890a1e0208e0284fb1c0c39087da84c3157438b42298cf60c7a076c7f1101a001c07641f980ba0fc41c441818aca0f4c705416b84023c6a04dc55d1b3901b66f7809b00d9023603e83ac80db2adc0468229026e043475f806d14fe079c786816b03e62bd20b5c1f91fc103a63a88e210e9d01b60468229021a022413e83df026e))) (q (ReplayFast.packedGroup 6 0x69e1b58367076212a421140ab85f60c2c11b8197031a1844186830f04ba100406281a7049a0144055810502aa36f413781bd09f617b415286951af50bae4d6893313790a9648084cc84df188415240ab880211cc23c847d01fe108c3f3884501560bac59341a785220cd47a48105084611f4422417b832a0f0c0bd84b10312067424484550c460d440d341c5832e0634308825d0e6e09bc12c8352834f08dc031830d1eea09340d281a7035326bc2aa8966834f0c2c18682fb00d60c34187830b05f617c40d48933038a069c4b04489832a12c40ce830d096606541e1817b0962018c0c4819d061a0c3c25a41a9861a0c3c4c28963035212220d3c1d71332069c4b244b591c6237c47b88e911ea23b40d3c1a709131acc0e243c380360ab46e7406b80d625f20dec25d1eea201c0de43538c8e1eb20c4c01b1d760622194c10d157906261948555089e0654185830d061e0d4c2448617055a006c1a98489032a0c2c1878f33061a039c32c8583033a0bec13881050a9212d40c489ef1b7a0f0c74844898b0614ec29184890beb046c0f98cba89130ab40ca830d06160d4c07386590b06148c227830f17a2279424489f68a470ab41a9801b01ce184440785230036067427d85488b6718842a443538a76065417d824d122e08e40eb824d12290ca62fa8329003613ec1568dcf0892039c0cb8973111214fc2d98e2c8653006c2fa84fb0bee160c1a9844f0c220654185830d05f60c3c156825d0cf6039c32c8051065209c427a897f018636f423c8e190bda12d432387c11d210ca648c880f1d660ca233dc351032917d60ce85f48cb302ec1e0461792323aca2fbc19d0c4217d62fa824d0a9117d62fa853b033a065417d892503ae24a22fac237047206744a344b3847212ca0d4c30d034a06a44c086210d8d160e0ce8195061a160a2f8c9350be2268a2c1c58311be155447a4583849a154e4de855512d914ee0ce8195061614ec50f819d032a0c2c12689228a770654185855513c6093448944b5898a062407344b393de18a2258cebb0035121e32c8528890b0cdc34f43c99a1207ac608419d833a06521e3c11b19790f0e2b2867a865b24145e542719e6a0f0c5e841c9807a0722047c041011d01be08889c680d32a4468d401b832a0c34185806f055a039c1e0806900362f4415680e700de09c40ca830d05f60ab419680510032151a138c2ad032a006c03780e704e20c2c14a82770ba60d44186830b07820bec12e832d0f3600640808553078704445e243c18076023a037ce6100de0d4e1ac819480df0dc4729401b80de006c7308e5280370654186801b00de046c477854f11e90cb6185825d06a20a5413b85d30f3628b200dc06f032a0c2c00d891e852b073c2fa401b83e601a400d8cba80df0ab403780e6833b0d641b8406f8c0e18740ca830b055a09dc01e827100de06747ba835306e109c6156860704ee18740ca830b04ba17d41b883531eb906be0d7829504e2286214ac489090e2842138c485142509be1e483c284b30f1c1e0802c80d7265c0eb898280d3065418589eb04b20c3417d82ad00d200a4276806b0312041406285d91d8609da0c4c051130d01ae239846f018901a612c8449032a27ac187830d04b2113c196806b03120ec40344189832a0c3c12c844f061a27ac035832d09560f04034c61d0bbe174c14a8621055a09dc7cd8069126101ae0ca8189066e27ac15684b104ba1e6c121830b04de01ac0ce827684df0ab44864189832a27ac12c844f187e0c3c186891100360ab40c4860704de09c2258c19504de0ab400d8259061e0c34227891113d630fc303827186160c3417d825d06a20144403879b12fe0e1c2a98e39049a38a44d2827118e20e440f98c9c84e33d045f181ed193906260ca830f061a096422789eb12320c2c17d82ad04ba09c40c48276865b0edc19641898bc60db42f4803d150e0624034832d878e12aa138c7fd04e1096615680e7032a0c3418784a71c860c2c01e8259039307240ce4259832a0c3418784a71c8600f41858445082a114419683bb078e0f0423980c500d20962196c195061a0c3c2538451082a1114721830b05f612a4196810700523b0a196c3b7075e00f40ca830b018a062412cc7d71efa0e1c498418987620edc034c03d00d2062200dc19506160c341878f0b0036160c1e9844f0951006e0ca830d061627ac196853b00360962196c03b012d006e12e82ad032a0c3c17d830d0616006c12189eb1e163bfc08283351df21334028815484b314ec12e82ad032a0c3c17d830d0616006c1218f0b1dfe0b5425984b10d8a237425a88f711ce23bc47088f911da18cc19685f70d5209643ba86168d8b12c40ca89eb00de0c3c1858599061a1b142a944b1832a0c3c1858599049a0654187830b0036090c29d825d055a3bfc78584b109670cd477c84cd02a112c60ca830f0616006c121853b096612c4363c3511ee912c631184b115622c8c08a8ae88a770654187830b0b321b1c00d82431e163bfc29d89eb00360654187830b0b320ab47ba85d3049a0924486c2770beb00f43eb807481d7187431184b115d22c9c075890c8a770cd4241c5f509e9006e0ca830b055a006c0ba8ec301cd006e12e82ad032a0c3c1858eff0b32093440f82fb04720c3473c86c50b8e0d644a1828d1c86160c4958019002a) (q (ReplayFast.packedGroup 6 0x6ca067c367019d06ae1b381aa93030d9c56848c986ce23220c0c36703011cde1b3873691630d9c458463986ce18e24bfc3671c1525f61b38b7e90c70d9c431419386ce064a1e5c367079500b61b3802c92eb15745638f5892e711e47e78294913b0304744484f9bfa231a387c1e9109d163e3878e1e83bb163c44e40f7858211ac0a088bf0dde1bf438d80f7001e07724b8c20312e909460ff8223016e0fdc128496f878a0c7241fc5c5107d11ee1b383cf110616b403f822307ee392456885810c720c5c6c7829305020a3423d85f48e5f047c39744238ea2181421148e1817a23821a0c3410b7220c20d8c1b1062d218643087be8eff11ac0a084c30eee1dfc37e86f501ee002444e47dd810211f43e1460f8c1e1f724b5c55d0af125a66da896588161ada492c10f1249258e3ad8bce92c3013c1f2886d0006233a03dc07b122d06ee155819104e506d61b381b5037600b2351c28d093a1a8a4a1c3670fce29fc34f49139c720c5c2a445f582a2096a1b4c5f50da50d9e4a1839506ce244c1b48c9492ab04640fd8088929f00c408d890088ab188c22a494392260d9c64b46bf866e0ad435f835c924708c42e046bb8c3a3f8a31ac6350c021aea48fcf2903d22fb2145c28b124505ae0b5891e926b081475a4933853e09a2364c0570d9124ae0288b5a85e30bc451443a98a760ea22fbc3ef0bed058627681608d871804361449d87de1272238c3ef08e124a67c98ea2924f137c6f0492583e23eb22edc3b50bb51ec61d987b092470a0c7cc491f808a2a1248cc3b51505211e1e68846922f0f747524915823a3cea1bac60f06e90aa6154833105f60d72489c3691fe50c3e1878d8a921b0ccc7dc4903806a3892070c29f01c121060728840892336242484901827e233247ccd23073634ea47ac2c101e523b630982788cb3139c32c471383da1c4a033c3cf00cd23a63a786ed11c7085c720481d876a207246fc3cd08360dda468c08108e63bc245ac11d1f8922b602b88d6913f1a5c6eb426384c6030c74445b5850216d441344dd8e5632bc65b84dd196121d609985530d531aa442ec119023a2f4241ac1b9062e16ea3d6c6210f591f963f283a10fca00f428f8de88fcb147c64b803d073e2d821ddc015003210bc20483bb070d1ef623a8e888f6f0efc46844558c3a11523d6c61d0a911ab65258a430d5a293a3cfc581079e0dea0cfc52d1112067a349c28d0d2614f23c0c057037614fa3bac2210e4d072e05d877503a6072c4038c228eeb00fc516475b83e632ca354ca970d522fca208c47907ea1eda070c3fb01c21d6c208430d861a0a72361c6c306510f861f0870588be1b3645684be894312846d446c79d5e1662362c05f0719096e5ec80b28193032412d41b98b7606e42e046b3879e147c2cd46a9823a2f22340c03503ea021a33dc3cf06f10db6280853f06da00b232cc3df0f3e0fe220ac66d07a6172c10089710b3a3ccc28e88bd082a104a30cc03503d6185e1ef8e248c23157436d460794be298435a8a428bef14d439145f58b621b322f8c6230c420e122d9ca6714d21ad452445ad8b8e383a2d2c7fd08321f0470b4155850609fc0aa45858b0a16441e545838cf2185a2c0cdc51581151e1d585788a77048410186c08a731a2440a85ad075614bc25c84251f35148e3b687471bfe124204bc207012d0a5623c810283bf193c2c087a080f3073c14a890300f23e740cc40ab8ab20f7c0f982170f02001400080ab03bd134673b8254899b15646ce44b5897e084c34385c0896707fc0c444b18b1e2832253c33f02a1127603085390711122605d8704884715740f887e487871bb44e543b1886a05321b5c5650b8e3c721a9c65710f10cd61f985c50f7909466ca805904a23cdc73b4329856a054a193c49d09e90abe3038eb684ef181c1578276819f033c00d40e181960382185c0cb07f610a430c80e0854b18f4166859c84df02dc34541c5881621720dec55907d61a020d7c27111e5069e10b803503d61e020cecaad011a2c220cace5f010d062605b8d9e82f722d46b888348203137c2d240ff80da2b2a075c06d161102ae6b88e3e811f01b455640678a362b0a00dc01b13d5015602a8074803706541ac8195061a0f0c43a80670036023c126819503120c2c5eb8bcf09d62852033c01b011e09340ca82fb046e06245e78bd709d628f40eb8a248037023c028824d032a0d4417d83c3055a08dc055801b031a12c40c4819d061a0c3c12e80670c3e06f427d80eb094e106c44f8da481d7063430f81bd04e225fc061817b0202055434a8dbd1d21019e0478051049a06541a882fb06160f0c156823700ce02ac00d8197031a12c40c4819d0c220c34187825d01d605342a3815501fe030c2d98101054a191c22283b5123222f43e083790bea0cb40d78fcb185903ae0c681a712fe0ca407541a782f609c40628415094d05ee061810508fa16cc080c61104ba371c0de40eb832e063408081c504b209c41db84a8811f06541a88051032a0c3418583c3011e02ac00d819709620bec12e80eb129e25fa075ca2d06522a6a055c1950786006c0cb84b103120c3417d830f04ba05ec22280ab00a201d44a7854700aa040412184d106a203ac51640ab855a06541e1817b088a006c0cb818d096206240ce8611061a0c3c03380ab04b2069c39b830d064d) (ReplayFast.packedGroup 6 0xf7c1f7805709ce20dc21285f5023629e467c80351e0517d61f7871c80df134c6de806e818b084c6eb406f80de2f440158d151a5633dc0fa84e3006a185a015c4d307de17c424e806d079e1eec35480c5004a00aa037c06d09a60fbc02b84e70e8620dc2f884250bea046c53c8cf9079e3b2c3dd84410266053c0378ccc8beb17d45f1474389a60fbc3a1811b006a02143708ecd191a07d432a474389ce01b426983ef00ae20dc2fa871d97fa3b343a78e808beb17c41e78ecb0f7611043548133029e01bc4ad813f17bd0db626983ef0be20db2062c057106e10bc21b83ef0be201b41e7803f1d961eec22280c510e22a64016824b00da0fbc2b28e3b0bea04bc3ff45f5879e28a43df458182aa3ae2269c0271946009c61480ff004e134c2c08af106da0e6c679458181fe009c2c0836b03d61954586836d073634722c0c0ff1b32009c555836d1e822fda1b6c3cf13e60db44c18d8e89a7134c0138c7c89a7134c0138d990b021d0c01a80870dd21b8436a86fb073619542fa880f19a603cc6894655806a021c3f8871c89a7009c6cc858101020f7c0138743006a021c3f8875107363b647408655101e134a32ac0811a7a195468e4743804e36645e646138dd21b8436a86fb01e517d637086fb0dd21b5466e80f31a2d16062c08be503de33a22c0c1eb1fdd134e0c08d1e89330c5c2de447b87b60f7c62b4053839e00f4029884086db00fc20b867a83a715941f987b1079506ee0e981bb1172134a0eec807018200b2013c1dd07ae22a403e85c7072a15940138f1d12fe2b646448c2b072a11ec37786fd19623db463941dd872a07744628b1e83bb171c2b281dd1e3a009a0eec027072a07745e7426789ca3ce20eec1dd010215941e98473130225fc1ca8fc91f6a099c5348399101e2d32133c39504ce1b841b6808a84cf013c1ca86ed11a632c20eec027072a32240ee8bdb199207d401a85c70aca1f5404586e104ce30d4028839916e1099e3a186ed07ca013c23d8dc310660fcc2368135042616fc2978267084a26ca0eec1dd004d0c46723808b006a33d20eec56507a607744bf846d07e60e5464485c7179e044c7e481290f6a09e43f787f3045e09046eb87f706220b5c3fa436d806a31fa0eec0ff0702077402880690b8e088c1fb8dd707a6260403f85650b020db42cb894309320d0c2698015105107761ca8c2b072a2f3c1ca8c8902263f2465881dd0f46000c449427987a609e430986730955124e1078eb2891f04e409f8c3486270c4c7b64335821a31ca0edc8d31a4d02ce23b8986814b0fdc09a80a513c612fa013c395195e0e5463d8a490166076c46285c701fe0e542478f3518fe00d404286e10dda20cc109803f079e15941ca838112c211ec57283f3066a16fc67287bf0f3e06c4013448f949202cc0ed88c5079e013c1f28395119231fc7ee8cb1006a24020edca4901fe02cc0ed83cf072a123c5e78043040e1b0444185ad025a145433183990cf62a3443e448f879e013c1ca88c9179e010c10380970b5a042c32483990cf62e8c205845f09be234c6bf848e88f7013c1ca88d30e2e33820edc3951b322f3a059ca6d01660e541cc8b4c8167292446285c70ae2076c1ca8a6b1912047c07f83cf010615941c083f708f6088c4c081e71bae117404486e70ede16042cb86490926102c26980151c3602cc099823d068613243f3866704f226d463f45818b8e0fdc11185651c760f3c724807f0b0228a40bf831705260a042fa4a6d872a01446154a6b949203fc1ca8381040a11ec6154a69872a0e446244a4b8c6a150a524c395163d28b677e8a138afe11fc2ec852883b7076c5094a298102364c1e541db83b60e546594a1d805600b420380c488f73924310847a94270e5461541db872a22a45e7417f851a0c5c0bf411581562da207ac6fd0fe204542328ddf071e02240ed800301e912de5ab8115096d28462b483be836706cc12d49f7823232423dbc7b70bd922661e98ee88cab11e456045798aca17142dd456389e21aec22c862d19d5142e32a850b0af10db61e985c5113105ae2e5816a836b06d41b6446388c6158a4facd8f06ed27ce1e787be93e32cf40288bc293df2e1c0288c4093d707cc76c48c78032231a4f2cc3b00a22e024f1c6871bad12b62568f06891719243b6848a93c3139c08d8f0293971fc46fa43358aca0cd24b2c50712c90e761ce8b68938f02ec34547d188be136c3e88e829387330c6cc8b68937f15740f68d6893771c5c63a4625816e18940c4492b92562d1a4dcc50f0ea218147fa41dd809e0772079c1370582043c079447787e611da2e8c3f5160d06de1a18dd680a7008402981b70331151e23c886e88ef11dc2b683ca838b151c0e280b88a8f195c2a385d0936f0a5c148814d0e9926ce27684ce935b13ac2718c2093531bf438d80f29133159444c49a58176392a478c66d0a9a23c23c9cdf909451d8e3c98814883b19cc20e450383ee195c08e85028afb195c2738ea10ea21db4302857c8847108c75043c18176080c09083c08ba3195c3b1446188c217423a3c3f31c7a1cfa2b1c5630e8d268e00c8dda93330a544b9813291530f5c10380b71151265e46c8914930f0fcc71d8d850795260e2e38982930b07f47d4496f92de1c9a4c1c2050cc6383a2c2c63908fd0d9e1b3858481b30d9c06c41b386ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2e840988fc716e104c62e380ff045d02961e780350b8e0fbc2b2807f00ba088c4c081291052375c22e8ba3026a0d0c4a1811b1bea137c49a86e90dc21b9c43c8c890daa1d2438481f51e7a029416e8171074a078a07bc1eb00960c4c1f785650b8e38ec07f80f702e6325a07bc04b062606fc01a808703b603fc2e3802b017a08bc07b81310d5223ca117c3cf07de159471d8081145222ac2cb837b06ee005430583890a6a228a0edc6e10dda312402481da837f0fbc2b285c71c7603fc025807f1c92088c29a87a91bae04d41a186871c9e109426580db02a206fc6928eab0a8208ba0dfc1bf115508be692822f1a4d0c4e0258bcf1bce00ac0258b6084b3194c48a834d026a170c17c422f88be137c25e404b809600ac42a41a3827e0464133404b80560e840138b5f0056012c49f402586d6171c2b2818108da009410a80230a36145419c822e80970fbc2f8804b11a20e84036802b06d607840d1839b16fa00d403680870dc209645a08f2b0f460c4c270861883470dac2e3803500da00ac1cd81a316c90c4e41f8b7a84b32d245b68e591711068e1f785651c7623440c0846d004a085401182130672068c28d8515045f1edc3308f648347068c5b642158302008c1f785651c760f4c6eb85bf0d2a14d420e87b6804b0604012802307de159471d83d30b2e19cc33085050f6d07861f785650b8e38ec1e9807f00ba392411189811c3614d43d4846f11621fb445084710c06167412084f306d1012e015804b10a906ee024894e814b0294709404b8056012c1d08b628253171c1f7822313021ea42648dd6809704a402581eb0ca9068e0f08b8880970e84025802b1681012e094804b0346117c26d83db006a06ec4e58776834704a4025802b0742068a0e0c1eb006a021c37487f10daa1d4443283a507f1068e797807f07de15942e382231bae1ea409a83430346139c01a806d1bea046c37086e70df61c241cd816f172a0f3c455894308ba24d443c8c8d0c920b742cb884914522dd2094c12917a106fe1e78a2908fa223a0ddc05d0b8e088c70d80a5814a1ea20c3c425097104a61d0804b025200ac0c38b3903470fbc2b285c704461ea42e084cb1c9d061e02581290056117c26d83db1e5e01741f7806d0aca171c1118e491c361ea42e08535014a1de43a98ea507362cfc7278b330d1e10bc1e7887d13e904a61d0804b005604a459c818707362cca0c3c3ef0aca171c71d806d02e71a3400a801d0f3d04a622f84db00562ca42e3804b07de159409f81290e9e3a0a094c3df0dda1d2425a8e4081ef0f3c1f785650b8e38ec10289831106363c28a851b082e0eec243406f949615e2025c02b004e0e845af402b80a200aa01cc4a7015900ae269803911a200ac03e8ef100760fbc02b8723106e035c6b282588057134c01c802b0096234419a8bce8097134c6de804b09a600e4468802b00de33245f38c39156a341a037c4d300722344015806f01ee0dac64440f7986a31745dd8313037d01be01c836b00dd031609b813f18ed01be269802b0072012c64488d107de015c2e38837084a01bc70e8fc90dd21b8436a86fb01e631ca037cbdb181a0fa416081e90efe03dc34380c48097012c269803911a200ac1b588008097012c037803900562ae45dd822f189101be01c836b09a600e446883d30056015c0378ecb106e04a40dd406f991233545fc8ff90c260c42025c0390056012c4078cf48097134c01c88d10056203c6248cd517f2349c01a87a30dc23a5a01ccd9900de00ac269833b18b634146058fdd1b7a00e409f8d428073350c1f4851100722c5c58c83ef00ae159470e88cd0dd21b84372800b009a012c38886ed0e921d04391883701420dcc29784250426171c0f585c11ada061c34381c10bfe130c10a817308d2068a19dc4d31b7a01bc01584d307de0db45f38c391a0e00dc19d8df486db00ac615806f007200ac26983ef06da37d43708ecd19610db60158bce80df00ac269806f011a106464b406f8056134c037836d17f2312467a8d2507de17d21b6c68101fe0db2340c4d3079e3b2c02b8837025e06ee222802b1912134c1f785f100ae20dc1e787bf0a2a3b2c01f8871153206ec11e824701fe16b416d863b0c1d01be01584d307de15940378cf50aca134c1f7806f00562fe46928c490beb00d46fa833b1b7a349a19dcecd0dc101be0408057079e0cec03788aa8057366401545ef87be04fc27184ba883315941eb807d104600ec1f7806f08320fbc2f8879e883315941eb807d104600ec1f78057106e127421b8a1c80df1efc2f88d9280570e6c2698dbd00de1064269802b11a217d461b8c33189a00d405a44198736134c6de8680845f134c1f788d108da26dc0c083d31d961efc1b68421083214542f781290bda08bc3da468180560dac26983ef005601bc46885f50e4614d438e8681198e04347fc80888e3b0fbc2f883df11a20f4c03686e10dce1fc438487511d4a1c7408687a31a6219b40948f3e8e3b23440368ccf19ae336409f84e30b8a19b42798f3d068e24a2340c0350d021d6404245f5901e00aa117c6610d2a171c2d6822f1bad01be015880f179500ae1cd84d31b7a01bc0158bb7186e312c626811b006a139c1ed8f02805701b41b6802a80df0e6c03684d300de0db46de85f51a562fec67b832d006a138c1ef8f028beb) (q (ReplayFast.packedGroup 6 0x82c2cc83ef0aca38ec1eb83b701fe08bc08380c31cee00a4060812b1d120c8c1928641124508be24e83ef004a00ac105818501fe159471d83d7044e0d5c033422780be370414c40679f3e019c12b402b804a089c28e802b11860f5c4e283ef0aca171c07f8e3b014a04b2113c02b07ae2204012421580323d5a107c6a714c5029604080a483c325244a386b51259074e51c8a2f05c629320e3c40b08b106de20183ff08b106860d08ba71a51060e50c8a170d6a28220a4c145044d04a62d988fd14ca1aac52240d18c463c7a015c133020e034401541078b8e0fbc1108129036e1ea2068c6a9004a041c02b8183004a041c0e782af0b8e0342083c0250402171c0a485990a3a06440f0829d020d052678284f7039a04c612b8107849e019e11180bc80571aa40338c8907de15942e38e3b01fe009410081490a3a00ac2da80e5115a0092015c6a900ce322407f80250402171c1f781d3044600ac3d48dd70f4a0b6c083813106b9041e141835b02a21f9c0148106829303fc01282010b8e0fbc2cc8149033636c40e782db03a6091c74c40f794c6297c3578a4281a325b47bd89bc818f264c4bc82d91335019e0e38025018e147407b83ef00ce04a42b285c71c76080406880ff0b6a039445641839f3a235a068c14f025e15dc01285c7017a078446e81d3191a04fc61240c787de019c09480f7025e15dc2b285c71c7603fc01282011bfa085406380d1039e073473b80bd087a0a2c26b85b90d220d7412940d1804a08042e3820f0b31031e25785c7004a08042cc83ef0252009c2db814d1e0a031c21e80d10336073c05e88e103a623ac46d88ef11ca10ac14f85fd0eca1f640c142158b8e00941008599025e15dc1f7814f041e073c0e680bd1e0a23740e98c8d027e04e4618420f8fae066c27b860d04ea095c46b80bc825300941008129030a073c05e41f58866135a07bc0f7038f04cc3548067101a171c47941498402171c0a481f50051034e0e380d305e228c416f8a3a83430e841cd8b988187073402f8192805315942e38e3b0402006401480bf018606640d08e89039a39dc7d7889e81ef019c2e38025026603dc0fa8f9d03c222b405e41f5840216640a48f05039a22920f0c2010a3a064414e82568293213c2cc40f782661aa40a4806707de15942e38e3b01fe009410089c503a600f40e780f683a7009410080bd11c204a447282f505be23dc3ae88e6830b171c1108184838f0d1c17480d2830339dc0cc41498102019c0128201118a171c1d0814900ae073c09981c7115a3e7415688a50301071e012803d039e0fbc2b285c71c7603fc10089c501ef209c0cd81990a3a00a4451810302aa03da0c2cdd7066e093a0a4c39b171104a62e382211bae0cdc12940f787de15942e38e3b01ee08840db40f79df2017c41b40678b8e0fbc11187a91bae0d0c0338577025e03dc015c0250b8e0fbc1118dd70f4a1ea41a18821040203fc0e386951e320524262824f05661afc1218f2110ee00ac0948c9283031cdc782859882630b6c35e812985ee25ea07bc15101b7036c7274067804a171c1f782231bae1e943d48343104208042b28e3b01fe051c40181cd049e0d6c35f84f51c1a019c35481330e5622ba033c2230f52171c1f78dd70686051c7068c9300571aa409982ea804b04a40138ca3004a00ac07f81e0805700ac0948b61004a03fc09480f70262019c6cb40f7804a03fc03e83d707de081c2d68639110623040c280f7004a03fc1eb8207110616b430483ef0aca171c71d807d1182228c29a85bf0b7618d41c48015092a08cc2a44129804e07d463e812906d600ac0138025025207d403e818107ae22a456c82070b5a053c1d08b9f16de2d2c0a081d283eb0094036812903c301f41eb88c107de06042b285c7040e16b471d83ad0fda14d44c441db8c8a0b3a0cac40b1cc504a6094819480cf009410783d70aca01f41f983cb08ea171c4418e3b00cd04a601281db02520f5c2b2807d07e60f2c23a8477041e01b42e385ad1c7619d42f685350b76131c1c241db8056009c1d08b5f004a04a4036813180fa0f5c46083ef0ee2083c2b285c71306220c2d68e3b131219d429a8529026217b2094c129032b01b4012807d0056009c1d08b9d151606541cd8b9100861e7a0cac027005600940ca8b9e83a72dbc5c581e91b623c4a0cac3d7040e16b4324839b17221b0408587d0830b0f5c2b2807d07e60f2c23b85c7040e38ec0e9859b0f2a3cca094c02500560e84036807d07de15942e38e3b07ae081c4608f330c72166c304867f03a604a4509807d07ae230403683ef0aca171c71d82071e6618e42cd86090cfe074c23f813187fe398a094c3d70b3601b45148de881ef11fc1ff8e631459012e2e383ef044604a43d48dd706863832012c04b18fe012c01380251945029645188c0804b00940258bce804b02941b580f70096322405288d107de00ac2b285c701fe38ec0988025030a07d401a81c3169a2dc45d181130329061602580a511a204c46398c8903ea00d4089808b0dd21c440c281bf8a0e237a098c0ff014a171c07b804b191207d4468831300562e4c66a8c49022605c418886e1110e1e8c10982151a4d03de05280ff03c102960258bcf0626012c01580f7172607ac5d080a5169a00d41f785650b8e38ec07f8087026205cc5d141318dc2) (ReplayFast.packedGroup 6 0x28340cccead1c55065e10b81c08323287c511818f8d4e28820c5c8910d6618dc43b4185830a25ec4ff82e1140906160c282f305ca28aa0c2c99505be26320bfca1f0d5e282a0bac0f70d5a1ae43588a7482e707bc511416983ae28f2082c103020a0c0c10a413183b636ac04083ca82531a8434d827f0baa054a075c4f11ed503967978f7681bb020c25b40d389e623c2067c2d5123d032e311860e819307b44ba40b387a61f12012c289004902962e48efa80f317fc499406f87ce14e2029c173102500a601e8078804f0a7c18540258526207a011c1ed0ff5007623d8d3507d2314a00dc0250402009c00e80eb0036008c333866f0b8a00a435e835b00a622146eb82311ddd014e0118029004e0074075801b0d7a1b0c01282010cde17143f280b300a500a601185c5004a08040148885004e0074075801b0cde19b405281cf1d8614040374029804a009c00e80eb0fca080446280230b8a02940e7824f0442087401481291225030608f887880470094462802280a7244c1408175116d008e06083f30046009c00e80eb003600942b285c70402243471d80a5007a073c029830f0b7e14040cc40c18046009c00e80eb003600942b285c7040202940e780c1110a066c486830e818300940e7803d0402171c0118027003a03ac00d80c11c1a0c3c0cc85010b7a00a402940b3836208c42de406b8bae178c33f40238046007401285c7040202940e78ec3033614041b8854280533d545814023804e0074075801b0b0e00942c980a5039e093c110821d0b26161c0e787e501d61eb407288d7004206641b8891280370074012856500360fcc01185c50d2220d40b44023804a0bb40128169004a0edc00d801d00461a6430f80a50d2a3a2401480b30a3a0ca42c485950a2e0f4c1eb803d07e612bc013856500a2014c2df8501062e1e040da8199019e0a4c0d2826308021014154830d029a09c4656806b0c2a189c4d38995134225744a680cb084e03243b440b3803602cc2e28ede8167171c01281310b8e009428e851701a6006c1f9801d0aca38ec41a817f0d2a3a2405980dd031e00a41db8e0e8167159403e83d701650376012801b07e6159471d801d106a05fc069803d04020bb412783d3043a16e407288d71c6e008475480dd055e0662069c5c7004a04c400d83f30aca034c00e80271d5e06c42df823303c232b20b4c5c7026308042cc40d38b8e00941008e0f07ae04c200dc0250402006a060c28d066e0ccc24c4029807a07440c581dd1eb9006e012801b0b8a15947798e3b0b3200740bf80a5007a073c01480c106b6014c2df8501116d0306012801d003617142cc8e45004600a43d28565014a073c1eb86b3075a009c12785b90182034c15780dd8d5204cc3144029804a006c2e285651de638ec05281cf007a166400e8e4500461a3c744817f07ae0edc1d683591f52087401482630252073c7d4821d06b2039415e88071f5e1cdc21880fb01b904a6072862d1c6d00a61698028820f0dc409440c3943628243558a18804715941d785891069006e00e8025004e15942e388c504020bb4779859907a638ec28e817f106a1a7c22b85e5014a00f40e784f509ba008c0618053003616fa029c0250402087411b80528037145c280853f03320a4c00d843f10ce1162061c60711f1008e1b8832900460c7c060cef71a25029601288c5003a01a2011c3710652034a00ec01d07a600941f785650b8e220471d80250a3a0f4c4e283ef0aca0bb407f86610fda1ff474483bf0046229a03bc077189a04dc66b4077827e04e4619402b87de015c068849d1db50076012801d039e00ac00e8025041600f47d983ef00ae034424e8077030a0392033c14712e5012e52f820f14c100a60958320803b012c0158025138a0fbc2b285c701fe38ec014898311023a2428e8439016600741c34029804a012c07f80a507de15942e38e3b005600a478081071f2100a61db8025009603fc05283ef0aca171c71d802b0b22041c01483571f2100a61f785c701fe00941058067018606441928029025502961f785650b8e38ec03e83d7118211dc3de888080bf0fbc24e85f1044d012e02580250056082c02f875f138a0fbc2b285c71306220417680ff1c76121428e8315014a17044618237035d012e012802b0416017c3af84f5004a017c015820b0ebe23140d0802501fe0fbc2b285c71c76017c440802b13063a24060807d11820bb43ce89c50a3a0294105875f009605a40cb83ef0b8e03dc706828f030a39840db4169835a0aec0b4819789d613946584169829e290c4eb815f12a10306012805f0056082c3af88c50342030401280ff07de15942e38e3b00be220401589831d1205a4460840701870fbc2b285c71c7603fc012820b020e030c03340c1804a171c02f88810056082c3af8eaf00cd017e01580c10cde0f5c02f81071c19055e1b881570335017e2b280c10b1a0fbc2e081b91c7600ac2c886630cea00944e28f01044203fc02f82990bda10ec1c340c18b8e03020c6c42514f103061d983b7004a00ac10589c507de159471d85990a3a030412e826d031a065c13a82fb121a033c02f802d05160d6419484f5090a17941ba845a8517159471d81b90c8e227414c4275804a00ac1058599018206441eb80668487251c4a586a7129108be5318a610d56290a060c0250056))) (q (ReplayFast.packedGroup 6 0x1ac15186490c3a0dc430081ad0d8617b451a82bb148618ec4a88a3d05ae059468c404b803602541ca801907b613841e786a5009613d43f5880f019e054c350863d1ede0a94146859703c2079c103888902aa02f40fc8c0882a71a9427083db0096033c47f87eb079e090c12080f71d9201e207bc6a502b5033e20d806d079e18740b484470a2a146c73183790ffa054c00a802f09560a041ca810b11123c0c1c58c0880971a940c780cf0d0e012c15a80f702fd03861e7822d0d86095c2c98168804f0dbc1b88453089a111c0138a3712a6294c52b83970bf603820c7c6a503b5009e094837108a611340b48447146e254c5298eaf14ae27e4032802682d311341bb40cf8d4a033a0adca1f031e06d20aac3f90ea21fc40438035190503de35289390482033e0e8822e80f3033c7948bf4803313842b8806d012a0f3c1b786a500360b5410282a501ee1a240ec84f5090219e478e8f2308363ccc53b851b0b06006452985f911fe0c3417e8a37147e18cc32d87ab02b61cec03c840d12a60fec2248a5681ef02541e786a50036081415284e100da0e5407b86791e3a3c8c0aa8f331de6146c407841b0b062264093801911fe090c1a88357046e02f40e088bd04b61f3c4a240198c3a111c45e8409003219ea07bc095079e1a9400d8205054a13d42708939040a285435280f706ae08dc512817f00960bfc0b4417f865206b428d859881ef138453186a5148608bc07b86ab0cea1fac116837102a6279c51a82bb02fa2544687816582ca1f420b9c6a502fe06d204ac09502e632c20d0c1ef11e9061e1f58d7682e702541cd8c9a82ab19e4025861d019b0f4c33c82051e3a3ccc3c94095834a0f4c27280cd0d4a006c0ee821d19120d340b98207196a1a240aa83b9016e09bc24a8095002a048c0c38ca282ab0f4c00d8207054a32240d0847302460a1c36c8279105e055475c899f141e0bcc51941a19912006c3e9848f029e08cc1134173819a06940ee821d19120d3427281a1077205cc5e781e7006e046404586e70e123cf409a81a3194505ce0d280cd03ba006c65a8173179d09764ac8a3e834714643c541738d4a1a2410e8c8907a6006c0b941a1803603340d281dd043a322465a8689069a0f4c352825d040206840d1813f1855097664483d300360a940da81a3027e07bc5dd423387a60a944e7895f093e16744ee82d105ce2742118c4250a5e0e2a113c48f029e089c7b789d2844f123c0a789d8843b3c8c78e85670ad2155c07f84e503a61a241f3821d077208c41af822718e508c644c80cb077e393c585422788d604e4366421d8d4a006c07f81d30d123c742b3856907a6081415286791de6087444c83bf0be23d5210ec48f029e276a0eec0cd192d069606681dd0d4a13d4352801b19120d3427281a503a5086609f8ed511b2099a0d2c6890349077635284f509ca033400d820503b21a240e941d98d4a06945318347059a3b0430386c7049d074e00d8cb483833cbc58a41b78c7a1a6c31f83ca819b0e6c066418780a20fc4709878b0072086c72a828303aa095a0afc34d03a5033600d84e1030e033464f868907a601b4352815f036e0ee40ec8207016e07041528a23092a025400a8123093e16747798a770aae0b443c68a3f08d60b9c66741d987b613841138bf682bf006c0c380cd193e1a241e9806d0d4a057c10382a5038232141a681a3026a1fe403b41c1840e124c4b88f23024e160c1de85690ace00540658395077e0e1c581415f8d120f6c27086a5176e04fc0af8bef069a06940d18f6f140227520d1c9db0b02293a0afcf1d0aae085c2d588e2819b061c352801b09ea057c27086a5019a13840d18bd4836f138435281b7019b1a2453181a50d42222c7b7869b059a0d341a48343147a18c430380cd13ad06de5ff81a3816e24e20afc4e10d4a06dc0ee81a2819b04e40af82c3072a254439a844b08a21d9c52a80cd14a1068e0d18d990739068e1ed84e107f21d3c37687510eda22cc60c8bc3034612b409f8e41040a076450a41b789c21a940ee8c9e8347306445a8bf4830f07040d181b7006e0f6c270801b04320ee403d83f9043a04640c38c86844f0fe40c3c3f100ba1a241ed84e1030d086601b83db044d06de0d183db09c2006c64f868907f20ee40db8c94830f1d3c0c38a890e92084c29787a91c660e320d1c1c107a60f6c27086a5003608c40d18ee7006e01ec1fc87510fe2391c0f382a5043a3edc1ed84e107f21d3c3a486ed072a1a243528a9f027e04ec02689db1c8212fc26081551d720864233861b0852293c3b4834f0e650876102803707f23c0c3a8810b065608720d1c1c104620f6c270823307f21d5c3858c2703463212119c3db09c23c742ab83f90eaa1e4440a8217184d08c600d8c9f006e0f6c270801b044f0fe4781875102161fc41958e4703ce27dc10ecf231d7a160a107c1a30232192a0e0c4e10d4a006c27a81c103bb1a240edca631ede0b340e8c1290c0d07061ed84e1003607040e8803707b613841e38f0283a334b4028811b172e00c478141c180360e6c1ed8c511a5a3a0c09f811b01d1061e1f8805d09c20f9c34487550e9e2a243c887490a5e20541c683ab030d06de544852f03f106d61528a2282e70a940b941af8abe085c3b1870e834b298c7b78a42834318f434d82cd0fb5030632980c08337) (q (ReplayFast.packedGroup 6 0x11c00980611c5e006c04b809c816b1fc437e8f5f1be9027602e8223105204d400d8b39165a2cec1ed855d10950186023805d044620a400d814700c2025e5b3815f16c901862738b3907b6056c741401383b20e8403080470026025c59e8e2f008e120414d8bab02be2eb204bce2f0026120414d809709023f6c79284e7022e2ea45bb8139016a000c71886ff0ea62b4a04bc3631675004e7178b691e4a139c1ee836300261fac07a8b2d04662cc2030c0ff03b20e840238061008e03fc5b4809706c62d9a04bc3dd09ce0fc4797807f1c9e10bc14f406196d20d8c5b384e7090204cc35483f11e5e0f3c727842f01aa0ddc2218441135e153c4d5401389022cec6478b7701ba157c0f782c1002609f2023c0ff00c2011c04b819514fa027449582030d82042c1338242813b027453e8657023a1f441338b4e832b025c0ca82030a761b0408583df09ce0fbc1fc87510eda398c2f8840b04ce3c94246419587be025c1f7801b0be2099c152409d80362d441ef8a9307de3a843a782671fb1025e5a983df1386025c5c7853b0cb22de204bc4e7012d011e03081db032a02f40238b6916ce09740ee8b4503fa07cc4908ed91d5617241d186e716aa1dbc7c24047817a076c0ca8481167a2ca459d83ef07be3a8432c87510e9e2cb430286ed0aba087459c8479137e2cbc0fe868d10b210cc00f8047013a38fc09a82131332135c2d8825283b706540ed8b31168e323c12ec3df13d5076e12e826116a20f7c0ed425d96522cec0cbc3df0845065600d8b6880c3065c03082030a761b04085819509ce0f741fc87510eda0a9c1348b42832b3c9427383dd07f21d443b681950919025e12e83f880c3065c07f8097056a168c03042a589ce0a9215ac4e707ba0a961fc87510eda2d6c5b28e7316cd025e0298043012e042c152824384862d3a152c7eb09ce010c04b810b07ba0fe43a8874f0e360a941518b82854b090c3878c8c854304fc150821c832f065c15242ad926a158428d88bc81eb0ab41fc8007006a1d4407a8b6a832f139c5a081970fd602ac5b3419796b2065c5a0417d96a205f45a242af970a069e2af81a6855b0fe43a887f1071e2d5a154c559042e07b40b88853001a21a2152cb29054a2ce4153c3dd1d421d3c37682171f16027a152c3dd1d061d3c151c6ed042e3ac46ae423384662cba08bc3dd022e001c78142a1854e390214ec5f101a90a6e727843703f238bc1f8807f040a0a740fc84ff0f52086c14d429f879e081406a8377081621fc1fc88ab0b3e1d4422e848a853b0544146853d1c0215fc45540d5879e146c06a429b879e2224700859a82630b3c321813080a70f3c02941d58c5a0752145c3951851035645e8a28812307e402e807f07a2010c25980b71cc602446b280d50f150a2605b889484f3193c3e8415b8e9e1d240ad427587a218e425082739b5e395a029c3ed0be2014a138c00d10790186346878f10b201844444269832a3d42133ce630f1e0f4403e885908ee206a131c01b195109763a8876d0c0a0712121c19510bd08ce232855f069607a436a80130e8908be1f8805d086e10cc01c422d87ba108a113c1f70af9087622f873083c300d474683a683bb381c3f887510dd21b5c2878e6b1d41076e0f78ed883b30e845ae41d7872a301206ac0d5005905fe1ed817e83a70e5469041d18fbe31120e0c3951a3d06ee6de8bfc8333066445f41b5872a32aa0d6c3df07b62efa0d2c3951959064e1ca8c5483170f343268c4e830b0f1407587c082ff0f7c7e0413b884a01c2050cecd1bb101c602b8836809b0fa426f845f1ce601343b585590e61013609f845f1ce604743b587730dda1d24398870b11a604ec05084bf0ab605bc0268383065e01c20afc11b09c60f6c76c8f030fa215d40af417d9cfa18bc70341758c420e2a0b9c14f00ee242a0b4c3e9037505961ca8d3e82bf001c256415b9c9e3dcc3d4415580ae10041fe86c90059054e7278e7f085e197a07bc5d90a49038622f811b09be173a02ac31703620152067c0311ccd029e2878cf880f7143c2868cf880f31f7402b844501ae064c54c406b91be20b40fc404b8d0636a4290837e804f1a240c740198032074c34484e50036063a00cc01909c202541b786a50036012c344818f09ea12043f5880f0836009c1668661092e127c0ac8a53108e27040538a750be601ac7628a370542103c3b0850904d20b8412e406b80361a94166809508360f3c03581b50b260dda035ca4f05de252c0ac880f017a0e5403583a1171501ae46f83f106cd009e04a86a509ea106c40787eb079e006c01386a1111618f47b7869b1d820a94146827f1b4e165c31f8207111209cc12a84ab017a07e408583b902be2fc4674803500f5009e04a86a5079e006c53b8027129623fc11b8241144e167407b856912b2075c51f404b80320f6c27080950d4a006c02582cd00d613d424b849f09361fac0ac880f108e029c07080cf1d8a3dfc03c818502aa2fd2067c0950036033a070c59311bd033e1e7807902e5029e1e7822d0d8603840b480bd0b260d9c053824e80d7138449c806b019e297c0ba82470aaa279a067c48106de1a941b881ad0d8628d414d8a43083629442ff840f0ec214241a6826880d7138449c864900da1a9403581750482091c50a818b13ce3b1451a817d19e2343c17987d080d7) (ReplayFast.packedGroup 6 0x141c76587510e9e0ecc1da8605029a07f406e8697058e191c324896a829b3b340f1413d81b6001c0098071085e1094055806300a236f40d6805702ea01ac07f803f177a30541b2813f1d021d443a786050e9212ec2608f4b075611743438bdd137e2fa40e781fd11ae03740d7856d0592141c736864681b7004c05580631f4902ae035801300a2001c00d80ab039e3b8c06d8c17191e2f0408e81db07be36f40388a99183a109406f813f124d036e00980ab1dc6073c003806b00a200fc09e80db07de01c454c85a10892139c35481330351036e06d8395032e2ee209ec01317e6075c2ae81f11b7a2a6460a80e1835e141c73740ab80d6004c07f8007003600fc07083d1134a02ec73a878f091220744308daf0156218c2ef85f709f6323c0e580a502ca0c9c26e893b0ca60692055c0130f1e141c24480bb1cea367c0f383d1134a042c07f8007003600fc40e88611b5e218c2ef85f709f6072c052832709ba04f476780aa827b0e5449d8d170ca20692070c06b00260144003801b01c2305c5e081db07be02861f78dbd01423072070c01300d60144003801b002603845f08ab301b615742878dbd1cde3232070c007027a004c0708dbd035a089c54e8aa1176a025c5f540e1872a2ee40708be4827b004c5de8bf317d2075c0fb850f1b7a01c460a84251cde3a041d5874f0e9217ba070c3df044d036e1ca8bf08157324c0ef8c8c80d7203c00940078026203c003400b87be036a003c195000e002c0ec406381763342005c063000e002c14580131b320f741218fa48017002c031c0070369002e003800b002602ec6cf820307ba139c1ca83f90ea21db4302806318b20714621406387ba139c1fc87510e360e5400980bb1b3e080c0f38ee100c6340c3878c8e80c70f7427383f90ea218143b68395038a1e142878ce88017001c1ca806307ba139c1fc874f0dda002c3f489e0801719641ee84e707f21d3c37687550f221d4438d8605072a2aa45538c070ab208b410b88e30a1616a471f813d0a62002c006879703ca118c230406398b205845dc400781c2001c009805102fa05fc055889700c601ac6ab8d0f01eb138c30c4063802601440bf8063029a27940ad890280d7004c44b806b034e3432055c0e1000e004c028817d02fe02ac6aa80f518c204fc1fc8fd501d10386003817d002608ac02880ab00da015c0ba8c15177a306460b813f0bb60f3c44b8be915f6157c10b81e911c62fcc37989350f22205460d400782fa02ac0cc800700260144031818d157e225c205824f13de31a40f580e0849f139c44d86191a21063608d805718d6356c44d840b1d960ebc0c68386800f0664009805102fa05fc0038abf112e102c121811b13c2217c01a8c3c800f0664009805102fa05fc055824f18ce3a844f0874f000e3572127c01300a205fc121cea113c21d3c00083c28333004c115824317a902ae0be8195002608ac12780ab1aae30646318e81153e1d4400086e28157093c009822b02fa065402b819911ae06bc28382690ab202ac0f98e6e815702ac62f419984e2093c0ca84cd033109c61278013045605f40ca8269982a01ac5de424f832a05f4127817f02c2004c115806309ce307c4f8845f07f22a7c138874e849f0584121c01302fa065411584e71cfa1d3c5e98061176505860f98160845702ec3c78aaf1cc5078e4df8bea835f015c42d41619d561fc43a884e707f20e8c1d28160833302ac61d419580a2004a0becdbd00250586009803f1d56046c1be40eb88ea03aa0a6c4e709c6317a06dc2c1026e26a43778ded0016002456b81e280730fc402e878b01b600e2077c22b01dd004e1cd8012825b172c336877d09e61674799854d094613f4508411787aa11cc0918db7118e12a206cc05d0f1608bc01c838d0a5a036208ac12d1ba5032607f8161029901ae09f84e311d239f2023c1e915f5004e1d0801316b9005e2718a9f0002185a009c3a1008e0e8400980170086162c5b1402f842e032200bc3a100262d8c00b8799005e006c5b3809b16b100be121801b16761ee459c89b91d01005e07f801307422d8c00b802f168201fc1f88f2f032900be01783cd0836237c3dc87990a0e04540fc8e4f104a10dc035888909f6210c4f687a905020a343518d5f02a211cc76e892f18ca0d7426c85cd049e23fc0f38bb10f0a2eba08acb53169e138c0be402f94f62ca403f83f1005e065459d402f86c62cf200bc0ff0742004c5b183df022a06642c5841b11be1e6400a8017005e0eec0ba81af022e146c28a8d8f09b222c4330891102163c0a0d7c2af175906661e68a7b16762cf410b858b0836237c3dc87c70fd60eec59c8b3f135a2cbc6c78199035e19845968edd1661094e2af8fa0822b0e840098b63022a2cf410b80c904871e64597409f8bd6027a0eec395188d05860918473151e0f541f6843309da2024183873f1b4224620a6c3d500fa0fb4219846d136e05840ee83cb0b6e0d0c362814d05263802119c033190503362e584f30199087634381dd89da396a0edc395180d07661ca8ca4832b162c46f841b0776146c55141758c4605d20adc1eb1875045e28a851b08360f3c22a8e091b1d03d62718d5481bb2114543409d879e15a443f89f480270e840098046812f047413c804c80c31bb41504047872a2d7a009c3a103b2011c04881d90742)))) (q (q (ReplayFast.packedGroup 6 0x1c6a841a9800e32ca0d3c007181506960038d448333001c6a44197800e350a0cac0071819064e0038d26831b001c64b417f800e2b320bec007196105de0038cb482eb001c6574173800e2d820b6c007179d05960038cb682c3001c567415f800e2b220aec0071a99056e0038d4682ab001c6a9414f800e31ca0a6c00719c504f60038cc8825b001c66f40f5800e3392074c00716e103860038cda81bb001c69c40d7800e34d2066c0071945032e0038b9a8157001c67f40a7800e300a050c0071a65025e0038b0a80f3001c69d406f800e341a036c0071a1501ae0038d0480c3001c63f402f800e2f9a014c0071a11004e0038bf8801730ac003c01300a20e6c014839b000e002c00d8078800f0e6c035802f0142001c03583df042e01ba003c395000e004c5698e811a3a36f4695402f872a002c03683d300c20804096809707be0fe43aa874f0f221d241ca809707be001c0098c951942015c6de802f19350286003890480df1d443a787f10dda1e9c042406b8736004c0058d9900d6015c0038aa500c2085c0368dbd17fa235c271813f01be390437986f10f221c243bc816d00de0cb420a8c00812709dc18f406187360182017c13f0d1200ba030c013001636641ca801b000e01845ff8d2119f636f407a8d2e80c30f7c03081a70125025e003801309c613ac6918dbd1a61024e030839507be002c036800700262bb467980571b7a33e4271813f1d0203a4049811b02321a2467b8ce7019a33f2030c013001636640038be30026002c6cc800700c23004275806b00ae0f7c6de8bfd027e1a2448b80938eaa1d3c3c88749005f3fa40174061800e004c0058d9900d60f7c0498bfb1d421d3c03081ba8127004c0058d9900d6001c6de809317fa079c7764093801601b403dc3d30259002e1cd800b000e3272005c39b0016004c0288029800e309a005c39b0015005e2e48da30d261b42005c00b0052001c0f98017193501e60038c9e8053004c6de839b005101de0c2866b0d9d00be2d382310981002e1cd800a8053001c749400b805200bc0058077002602ec7ca8079072a01ea03cc007038101de005809b0025002e0058013072a001c293807900f6014405584db1d061d3c03b89fb0a1e3b3403083ef19f501de01d8057017601da03dc01300a2001c6238afd1602347406e80970782344a03cc01301760e5401d80071a3e01ec69584e700ae01de4a0893700ea08fc3808e1080170f5400980070a4e00ec02880bb12e2269407880930216053c03b81e71212029c271890709e6127c487857302e6002c2e683ef1c2100be0038bca80530e6c050802f0196035c0098051000e36f401480790782077406ec0070cb20372014c01303fe02ec16a802881bb0e5466940cb8142004c028802f000e0e5406b8dbd09ce032c6798c470a1e19641fc8cd30ea20f042818d1281af0e5400380131b7a3472065c00707b20f7c62340ab800e3262017c02f01420e6c00980bb00760f5404981e700fa25fc2ab80f112e2269408580511b7a002e1ca80071a26311c0058cd28143004c6de8fa4805f05f4009802f1f4a026e05d83d50d1501e600383951a2500be1cd801300a2001c0ee800703a6001c1ca802f19e501ae0038fcc805b0fbc391853500ae05d441b803f00fa0f443c78e630a42055403c80ca800f001c00d801300a200b461780130136028402b8007106e01ac1f7811b084a29e4016801b1981026e1ca802d04c6001a035c007005a006c0358cba805b02840b0802d0026026c02b80a100a204f446b880f035e141c2ae81f31cde36f462f402d8026026c02b80a1000e20dc01688d7015607f40e783df02ea03fc01f855d03e6036c21781af04420d4406e85070d2e0b1c2bd83450dae3baa016c09b0026001c1f787231aca015c01f8535003621841db802d07662074050883702ea03fc2ae81f301c236e42bd86490a0e1adc06d887d01ae1a5c16586468137026c0b080a08137026c0098051101e064a04dc0a102c2028405580130136073c0fe855d03e603842bd85070d6e1f5c0e48ec30e4a05dc228893081c30f7c3c486d70dd61d54711808902ba0fe204dc0a1072a01ac04d8d00815703840558013014209840af89c881c3004c00380ab00ae028402880e103e604f40e788d7101e05346228d6f12a905362ae80510af636ec28381d10d6e17242288e38827b004c0508051101e026c61d40e18156004c02b80a1027a053446b81f30aba36f40708c8c829b203c04d8cec827b004c00380a1010602ac02b883707de00fc0fd813d039e3e5446b880f1b7a16842248f2d0266154c2e4824509ba25e209ec0a107be004c40789550dd21fc436b875107f2138c6de89bf1a19036e21b814c81570e5405580a10026014406d82611885036e055825d014102ae050801300a20e5403581f318aa345c4aa86e90dc21fc436b86d50df61d444928cdd0026001c1ca805118aa0f7c7528d410b9215744df857b1d0234042838d3d039e1adc71c84430a8d02860098051000e006c03580ab00c604f460b8bc107be028406d414d8f3600aa09ec0130156018c0288bb3027a036c00380130156018c0288dbd035a0fbc0ad81cf09ce0fe43a8874f0c0a05320adc01301b636f4055806300ae04f4273800700e210bc02881ad02ea0fbc07f803f153200ac0d7844507f2) (q (ReplayFast.packedGroup 6 0x203c3dc81bb050206d2031c071002e018c13581750f72033203ac12d0f720382038c01701fe0fcc09a813703ba04b41e684ed08da106c6b184ef099e19dc07a842d02b214aa031c10b021a04b41e6883a807f013c00e801b08f2018c03b81d7007e01c403a81bb036a37dc34684330dd21b9c00f85470e721c240d681ef04b101d600e807703ae013c031811b0902020c0fd8eab0dd21b9c39c8709013e007403a86230a8e070203ac04f00c6005c00e807703ae07ec32b803f023612040418099026602f4040801b01fe0fcc47088f70d0a01d410883b5009501c60278083003a00fc03b81d700c6046c240847900360f9403881bb1bee059c37481350e72202c18e82bf035a0d3432981ef05f101c602780830132007401f80bd00ee075c031811b090211e400d81fb0cae099409a831d0d0a04cc47b403f802e007403b81d7009e018c08d84810106006c07f8dbd00e206d404b81fb007e3aac1da86e90dce01d439c870900f2027e13d8279122901c600b801d00ee075c02780630236020c00d80ff013e076c01f83b500ea06b43298070813f046c240808303f6195c75582650dd21b9c09a87390ede202c15f82f902c6027a03bc04f00c6007400d81a901fe044403b82850522017c04b407781a203fc03b8083003605cc01882a880ef13c434885c906b201dc03a411181a2046c23c8083003608b40b98265006204d418e82a881a3006c0d48161002e046c00d80ff007e0ed403a822d02ca3aac274864f0dce1b7c3b7850712d1018e00e80ff02ea11e41f98017079a13b420d8d630e7e1cb44be86091405013e03180d102da005c2408489003603fc00e81a902c2053c133804f02760332068c01d02da058400b83d110c615ac040847701fe21f473140a58cae01f6030803302e501d60c98546807f00fc040886306f211dc6c84071890204cc0eb868511ee06e41a68135133a202c14a8331048e0acc4d1406381fe05d400d801d07e6005c1e684ed08da106c6b1873f02da01f416484a51cae11dc2b5867d0c1203ac2f6404d8a0e067201bc10d02cd007600e817c805b05a40b9401d803a00b400d817300623b5437787f1045a021a016c01d002e203c115802d02fa013401b80cc809b005c01f889b08160de41d78abb00e100de09f8083003608c4132402d802e203c0ba401d841e00740b680171cc6102c016817d1daa1bbc3b6817509be3d440a7402d8036005c29d81d702ea05f4015c11d043206a40bf815f0099007600e81730036005c2fb802b07a200b4390402b80e21094107801b032a07440d38e8f001a00da00ec173041e00ac00e40558222053a015c0170f1e0f4401f801b01fe3b8c03180bb03ae21846d780550bbe072c05280d1005500760538361003a065410781a708be006c03a81d0841f005c764816c839f0fa456d80da8373265c6e14119823209ea0cec7e107563e5a0c9c4350079007604c83e5003904ee1b083e5053d040643783b10639036e1af884c81a30b0c14581a480eb215c09f83e90dde1ddc6e181010276029a00bc01b031a0e7c00b407392e2075a01ec6910b920fcc2e081b91f5e368c3168224802f005c0c6402b89ea137449d40179fe605cc0d4802b002e01c421b842f084a17dc6de83ef00ae034407f817d00c2381c1f4813f156e1b840ba874900e60594272803d1b3901ce24e85c909e6368c74f8928807b0eac25d4017805605cc0c68527035201c421b83ef0e4612742fb8dbd00ae03441c0819d0a1a05b40be803b0176036c708807500e6112c00b816509ca296452d85b1049229743578a40806f0fa40d3855d027e3742015c2cd041e05cc07f808307de00f402b81cf01a236f42d085f700e200ac24e872311ae109421b8449002e064c01b82a90351064e55b8192841f0b340b98dbd07de015c06881cf007a03fc2d085f700e200ac24e872311ae10bc21b8449088a005c0be817501fe06340b28ab5041e053c16581d6859b05cc7ca80bb02d90b2e3328f4484e736a413942c980fa0f544bf42c78cae00ca161c6510cae066215dc65703f6097436e86e707561dbc39742b58aba0abe0f986da855b15740f9864f0db50aa60b282310c9e1842076c3e9029e03b450642a78cae1c4a076c0ed0ddd0a961af8dd48547020423983ca854316141e5429f8aba09d214dc1a900c2053c011817c8527143c0f68178809718e4025428b8ca606b2120ca190482291a140c031119d02e637b8088813f25dc4b280b8800b0fac10b891b03e60014000809e84fb085c48d81f3000a3b1c75541e383ae078c5034279826a0afc40542778242075a13acddf0dde37b2019c50f0066070c38940d987e20362138c07d04e9054e797815283430fac154411387d60a8a025c0450095023608981a0805b02340164019895e0062012c2810049096608e825884d310842d24263879e28a2027c04f00922d7a127c3eb049d09861e782ac84bb07ec045424f842e360c5394243867a202a11fc2930a7a35ca003c0071e2908c60038962845b001c3ad419d800e0672115c0071fb9089e00388008443001c1e441e5800e3f220f1c0071f69077e0038d4e83bb001c57241db800e2c720ecc0071635075e0038c8883a7001c60841d1800e303a0e4c007166907160038c128383001c59041bb800e2e920dac0071a6d06be0038d4a835b) (ReplayFast.packedGroup 6 0xee438a80a080b7018c0004043800201fc05b802d1dc2034429d83a910a2010c04080cb00a23e240548255015a075402d80f9035502b636886d3111a1a3c13940a9800203fc111821b019202fc05480ac81a30004028821f06aa152a065c5d30bba3e4c12f854c81930a646d1862d1119031608e8031057502b60008059028602b201fc0310921008600083f5011e37240958133028e11e46368fb1007e1d3418080150042060205ec001035202ee1b1817680ff01fc0004073806201ca05ac6f9063502c61e7820b0a3e224443f859e8093042400f8ef4806b07cc01a850f1ad60122051c14708221e94405409f800238bc06640118902004204dc08102d9024e049818281330fd403f846d083614ac3e68609189d025e7978515105a08fc29e85e10f520a341318150811f052c7984017802e05cc1cc807881130fc479787c881030004144802c80ef17a4734405380a60452039c87310f5015613483cd0ad60a8a029c3d504dd012601a8804801712040054047881621ec0be403b80020144040402d80ae00ae00b8172804f172411183f71c3602c44c88059028a134200bc05100010046115816c801705dc0be8ad502e900261dc80e0800f0ee4066400586c60572000c0010015000e2d184af09ca009a000c003000205f2001c003005600147648a48800703340158005000602640644001800205b401584af001215c4008802b07aa001c764818c8023018400b803b002201ca00bc009000605dc03b8172800f0d7c4e38007009205ca003c00702ea0f54004800302ee156414381231baa053a009c68b00c1004605d80f10535002600280090352001c0ba800302ee0044093812303ae053c09b80468023081c6cc81730d82015a006c297050a039c35d400980c206a40088001011e001c0d3820100f60714006800303a6157c10b881900260fac1c880a71f2a072402487b31d3a0024016400d8006000400881d3042e023c00381a70132080403d81c5017a005c0538dbd001a0652016c21d03290046008802b800e05d2008c8c30216083402082091d4e075c008814f000605dc1f581371aee1bbc37e871b0582085c2af80ee8023026c0b9400d9bba002637887790de61e441f5868909ca04fc7f48814800f00040b68007095e00ac044814f001a00b2003c02b01120fac003817d029e015426f800902e6061c258800d03361bbc00881a902ca0f5c103809e801300ac0a7817d018a02241f584811b3212240d4818d0ab2036c37a87031f76002410b80a28057032c04b81d700a60474044816102fa05cc05a813f00560864023818d02ca05ac03040cb812e075c02980891b3202ec0be81a908be04fc1f180cd03423e5403040978782014c04b80b58112157c0b981cf02f9025e29d818c80a7014c04440778092093a006c097001a0fac03b8096813f172c291409788ca15641f58275037a00243818fba805b00b40be4077802221b2029c3eb042e014c37780770f6605ca03bc0530dde36f46d980cc80a70014016860500a6063403b81f103ae0f04040c39f02e501de002802d0c0a014c6c6818c80a71e3c28388cb03ce07c413b86c0805b06a40028d9902e6015c07f8053000603340bb80178a660f9410b855f1af236ca002c16d000300040b98017000205cc0028175005a1ee402bc39f03190016000800502e500de1f681f4800b02246ba8df68003000c0bb800103c20182000c00502ea00dc00280571b7a235c0be822b01be02040008a80806f033408d827d1b6606a437787eb0fe238740c64005806e36f40be880f031a001455a814e800b001401b8057101e06340f08ac500c2075c03b88d6806f203c7f9818c805b05f40b9802d028202241f58036805b025c0168173011205ec09e409782fa00b40b98031009202240a780ed131e06a42af817510320a940c6402d82fa00b40b9803101123b5437786f30fe21e4404b8005800a06a204bc097031a106c448889903c6018204bc4731c3a042c059825302c900b60168174811b117c7724089800605da040cdf502261b8203bc4f9089e226203ac1c3005101c620b872c80c70ee40da404f83a20d8c0e9404d8772029a025c3b901ad00be0f781e9005d00fe1828c6d025500f603f81b2803b02dc714401787320332001c04f0106005c00e801b013200fc00181d7044e00f40268063009605340dd81371bee1ba437086d50df60232025c083090204bc11380bd0f6a075c00d83f303f6195c47088f70d0a084402583b3076a0202031cdbd01990136027801d007e000c0eb8083044e00f400d8961029a07ec7558265026a013404b403d802e006c038801703f6022437486e10daa1bec01e80f300e900f600b86ed007a1c5c1cc80e8807b36f440789bb0141000e00d81a9003a013c01f806300ee025c0018137029d000e03180ff029e02d4377800309e203ac34885c906b21d1c367866b0cbe061401e8727086a1f2c10987af0195000e0018164812f046c4b0826b01d204d40188df70dc21b9c376876f1066084c4b780f50c9e3e141d582ae80ef00746de8077019902063ba81008007119408d84e90c9e3e1443c876b00061bec7dd4077809e007401f8063023609ac09a8729009b258408d80170dd21b8437386d70dda1dbc419821312de03d46da840b009a1ada031c0170036018c038c14d034a))) (q (q (ReplayFast.packedGroup 6 0x6541f381c5017613e40d3808d03f21dec297856e8033000401e81610006003407f84ff0f1602dc0e2804f0052065404a80bb003100a600081a309fe1ea41f8800d08f23d9c014882d0b3100f6000800300a200d429d8068806b01340004003800201fc01e80350006006c1fb802b006203fc0b081a91fe6063415a83cd00aa1c1a01ec003003600ac0068165006205d415681a8806b0004001822300360034015805d0ba200d401e803102160214373876f035200fe0b2817d0f4205d201ec0010006088c02e85d1001a00d426e84f50f5204d474c801b005606a40f9822b007a25e4032823d12cd00f611580b8806b00040018125151e11cc79780ff006a07e429a8665006e12ac1e68dca806f255c00040358002049423987871b950086000807f07e2162c46f8e17008a038a001c00b0002000c092847300a20f4c33c88991c4e106c0c68e4f1521002e04180bc8007000404180ff0006002c1fa814708f2058401081cd0e96007c00a805902120b1401e4021800211e40a381fd001a008419e80350212007c10a85d11dea09b410d85e70d390086000803f02c211e40a383f5001a03fc208803709ae010c2418075088e011c081806700420af447f823b04b5011e00081fd028e010c024801f042a174474382fb008d01260008479028e00346368e190212007c10a85d11c2a011e11d88fe807f00040b08479028e0fd40fe800d01fe00fc26b8435008639dc08283090632085408440438002087c1a882c5068900fe0008479028e0cf40248830805300041fa8f67006e0d043d4400b800607f4041800d09ea1374014800b0c9200fc0cc815b032e010c34480190cea161c49e815714ba092c533855113d100fe01580cf08be05f2005c17d000202fc014800d0106137427a800303fa002c0cc8043003213fc03d810701f5002e0418003005637dc370816101fe02f400580b1031900a6000800d09ea014401581291d8227f4350869b0f520a3c13f85e5009602b4073843f038e01ca001c00100fe020c00680ff000606640ec815b00d602b402183f1040a011c0c681eb017638bc1e7819709ba06dc74540038006001600083b9013d000e041800d005613d426e80030b9a018c002818f08be1a240ef864f019d000e000807f001a137427a8003010600ac01d8221031a0ee41e780290abe07ac03680ab1bee1a241f886e1036e22ec3f1402983d601ba001c083001a00ac001806f038613d426e8005040a247450a824b13bd000e041800d08be021c27a84dd007e1734031808b000600a201fc001001a137479783f101fe00ac102803b031a393c1e7842f04560a7404e8dcd007d022e006802b0b9a018c0c786891bd6077a043c45f0106003401584f509ba01d405780cf0b9a1924102891d049a024c22b80c280eb0004006807480c70004006806302a901ee0008239049a384a008c0010022051c0eb880b069a07bc3298f6880f300c408f8353018206b203ac3b900f1010e02181a480c70d8c0d6403390d60002013c21f026100160008005035d003601384f3001a000405b801d022d0036000802709e6014401d818d083600340b680010076063401380750cd2197407f8033151e237c6e381f88067000403180a5000201fc0158031004e11cc01d818d09e61e1c085841b00ea19c4324806307ee385c0f2855701161ba436b8399036a062c0198045015501d60138473005a106c1e68c6480c7009c23980ff0102172c03d841301a602cc0f3840b0836141c085818d11f605b2023c02b1bce01aa01ac00102863d32013c02d004e02a4023806300560e6405380a10156046c0e1803480c700040238027015201d403189cd0446058407f8e4f093a1ea4212843701ca368c09a862d02da00ac01881f3010e1ba438880c9052601aa064c1f3005600c404386e90e220324065c29300dd03260f9802b0062021c373876f0dc21d2422f811b09be3b4c25e86491eb5011e000807500c6088c0b0802701fe011c02e8e4f093a052421b80e51b4639dc3168f9f10e9011e013816d00ea018c054802b008e0e64050404780022734015811b008e032426f817c808f37dc373876f008d03260008045044613541bc8507076a25dc40881d703622612054c063003606a2031c063015203fc0b080bb017f001c00040bb80020f3c1f88e4f085e110406a8376815301fc000807502c20f3c054802701fe02ec1f88e4f03f210dc217809d01aa166c4558377034611f443e81450a6e032205dc001009602b4057c02b015e0e6406e40af8002137c01583b9014e37dc2af86e111661f8a056c00107720282054c001004e03fc1fa847900e213c439f8e2f0152098405140a98002029605d805a80eb172c2e48063804e02f2021c00106c6056a013c001004e172401683a900c5009e02184f1004e00b4031c001016e020401580911b3e3b8429d804b00b6079c0eb806302b60b1c01440278002058402184f109b202dc04080ff00a200ac74c80af044620e401389910562080c0eb806900ea02840da82c7015501d6000807f06c2075c05788030c5a04d41fb808110a20f4413880fd0d960f2c343855700ea06bc1f081a480eb02940ba40438002020406580b701fe00ac01680911b3e3b841d4853b03ce075c021899100961e3c283805b00c6056c014823300ea0a9a031c0010ab2) (ReplayFast.packedGroup 5 0x56000800300a5003604d816d000202dc07f8003002a005c1f8805d0f16009419f800d1df2393a00cc07f00023a6c05b80030031005e00080b70056005c7708056802f016c0008017016e000c7f9818d1b3e080c0eb83b901c2008c0554017800200540258001016e000c00b40198082036200bc039000100560008161016e03fc00183f51b92023c0128299002a005c0eb8e2911aa080c1ab862504ae0aac15b82b90a4e006402e878b045e32042eb85e300ee0b4c2b18228803320ac2a240178002000c16a80530352018400c8009801207dc01581710582005a004c0010006002200cce2f00010046000810f016e384c10981f700563e0400840178b1e0a4a00ac0011d360144034800102c203fc1288ed1002a000c312881701ee13b404c40118e1a0a4a006c28318dd000e0168001000e01fc000801108e6006400180ff001a022444881d7005605b463c80611ce21ba438881bf02f1003600681650002003402e80170446174400883cd07e20a8c2b681490d3e03fc00c800300fe00041e683f1054615b402e81491e5e11cc0eb858b11be2a3c022867d0f8607e402f8211005e18ac2d78190802f004423980208023000403f8027028a003407f80030032004400d8161005213d400f83cf03ae217400b83f11c9e04c409987eb085e0a7404e8377079623b420f847d0cfe262a013c001001a03fc00180190022006c0b0802909ea007c0eb885d002e009c3d4878b034608dc09980c6804f000400883cf0006005c1f880270f51005e00080ff001a000c00c801100360584014801f03ae00ac0568017006a012c329845f019d00a603f8001079e0fd423c8071013a0f2a00fc00109b2137420881470485004600080030032003400884d901461372008c0190006075c006802b0022007c0cc80c50389007e000800d0006075c00c802900220b0c342834d0066013c111803709ea051c2e8801f02660a5201bca47049a2982019c00303ae00ac0068019069a0b0c42e803103f6097437486e70e721c2408c816f057e04d440584f50481004600181d700322174006802b03a206b40d2803100f2021422f86e9035e1ce400840298006003434281d7003200cc0d681a50ca600a2019c00d0006006434281d7058600a600086a902661cf427a84dd13610066000800303ae00340288081003207fc016803303520b0c03e4019800200ac0c480568007000400c8003016e3b4409082031d29000e001816c8033000401e8019012200b200cc0010032051c09a803d02c2000c00680ff038a074c027819509ca1a241f3855f005206341af804309f200dc44c40438e0a069a014c00103a6)) (q (ReplayFast.packedGroup 3 0xafc01d818d008a15747d58a9503ae03340fe8e4f0f52162c21b803f025625140a983208017000400380830006168c1b180bf005a0034005814c801b000403f81f90006393c117842f1c5e0fc40b080ff079e0274455809711be0a842cb82451e15002e0008007017e38bc0418363005600c40d7855f021a02d2004c00b000f026c003816d035200240308001016e000c312818d0002144c015855d03da3fd41c987830e3221941098e130199002600080b707aa004c001814f0352000400e81d700220022003c00d02da00540008007000202dc34583af004a010407f805d1e5e3a6c709801915c608d4136819f1ecd) (ReplayFast.packedGroup 2 0x3029e000400d800b02ed00060d48007021a00ac018808500020014732800f0dd21c4411680610056001c018871e800b00ac003810d006202143748711000a032a000c00502fa0004004802b000e043401880850dce1dbc37086fb0dd21b54002822301fe020c00181391e22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24004 : (runProg 6 (evenMask 217) (s24004,get4 s24004 0) p24004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h36 h38 h52 h56 h74 h80 h85 h88 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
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
  have good : Claims4 f s24004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4178,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1134 88),Z5441,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u121 Z2100 121),Z7000,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4526,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1380 91),(R (R Z5963 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,(R (R Z7209 u10 10) u74 74),Z2329,Z2329⟩,Z3208⟩,⟨⟨Z665,(R Z4771 u8 8),Z665,Z665⟩,⟨Z1532,Z6535,Z1532,Z1532⟩,⟨(R u121 Z2529 121),Z7533,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3447⟩,⟨⟨Z898,Z5110,Z898,Z898⟩,⟨Z1765,Z6800,Z1765,Z1765⟩,(R (R Z2779 u38 38) u56 56),Z3773⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1183 88),(R Z5504 u56 56),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2160,Z7030,Z2160,Z2160⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4626,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),Z6047,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,(R (R Z7256 u10 10) u74 74),Z2374,Z2374⟩,Z3262⟩,⟨⟨Z705,(R (R Z4809 u8 8) u56 56),Z705,Z705⟩,⟨Z1550,(R Z6628 u104 104),Z1550,Z1550⟩,⟨Z2587,Z7739,Z2587,Z2587⟩,Z3525⟩,⟨⟨Z934,(R Z5161 u56 56),Z934,Z934⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z6857 u104 104),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2805,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4318,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1241 88),Z5732,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u108 Z2250 108),Z7093,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z447 65),Z4682,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1455 21),(R (R Z6190 u10 10) u74 74),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2407,(R (R Z7284 u10 10) u74 74),Z2407,Z2407⟩,Z3300⟩,⟨⟨Z739,(R (R Z4890 u8 8) u56 56),Z739,Z739⟩,⟨(R u91 Z1597 91),(R (R Z6731 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2645 u116 116),Z7786,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3635⟩,⟨⟨(R u52 Z1004 52),(R Z5189 u56 56),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u101 Z1898 101),Z6898,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2856,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4438,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5848 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),Z7160,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3192⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4753 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1506,Z6258,Z1506,Z1506⟩,⟨Z2443,(R Z7372 u104 104),Z2443,Z2443⟩,Z3372⟩,⟨⟨(R u16 Z784 16),Z5073,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 (R u21 Z2719 21) 37),Z3715⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5321,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z6948,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2938 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4194,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1138,Z5457,Z1138,Z1138⟩,⟨Z2112,Z7007,Z2112,Z2112⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4542,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),Z5994,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,(R (R (R Z7240 u10 10) u74 74) u104 104),Z2348,Z2348⟩,Z3219⟩,⟨⟨Z670,(R Z4778 u8 8),Z670,Z670⟩,⟨Z1536,(R Z6570 u104 104),Z1536,Z1536⟩,⟨(R u52 Z2544 52),(R Z7544 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3472⟩,⟨⟨Z911,Z5116,Z911,Z911⟩,⟨(R Z1814 u100 100),Z6829,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2791,Z3817⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4262,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1200 u85 85),Z5587,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2194 u44 44),(R (R Z7044 u10 10) u74 74),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R Z3075 u44 44)⟩,⟨⟨Z346,Z4642,Z346,Z346⟩,⟨(R u91 Z1421 91),Z6067,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2379,(R (R Z7262 u10 10) u74 74),Z2379,Z2379⟩,Z3267⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4846 u8 8),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u27 Z1560 27),Z6713,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u116 116),(R Z7747 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3569⟩,⟨⟨(R u27 Z945 27),Z5171,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1883 37),Z6875,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2829 u56 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4342,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1245 88),Z5737,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u108 Z2256 108),(R Z7129 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3158⟩,⟨⟨(R u27 Z518 27),Z4698,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1483,Z1483⟩,⟨Z2424,(R Z7312 u104 104),Z2424,Z2424⟩,Z3311⟩,⟨⟨Z768,(R (R Z4899 u8 8) u56 56),Z768,Z768⟩,⟨(R u16 Z1616 16),Z6738,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 (R u36 Z2655 36) 52),(R Z7807 u104 104),(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,Z3666⟩,⟨⟨Z1018,Z5210,Z1018,Z1018⟩,⟨(R u101 Z1903 101),(R (R Z6906 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u88 Z2894 88),(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z175,(R Z4454 u56 56),Z175,Z175⟩,⟨(R Z1330 u10 10),Z5852,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2290 37),Z7165,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3196⟩,⟨⟨Z618,(R Z4759 u8 8),Z618,Z618⟩,⟨Z1511,Z6276,Z1511,Z1511⟩,⟨(R u16 Z2451 16),Z7513,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3378⟩,⟨⟨(R u16 Z793 16),Z5082,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6762 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2734 101),Z3724⟩,⟨⟨(R u21 Z1100 21),Z5402,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1973 37),Z6953,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2942 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4206,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1146 u85 85),Z5474,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z7014 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z295,Z4594,Z295,Z295⟩,⟨(R u91 Z1389 91),Z6010,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),(R (R Z7246 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3245⟩,⟨⟨(R u16 Z675 16),(R Z4783 u8 8),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1540,Z6584,Z1540,Z1540⟩,⟨(R u52 Z2557 52),Z7559,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3495⟩,⟨⟨Z924,Z5127,Z924,Z924⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6839,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,Z2796,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4282,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1232 88),Z5606,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2200 108),Z7057,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3105⟩,⟨⟨Z350,(R Z4658 u56 56),Z350,Z350⟩,⟨(R u91 Z1425 91),Z6084,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2388,Z2388⟩,Z3274⟩,⟨⟨(R Z722 u74 74),(R Z4874 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1580 91),Z6720,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2595 52),Z7762,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3575⟩,⟨⟨(R u91 Z971 91),Z5176,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1890 101),Z6883,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2837,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4358,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1250 88),(R Z5798 u56 56),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u108 Z2265 108),Z7135,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3173⟩,⟨⟨(R u91 Z544 91),(R Z4714 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1498 u85 85),(R (R Z6210 u10 10) u74 74),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,Z7347,Z2431,Z2431⟩,Z3315⟩,⟨⟨(R Z773 u80 80),(R Z5038 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1634 88),Z6745,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u52 Z2662 52),(R Z7816 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3690⟩,⟨⟨Z1029,Z5257,Z1029,Z1029⟩,⟨(R u101 Z1938 101),(R (R Z6911 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2929 57),Z4058⟩⟩,⟨⟨⟨Z188,Z4482,Z188,Z188⟩,⟨(R Z1354 u74 74),(R Z5863 u56 56),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2310 101),(R (R Z7179 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3200⟩,⟨⟨(R Z640 u5 5),(R Z4763 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1515,Z6368,Z1515,Z1515⟩,⟨(R u108 Z2467 108),Z7520,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3386⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5089,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u36 Z1726 36),(R Z6771 u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2753,Z3747⟩,⟨⟨(R u21 Z1104 21),(R Z5408 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1997 101),Z6983,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2947 57),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4234,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1168,Z5492,Z1168,Z1168⟩,⟨Z2148,Z7025,Z2148,Z2148⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z300,Z4610,Z300,Z300⟩,⟨(R u91 Z1393 91),(R (R Z6034 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2361,(R (R Z7251 u10 10) u74 74),Z2361,Z2361⟩,Z3257⟩,⟨⟨(R u16 Z685 16),(R (R Z4795 u8 8) u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1545,(R Z6607 u104 104),Z1545,Z1545⟩,⟨Z2577,Z7721,Z2577,Z2577⟩,Z3517⟩,⟨⟨Z930,Z5136,Z930,Z930⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6847,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2801,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4298 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1236 88),(R Z5659 u56 56),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2207,(R Z7087 u104 104),Z2207,Z2207⟩,(R u121 Z3137 121)⟩,⟨⟨(R u88 Z385 88),Z4670,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u91 Z1429 91),(R Z6138 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,(R (R Z7278 u10 10) u74 74),Z2403,Z2403⟩,Z3283⟩,⟨⟨(R u16 Z728 16),(R (R Z4885 u8 8) u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1590 91),Z6726,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R Z7774 u104 104),Z2639,Z2639⟩,Z3603⟩,⟨⟨(R u91 Z980 91),(R Z5183 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),Z6892,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2850,(R Z3983 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4394,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5839 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2272 108),Z7142,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3180⟩,⟨⟨(R u91 Z555 91),Z4730,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1502,(R (R Z6226 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2435,Z7361,Z2435,Z2435⟩,Z3333⟩,⟨⟨(R u16 Z778 16),Z5065,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u88 Z1647 88),(R (R Z6750 u10 10) u74 74),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u37 Z2703 37),Z7836,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3707⟩,⟨⟨(R u21 Z1046 21),Z5297,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1959 37),Z6921,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2933 121),Z4086⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4506,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1358 u74 74),Z5954,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2317 101),(R (R Z7204 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3204⟩,⟨⟨Z645,(R Z4767 u8 8),Z645,Z645⟩,⟨Z1524,Z6514,Z1524,Z1524⟩,⟨Z2511,Z7526,Z2511,Z2511⟩,Z3433⟩,⟨⟨(R Z878 u85 85),Z5095,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1760 u100 100),Z6777,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2774 u38 38) u56 56),Z3754⟩,⟨⟨Z1114,(R Z5414 u56 56),Z1114,Z1114⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6993 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2952 57),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4182,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1135 88),Z5443,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u121 Z2102 121),(R Z7001 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z247,Z4530,Z247,Z247⟩,⟨(R u91 Z1381 91),Z5966,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,(R (R Z7213 u10 10) u74 74),Z2341,Z2341⟩,Z3209⟩,⟨⟨Z666,(R Z4772 u8 8),Z666,Z666⟩,⟨Z1533,Z6536,Z1533,Z1533⟩,⟨(R u121 Z2532 121),Z7536,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3449⟩,⟨⟨Z901,Z5112,Z901,Z901⟩,⟨Z1791,Z6801,Z1791,Z1791⟩,Z2781,Z3810⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1184 88),(R Z5505 u56 56),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2168 u74 74),(R (R Z7037 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z326 u5 5),Z4630,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1402 27),Z6058,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2376,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2376,Z2376⟩,Z3263⟩,⟨⟨Z706,(R Z4810 u8 8),Z706,Z706⟩,⟨Z1551,Z6656,Z1551,Z1551⟩,⟨(R Z2588 u116 116),Z7740,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3563⟩,⟨⟨Z935,Z5163,Z935,Z935⟩,⟨(R u37 Z1879 37),(R Z6858 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2806,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1242 88),(R Z5734 u56 56),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2252 108),Z7119,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z450 65),Z4686,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R (R Z6194 u10 10) u74 74),Z1470,Z1470⟩,⟨Z2408,(R (R Z7290 u10 10) u74 74),Z2408,Z2408⟩,Z3303⟩,⟨⟨Z761,(R Z4891 u8 8),Z761,Z761⟩,⟨(R u91 Z1598 91),Z6732,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2649 52),(R Z7803 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3642⟩,⟨⟨(R u52 Z1005 52),Z5190,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1899 101),Z6899,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2857,(R Z4002 u8 8)⟩⟩,⟨⟨⟨Z141,Z4442,Z141,Z141⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5849 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),Z7161,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3193⟩,⟨⟨(R u108 Z600 108),(R Z4754 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1507,Z6260,Z1507,Z1507⟩,⟨(R u16 Z2444 16),(R Z7374 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3373⟩,⟨⟨(R u16 Z787 16),Z5074,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6758 u10 10) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u37 (R u21 Z2720 21) 37),Z3716⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5323 u56 56),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z6949,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2939 121),(R Z4106 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4196,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1139,(R Z5460 u56 56),Z1139,Z1139⟩,⟨Z2117,(R Z7010 u104 104),Z2117,Z2117⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4546,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1385 91),Z5996,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),(R (R Z7242 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3233⟩,⟨⟨Z671,(R (R Z4780 u8 8) u56 56),Z671,Z671⟩,⟨Z1537,(R Z6572 u104 104),Z1537,Z1537⟩,⟨(R u52 Z2552 52),(R Z7545 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3475⟩,⟨⟨Z913,Z5120,Z913,Z913⟩,⟨(R Z1815 u100 100),Z6830,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2792,Z3818⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4266,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1228 88),(R Z5594 u56 56),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2195 u44 44),(R (R (R Z7045 u10 10) u74 74) u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u108 Z3094 108)⟩,⟨⟨Z347,Z4646,Z347,Z347⟩,⟨(R u91 Z1422 91),Z6068,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2380,(R (R Z7263 u10 10) u74 74),Z2380,Z2380⟩,Z3268⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4847 u8 8),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u27 Z1564 27),(R (R Z6714 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2592,Z7754,Z2592,Z2592⟩,Z3570⟩,⟨⟨(R u91 Z964 91),Z5172,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),Z6876,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2830 u56 56),Z3876⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4346,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1246 88),(R Z5747 u56 56),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u108 Z2259 108),Z7131,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3161⟩,⟨⟨(R u27 Z522 27),Z4702,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1489,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1489,Z1489⟩,⟨Z2427,Z7314,Z2427,Z2427⟩,Z3312⟩,⟨⟨Z770,(R (R Z4900 u8 8) u56 56),Z770,Z770⟩,⟨(R u16 Z1618 16),Z6739,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u52 Z2656 52),(R Z7809 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3668⟩,⟨⟨(R u88 Z1021 88),Z5216,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1904 101),(R (R Z6907 u10 10) u74 74),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u88 Z2900 88),(R (R Z4034 u8 8) u56 56)⟩⟩,⟨⟨⟨Z178,Z4458,Z178,Z178⟩,⟨(R Z1331 u10 10),(R Z5853 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2291 37),Z7170,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3197⟩,⟨⟨Z621,(R Z4760 u8 8),Z621,Z621⟩,⟨Z1512,Z6282,Z1512,Z1512⟩,⟨(R u16 Z2455 16),(R Z7514 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3380⟩,⟨⟨(R u16 Z796 16),Z5083,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6765,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2738 101),Z3742⟩,⟨⟨(R u21 Z1101 21),Z5403,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1974 37),Z6954,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2943 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4207,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1148,Z5479,Z1148,Z1148⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z7015 u104 104),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z296,Z4598,Z296,Z296⟩,⟨(R u91 Z1390 91),Z6020,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),(R (R Z7247 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3246⟩,⟨⟨Z679,(R Z4784 u8 8),Z679,Z679⟩,⟨Z1541,Z6590,Z1541,Z1541⟩,⟨Z2560,Z7688,Z2560,Z2560⟩,Z3496⟩,⟨⟨Z925,Z5131,Z925,Z925⟩,⟨(R u36 Z1822 36),(R Z6840 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2797,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4286,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1233 88),Z5607,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u108 Z2201 108),Z7058,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z352,(R Z4659 u56 56),Z352,Z352⟩,⟨(R u91 Z1426 91),Z6094,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2389,Z2389⟩,Z3276⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z4876 u8 8),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u91 Z1584 91),Z6721,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2600 52),(R Z7770 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3579⟩,⟨⟨(R u91 Z973 91),Z5177,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1891 101),(R (R Z6884 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2838,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4366,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1251 88),(R Z5813 u56 56),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u108 Z2268 108),(R Z7137 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3174⟩,⟨⟨(R u91 Z546 91),(R Z4718 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1499 u85 85),(R (R Z6214 u10 10) u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,Z7353,Z2432,Z2432⟩,Z3316⟩,⟨⟨(R Z774 u80 80),(R Z5053 u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1636,Z6746,Z1636,Z1636⟩,⟨(R u52 (R u36 Z2663 36) 52),(R Z7817 u104 104),(R u52 (R u36 Z2663 36) 52),(R u52 (R u36 Z2663 36) 52)⟩,Z3692⟩,⟨⟨(R u88 Z1032 88),Z5261,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1939 101),(R (R Z6912 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2930 121),Z4062⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4486,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1355,(R Z5869 u56 56),Z1355,Z1355⟩,⟨(R u101 Z2311 101),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3201⟩,⟨⟨(R Z642 u5 5),(R (R Z4764 u8 8) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1517,Z6382,Z1517,Z1517⟩,⟨(R u108 Z2473 108),Z7522,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3388⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5090,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1737 u38 38),Z6773,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2758,Z3749⟩,⟨⟨(R u21 Z1105 21),Z5409,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1998 101),Z6986,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2949 57),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4238 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1180 88),Z5493,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2154 108),Z7026,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4614,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1394,(R (R Z6036 u10 10) u74 74),Z1394,Z1394⟩,⟨Z2367,(R (R Z7252 u10 10) u74 74),Z2367,Z2367⟩,Z3258⟩,⟨⟨(R u16 Z686 16),(R Z4796 u8 8),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1546,(R Z6608 u104 104),Z1546,Z1546⟩,⟨Z2584,(R Z7733 u104 104),Z2584,Z2584⟩,Z3519⟩,⟨⟨Z931,Z5141,Z931,Z931⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z6848 u104 104),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2802,Z3841⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4302,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1237 88),Z5661,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2211,Z7089,Z2211,Z2211⟩,(R u121 Z3138 121)⟩,⟨⟨(R u88 Z391 88),Z4671,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u91 Z1430 91),(R (R Z6170 u10 10) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,(R (R Z7280 u10 10) u74 74),Z2404,Z2404⟩,Z3291⟩,⟨⟨(R u16 Z729 16),(R Z4887 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1591 91),Z6728,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2641 u116 116),(R Z7775 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3613⟩,⟨⟨(R u91 Z982 91),Z5184,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),(R Z6893 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2853,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4406 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5840,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7146 u104 104),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3183⟩,⟨⟨(R u91 Z557 91),(R Z4733 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1503,Z6238,Z1503,Z1503⟩,⟨Z2437,(R Z7362 u104 104),Z2437,Z2437⟩,Z3337⟩,⟨⟨(R u16 Z780 16),Z5066,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u88 Z1650 88),(R (R Z6753 u10 10) u74 74),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u37 Z2708 37),Z7846,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3708⟩,⟨⟨(R u21 Z1051 21),(R Z5309 u56 56),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1960 37),(R Z6924 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2934 121),Z4090⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4510,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u27 Z1377 27),Z5956,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),(R (R Z7205 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3205⟩,⟨⟨Z647,(R Z4768 u8 8),Z647,Z647⟩,⟨Z1527,Z6516,Z1527,Z1527⟩,⟨(R u121 Z2516 121),Z7529,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩,⟨⟨Z883,(R Z5098 u56 56),Z883,Z883⟩,⟨(R Z1761 u100 100),Z6778,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2776 u38 38) u56 56),Z3755⟩,⟨⟨Z1115,Z5431,Z1115,Z1115⟩,⟨(R u57 Z2067 57),Z6995,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2953 57),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4186,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1136 88),(R Z5450 u56 56),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u121 Z2106 121),Z7003,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4534,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z5986,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,(R (R Z7238 u10 10) u74 74),Z2342,Z2342⟩,Z3210⟩,⟨⟨Z668,(R Z4776 u8 8),Z668,Z668⟩,⟨Z1534,(R Z6540 u104 104),Z1534,Z1534⟩,⟨Z2537,(R Z7540 u104 104),Z2537,Z2537⟩,Z3469⟩,⟨⟨Z906,Z5113,Z906,Z906⟩,⟨(R Z1812 u100 100),Z6803,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2784,Z3811⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4254,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,(R Z5568 u56 56),Z1193,Z1193⟩,⟨Z2170,(R (R Z7042 u10 10) u74 74),Z2170,Z2170⟩,Z3052⟩,⟨⟨Z334,(R Z4634 u56 56),Z334,Z334⟩,⟨(R u27 Z1403 27),Z6064,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,(R (R Z7259 u10 10) u74 74),Z2377,Z2377⟩,Z3264⟩,⟨⟨Z707,(R Z4823 u8 8),Z707,Z707⟩,⟨Z1552,Z6678,Z1552,Z1552⟩,⟨(R Z2589 u116 116),(R Z7742 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3564⟩,⟨⟨Z936,Z5165,Z936,Z936⟩,⟨(R u37 Z1880 37),(R Z6860 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2821,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1243 88),Z5735,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u108 Z2253 108),Z7122,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z455 u74 74),Z4690,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1476,(R (R Z6198 u10 10) u74 74),Z1476,Z1476⟩,⟨Z2418,Z7309,Z2418,Z2418⟩,Z3308⟩,⟨⟨Z764,(R (R Z4894 u8 8) u56 56),Z764,Z764⟩,⟨Z1603,Z6734,Z1603,Z1603⟩,⟨(R u52 (R u36 Z2650 36) 52),(R Z7805 u104 104),(R u52 (R u36 Z2650 36) 52),(R u52 (R u36 Z2650 36) 52)⟩,Z3661⟩,⟨⟨(R Z1010 u24 24),Z5193,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1901 101),(R (R Z6901 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2887,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4446,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1307,Z5850,Z1307,Z1307⟩,⟨(R u37 Z2285 37),Z7162,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3194⟩,⟨⟨(R u108 Z611 108),(R Z4755 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1508,(R Z6264 u104 104),Z1508,Z1508⟩,⟨(R u16 Z2445 16),(R Z7376 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3375⟩,⟨⟨(R u16 Z789 16),Z5076,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6759 u10 10) u74 74),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u101 Z2729 101),Z3718⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5386 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1971 37),Z6950,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2940 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4198,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1140,Z5462,Z1140,Z1140⟩,⟨(R Z2138 u44 44),(R Z7011 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z287,Z4550,Z287,Z287⟩,⟨(R u91 Z1387 91),(R Z6000 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),(R (R Z7243 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3234⟩,⟨⟨(R u16 Z673 16),(R Z4781 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1538,Z6580,Z1538,Z1538⟩,⟨(R u52 Z2553 52),Z7552,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3488⟩,⟨⟨Z918,(R Z5123 u56 56),Z918,Z918⟩,⟨Z1817,Z6833,Z1817,Z1817⟩,Z2793,Z3822⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4270,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1229 88),Z5596,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2197 108),(R (R Z7047 u10 10) u74 74),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z348,Z4650,Z348,Z348⟩,⟨(R u91 Z1423 91),(R Z6070 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2381,(R (R Z7264 u10 10) u74 74),Z2381,Z2381⟩,Z3270⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z4855 u8 8) u56 56),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u27 Z1565 27),Z6715,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2593 u116 116),Z7757,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3572⟩,⟨⟨(R u91 Z967 91),(R Z5174 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6881,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2831 u56 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4350,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1247 88),(R Z5748 u56 56),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u108 Z2261 108),Z7132,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3166⟩,⟨⟨(R u27 Z531 27),Z4706,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1494 u85 85),(R (R (R Z6203 u10 10) u74 74) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,Z7315,Z2429,Z2429⟩,Z3313⟩,⟨⟨(R Z771 u80 80),(R Z4917 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u16 Z1622 16),(R Z6740 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 (R u36 Z2657 36) 52),(R Z7810 u104 104),(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,Z3670⟩,⟨⟨(R u88 Z1026 88),(R Z5218 u56 56),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1936 101),(R (R Z6908 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R (R Z2906 u104 104) u116 116),(R Z4038 u8 8)⟩⟩,⟨⟨⟨Z179,Z4466,Z179,Z179⟩,⟨Z1344,Z5854,Z1344,Z1344⟩,⟨(R u101 Z2304 101),(R (R Z7174 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3198⟩,⟨⟨Z628,(R Z4761 u8 8),Z628,Z628⟩,⟨Z1513,Z6364,Z1513,Z1513⟩,⟨(R u108 Z2462 108),Z7516,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3382⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z5084 u56 56),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6769,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2740 101),Z3743⟩,⟨⟨(R u21 Z1102 21),(R Z5404 u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1995 101),Z6957,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2945 121),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4210,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1162 21),(R Z5490 u56 56),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2144 108),Z7022,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z297,Z4602,Z297,Z297⟩,⟨(R u91 Z1391 91),Z6026,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),(R (R Z7248 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3251⟩,⟨⟨Z680,(R Z4785 u8 8),Z680,Z680⟩,⟨Z1542,Z6596,Z1542,Z1542⟩,⟨Z2573,Z7691,Z2573,Z2573⟩,Z3508⟩,⟨⟨Z927,(R Z5134 u56 56),Z927,Z927⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6843,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2798,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4290,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1234 88),(R Z5634 u56 56),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u108 Z2203 108),(R Z7060 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z380,Z4662,Z380,Z380⟩,⟨(R u91 Z1427 91),Z6098,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2392,Z2392⟩,Z3277⟩,⟨⟨Z724,(R Z4882 u8 8),Z724,Z724⟩,⟨(R u91 Z1585 91),(R Z6723 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,(R Z7771 u104 104),Z2632,Z2632⟩,Z3593⟩,⟨⟨(R u91 Z977 91),(R Z5179 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),Z6887,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2839,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4378,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1252 88),(R Z5819 u56 56),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z7139,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3175⟩,⟨⟨(R u91 Z550 91),Z4722,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1500,(R (R Z6222 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2433,(R Z7354 u104 104),Z2433,Z2433⟩,Z3326⟩,⟨⟨(R Z775 u80 80),Z5058,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u88 Z1641 88),Z6747,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z7834,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,Z3694⟩,⟨⟨(R Z1039 u116 116),(R Z5264 u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1940 101),(R (R Z6915 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2931 121),Z4070⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4498 u56 56),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1356 u74 74),(R Z5870 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2313 101),(R (R Z7182 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3202⟩,⟨⟨(R Z643 u5 5),(R Z4765 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1518,Z6390,Z1518,Z1518⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7523 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3390⟩,⟨⟨(R u65 Z859 65),Z5091,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1755,Z6774,Z1755,Z1755⟩,Z2762,Z3750⟩,⟨⟨Z1112,(R Z5412 u56 56),Z1112,Z1112⟩,⟨(R u101 Z1999 101),Z6990,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2950 57),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4240 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1181 88),Z5496,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2155 108),Z7028,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4618,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),Z6045,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,(R (R Z7254 u10 10) u74 74),Z2368,Z2368⟩,Z3259⟩,⟨⟨(R u16 Z687 16),(R Z4806 u8 8),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1547,(R Z6620 u104 104),Z1547,Z1547⟩,⟨Z2585,Z7735,Z2585,Z2585⟩,Z3521⟩,⟨⟨Z932,Z5146,Z932,Z932⟩,⟨(R u36 Z1831 36),Z6850,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2803,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4306,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1239 88),(R Z5689 u56 56),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2214,Z7090,Z2214,Z2214⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4674,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1446,(R (R Z6172 u10 10) u74 74),Z1446,Z1446⟩,⟨Z2405,(R (R Z7281 u10 10) u74 74),Z2405,Z2405⟩,Z3294⟩,⟨⟨(R u16 Z732 16),(R Z4888 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1592 91),Z6729,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2642 u116 116),Z7782,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3620⟩,⟨⟨Z985,(R Z5187 u56 56),Z985,Z985⟩,⟨(R u101 Z1896 101),Z6895,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2854,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4410,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5842,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R Z7147 u104 104),Z2276,Z2276⟩,Z3187⟩,⟨⟨Z560,(R Z4751 u8 8),Z560,Z560⟩,⟨Z1504,Z6250,Z1504,Z1504⟩,⟨Z2438,Z7364,Z2438,Z2438⟩,Z3339⟩,⟨⟨(R u16 Z781 16),(R Z5069 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1655 u80 80),(R (R Z6754 u10 10) u74 74),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u37 (R u21 Z2710 21) 37),Z3710⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5312,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1961 37),Z6926,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2935 121),Z4094⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4518,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1378 91),Z5960,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),(R (R Z7206 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3206⟩,⟨⟨Z648,(R Z4769 u8 8),Z648,Z648⟩,⟨Z1529,Z6533,Z1529,Z1529⟩,⟨(R u121 Z2519 121),Z7530,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3443⟩,⟨⟨Z894,Z5099,Z894,Z894⟩,⟨(R Z1762 u100 100),Z6795,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2777 u38 38) u56 56),Z3756⟩,⟨⟨(R u88 Z1132 88),Z5432,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u121 Z2093 121),Z6996,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2955 57),Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4190,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1137 88),Z5452,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u121 Z2109 121),Z7006,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4538 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z5990,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,(R (R Z7239 u10 10) u74 74),Z2345,Z2345⟩,Z3211⟩,⟨⟨Z669,(R Z4777 u8 8),Z669,Z669⟩,⟨Z1535,Z6562,Z1535,Z1535⟩,⟨Z2541,(R Z7541 u104 104),Z2541,Z2541⟩,Z3470⟩,⟨⟨Z908,Z5115,Z908,Z908⟩,⟨(R Z1813 u100 100),Z6804,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2790,Z3816⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4258,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,(R Z5583 u56 56),Z1194,Z1194⟩,⟨(R Z2193 u44 44),(R (R Z7043 u10 10) u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u52 Z3070 52)⟩,⟨⟨Z336,Z4638,Z336,Z336⟩,⟨(R u27 Z1404 27),Z6065,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,(R (R Z7260 u10 10) u74 74),Z2378,Z2378⟩,Z3265⟩,⟨⟨Z717,(R Z4842 u8 8),Z717,Z717⟩,⟨(R u27 Z1554 27),Z6688,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u116 116),(R Z7743 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3566⟩,⟨⟨(R u27 Z941 27),(R Z5168 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1882 37),(R Z6862 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2827 u56 56),Z3874⟩⟩,⟨⟨⟨Z88,Z4334,Z88,Z88⟩,⟨(R u88 Z1244 88),Z5736,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u108 Z2255 108),Z7128,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3155⟩,⟨⟨Z512,(R Z4694 u56 56),Z512,Z512⟩,⟨Z1477,(R (R Z6200 u10 10) u74 74),Z1477,Z1477⟩,⟨Z2420,Z7310,Z2420,Z2420⟩,Z3310⟩,⟨⟨Z765,(R (R Z4898 u8 8) u56 56),Z765,Z765⟩,⟨Z1606,Z6737,Z1606,Z1606⟩,⟨(R u52 Z2651 52),(R Z7806 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3663⟩,⟨⟨(R u88 Z1016 88),Z5209,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1902 101),(R (R Z6903 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u88 Z2889 88),(R Z4022 u8 8)⟩⟩,⟨⟨⟨Z172,Z4450,Z172,Z172⟩,⟨Z1329,Z5851,Z1329,Z1329⟩,⟨(R u37 Z2287 37),Z7164,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3195⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4756 u8 8),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1509,Z6274,Z1509,Z1509⟩,⟨(R u16 Z2450 16),Z7512,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3376⟩,⟨⟨(R u16 Z790 16),Z5081,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6761 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u101 Z2732 101),Z3719⟩,⟨⟨Z1095,(R Z5399 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1972 37),(R Z6951 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2941 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4202,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1141,Z5463,Z1141,Z1141⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z7013 u104 104),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z294,Z4590,Z294,Z294⟩,⟨(R u91 Z1388 91),Z6006,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2352,(R (R Z7245 u10 10) u74 74),Z2352,Z2352⟩,Z3239⟩,⟨⟨(R u16 Z674 16),(R Z4782 u8 8),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1539,Z6582,Z1539,Z1539⟩,⟨(R u52 Z2554 52),Z7555,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3491⟩,⟨⟨Z922,Z5125,Z922,Z922⟩,⟨(R u36 Z1819 36),Z6837,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2794,Z3823⟩⟩,⟨⟨⟨Z35,Z4278,Z35,Z35⟩,⟨(R u88 Z1230 88),(R Z5604 u56 56),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u108 Z2198 108),(R (R Z7050 u10 10) u74 74),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z349,Z4654,Z349,Z349⟩,⟨(R u91 Z1424 91),Z6078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2382,Z2382⟩,Z3271⟩,⟨⟨(R Z721 u80 80),(R Z4869 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1571 27),Z6717,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z7761,Z2594,Z2594⟩,Z3574⟩,⟨⟨(R u91 Z970 91),Z5175,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1889 101),Z6882,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2833,Z3882⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4354 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1249 88),(R Z5749 u56 56),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 Z2262 108),Z7134,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3172⟩,⟨⟨(R u91 Z541 91),(R Z4710 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1495 u85 85),(R (R (R Z6204 u10 10) u74 74) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,Z7343,Z2430,Z2430⟩,Z3314⟩,⟨⟨(R Z772 u80 80),(R Z4933 u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1625 16),Z6743,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 (R u36 Z2661 36) 52),(R Z7815 u104 104),(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,Z3689⟩,⟨⟨(R u88 Z1027 88),Z5221,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1937 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2917 57),(R Z4042 u8 8)⟩⟩,⟨⟨⟨Z184,Z4470,Z184,Z184⟩,⟨Z1351,(R Z5857 u56 56),Z1351,Z1351⟩,⟨(R u101 Z2307 101),(R (R Z7177 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3199⟩,⟨⟨(R Z639 u5 5),(R Z4762 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1514,Z6366,Z1514,Z1514⟩,⟨Z2464,Z7519,Z2464,Z2464⟩,Z3384⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5085,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1712,Z6770,Z1712,Z1712⟩,(R Z2748 u85 85),Z3746⟩,⟨⟨(R u21 Z1103 21),Z5405,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1996 101),Z6982,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2946,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4226,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1164 21),Z5491,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2145 108),Z7024,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z298,(R Z4606 u56 56),Z298,Z298⟩,⟨(R u91 Z1392 91),Z6030,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2358,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2358,Z2358⟩,Z3252⟩,⟨⟨Z681,(R Z4787 u8 8),Z681,Z681⟩,⟨Z1544,(R Z6605 u104 104),Z1544,Z1544⟩,⟨Z2574,Z7699,Z2574,Z2574⟩,Z3512⟩,⟨⟨Z929,Z5135,Z929,Z929⟩,⟨(R u36 Z1825 36),Z6846,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2800,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4294,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1235 88),(R Z5649 u56 56),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 Z2205 108),Z7085,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u88 Z382 88),Z4666,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u91 Z1428 91),(R (R Z6102 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2401,Z2401⟩,Z3280⟩,⟨⟨(R u16 Z726 16),(R Z4883 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1586 91),Z6725,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2636,(R Z7773 u104 104),Z2636,Z2636⟩,Z3596⟩,⟨⟨(R u91 Z979 91),Z5180,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1893 101),Z6891,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2841,(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4390,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1253 88),(R Z5834 u56 56),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7140,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3178⟩,⟨⟨(R u91 Z554 91),Z4726,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1501,(R (R Z6224 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2434,Z7357,Z2434,Z2434⟩,Z3331⟩,⟨⟨Z776,Z5061,Z776,Z776⟩,⟨(R u88 Z1643 88),(R (R Z6748 u10 10) u74 74),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2700,Z7835,Z2700,Z2700⟩,Z3696⟩,⟨⟨(R u21 Z1044 21),(R Z5294 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1941 101),(R (R Z6916 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2932 121),Z4078⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4502,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1357 u74 74),(R Z5871 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2316 101),(R (R Z7183 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3203⟩,⟨⟨(R Z644 u5 5),(R Z4766 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1520,Z6498,Z1520,Z1520⟩,⟨(R u57 Z2490 57),Z7525,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3432⟩,⟨⟨(R u65 Z866 65),Z5093,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1759 u100 100),Z6776,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2771,Z3752⟩,⟨⟨Z1113,(R Z5413 u56 56),Z1113,Z1113⟩,⟨(R u101 Z2000 101),Z6992,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2951 57),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4242,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1182 88),(R Z5503 u56 56),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z2157 108),Z7029,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4622,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),Z6046,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,(R (R Z7255 u10 10) u74 74),Z2371,Z2371⟩,Z3260⟩,⟨⟨Z691,(R Z4807 u8 8),Z691,Z691⟩,⟨Z1548,(R Z6624 u104 104),Z1548,Z1548⟩,⟨Z2586,Z7736,Z2586,Z2586⟩,Z3524⟩,⟨⟨Z933,Z5147,Z933,Z933⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6851,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,Z2804,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4310,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1240 88),(R Z5704 u56 56),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2222,Z7092,Z2222,Z2222⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z443 65),(R Z4678 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,(R (R Z6178 u10 10) u74 74),Z1447,Z1447⟩,⟨Z2406,(R (R Z7282 u10 10) u74 74),Z2406,Z2406⟩,Z3297⟩,⟨⟨(R u16 Z733 16),(R Z4889 u8 8),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1596 91),Z6730,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2644 u116 116),Z7784,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3633⟩,⟨⟨Z989,(R Z5188 u56 56),Z989,Z989⟩,⟨(R u101 Z1897 101),Z6896,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2855,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4426,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5847 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),Z7158,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3188⟩,⟨⟨Z565,(R Z4752 u8 8),Z565,Z565⟩,⟨Z1505,Z6254,Z1505,Z1505⟩,⟨(R u16 Z2439 16),(R Z7371 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3341⟩,⟨⟨(R u16 Z783 16),Z5072,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6755 u10 10) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 (R u21 Z2716 21) 37),Z3713⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5320,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1962 37),Z6927,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2936 121),Z4098⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4522,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1379 91),(R (R Z5962 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,(R (R (R Z7207 u10 10) u74 74) u104 104),Z2325,Z2325⟩,Z3207⟩,⟨⟨Z657,(R Z4770 u8 8),Z657,Z657⟩,⟨Z1530,Z6534,Z1530,Z1530⟩,⟨(R u121 Z2525 121),(R Z7531 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3446⟩,⟨⟨Z896,Z5100,Z896,Z896⟩,⟨Z1763,Z6796,Z1763,Z1763⟩,(R Z2778 u38 38),Z3757⟩,⟨⟨(R u88 Z1133 88),(R Z5439 u56 56),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u121 Z2096 121),Z6999,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2956 57),(R Z4174 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24004 ok24004)
