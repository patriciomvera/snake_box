import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 11879702695) (lf 9150341751067296202780) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879364) (lf 8781343810401557757964) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852564565) (lf 1071977664975962172) (lf 7852564565) (lf 7852564565))) (node (node (lf 97316511015053) (lf 139651063988248) (lf 97316511015053) (lf 97316511015053)) (node (lf 516147) (lf 9372062987713613070400) (lf 516147) (lf 516147)) (node (lf 12839492374438441861148) (lf 9530032142) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653533)) (node (node (lf 33537319477261) (lf 1008913530995081268) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564735) (lf 135799216144398) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1153006175592693786) (lf 6913040483) (lf 6913040483)) (lf 9482770504547611443392)) (node (node (lf 10625756967207516209176) (lf 1135032463510175844) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 56629748359175) (lf 135801497845808) (lf 56629748359175) (lf 56629748359175)) (node (lf 139104127590573) (lf 140749300564016) (lf 139104127590573) (lf 139104127590573)) (lf 3277117))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 26941189365801) (lf 9371846796239801221150) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641470535) (lf 120955675049996) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 122052099571782) (lf 974951) (lf 974951))) (node (node (lf 14295474323) (lf 1144021518205829148) (lf 14295474323) (lf 14295474323)) (node (lf 1368215) (lf 1135039062526099552) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 8191237152325639897102) (lf 1826911) (lf 1826911)) (lf 141304358985951)) (node (node (lf 1302559) (lf 1135014320964337722) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 10737836064) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260036) (lf 129753110380576) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260685)) (node (node (lf 1368227) (lf 900805697045331996) (lf 1368227) (lf 1368227)) (node (lf 876635) (lf 107764152582212) (lf 876635) (lf 876635)) (node (lf 140203907735787) (lf 655430) (lf 140203907735787) (lf 140203907735787)) (lf 3211591))) (node (node (node (lf 13422952582) (lf 107213659177000) (lf 13422952582) (lf 13422952582)) (node (lf 106114751783057) (lf 1117024660258488360) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950537) (lf 76971183226892) (lf 16711950537) (lf 16711950537)) (node (lf 8389615723) (lf 1071977664975962192) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429708439) (lf 900827139132686376) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 9396215820) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 7231844337501482516506) (lf 140202699579551) (lf 140202699579551)) (lf 70927023611969)) (node (node (lf 88521357615247) (lf 1035937878545055816) (lf 88521357615247) (lf 88521357615247)) (node (lf 96718788228421268019740704) (lf 1153009474127421472) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6912811049) (lf 882793493264105504) (lf 6912811049) (lf 6912811049)) (lf 3277083)) (node (node (lf 3825606697) (lf 864790094165835828) (lf 3825606697) (lf 3825606697)) (node (lf 15906611405) (lf 122052099489843) (lf 15906611405) (lf 15906611405)) (node (lf 140753663541484) (lf 130856782774366) (lf 140753663541484) (lf 140753663541484)) (lf 3490133))) (node (node (node (lf 112161729937549) (lf 138551552508028) (lf 112161729937549) (lf 112161729937549)) (node (lf 434227) (lf 9371846805035894243374) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 7231817309306648477710) (lf 14832853147) (lf 14832853147)) (lf 70926889607261)) (node (node (lf 102814874558611) (lf 1035935128222482476) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723570860077) (lf 999876089398845452) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313249) (lf 792718202181648410) (lf 70925010313249) (lf 70925010313249)) (lf 141304358904033)) (node (node (lf 8191210140627843104910) (lf 1026938375871692886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 581699) (lf 14764703795) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 1153009474127659040) (lf 16846282987) (lf 16846282987)) (lf 3326257)) (node (node (lf 59927477723149) (lf 139654084034686) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972559) (lf 140746078945331) (lf 14966972559) (lf 14966972559)) (node (lf 2056439) (lf 1071953475720052784) (lf 2056439) (lf 2056439)) (lf 3375457)))) (node (node (node (node (lf 548871) (lf 3473779) (lf 548871) (lf 548871)) (node (lf 97318524477583) (lf 9371846795140289593372) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916741) (lf 7231844329804901122060) (lf 14295916741) (lf 14295916741)) (node (lf 16712114405) (lf 1062957271447289924) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805715085) (lf 878300893853155356) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123072213014) (lf 1080987069293789256) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 129751902421006) (lf 139103322218709) (lf 139103322218709)) (lf 1153060609606975708)) (node (node (lf 10478164998020239958042) (lf 1116999922052169780) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523358271) (lf 12013748250) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 1071941381092147226) (lf 15504007331) (lf 15504007331)) (lf 3227907)) (node (node (lf 106113677910161) (lf 1117019164512288870) (lf 106113677910161) (lf 106113677910161)) (node (lf 98531217821732469624815622) (lf 1153018270220443696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855504637150434525356) (lf 14764703804) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 11215908654132681343016) (lf 1144046257351671838) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038163) (lf 140746884644876) (lf 14967038163) (lf 14967038163)) (node (lf 2023655) (lf 999920069864292422) (lf 2023655) (lf 2023655))) (node (node (lf 116560313417874) (lf 900827138461597726) (lf 116560313417874) (lf 116560313417874)) (node (lf 1515577) (lf 1117024664419237990) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 990869989521670158) (lf 69825364451415) (lf 69825364451415)) (lf 140203773386943)) (node (node (lf 52229017165847) (lf 963877535526600768) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325151) (lf 1112485875721568288) (lf 17114325151) (lf 17114325151)) (node (lf 7449927751) (lf 792721500045443104) (lf 7449927751) (lf 7449927751)) (lf 3211535)) (node (node (lf 6912548903) (lf 1134992877669023772) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 107760126132292) (lf 1794253) (lf 1794253)) (node (lf 140203907735727) (lf 15972810822) (lf 140203907735727) (lf 140203907735727)) (lf 3162443))) (node (node (node (lf 106507) (lf 107214867136570) (lf 106507) (lf 106507)) (node (lf 132503030833321) (lf 1080969475228434476) (lf 132503030833321) (lf 132503030833321)) (node (lf 136353804878024) (lf 1071933684510670860) (lf 136353804878024) (lf 136353804878024)) (node (lf 8255266875) (lf 1153043558988234832) (lf 8255266875) (lf 8255266875))) (node (node (lf 1261038684137005078) (lf 1026927928699289640) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16711622825) (lf 135799081762828) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161129118) (lf 8707583863400931000346) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926620958785)) (node (node (lf 122606352326807) (lf 1144024264971190283) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744801) (lf 1466428) (lf 141300197744801) (lf 141300197744801)) (node (lf 8120770601) (lf 8781532972581023940640) (lf 8120770601) (lf 8120770601)) (lf 3440927)) (node (node (lf 12550791341) (lf 1135012668878323776) (lf 12550791341) (lf 12550791341)) (node (lf 1695823) (lf 120952453726259) (lf 1695823) (lf 1695823)) (node (lf 140753663525040) (lf 882802289357127728) (lf 140753663525040) (lf 140753663525040)) (lf 3490135))) (node (node (node (lf 9961593105863866925062) (lf 107213658325016) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1482931) (lf 9372062977818008420398) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 87970459942926) (lf 14698569883) (lf 14698569883)) (lf 70926889361469)) (node (node (lf 837756402579759250) (lf 900827139535339566) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311925) (lf 1153019920293822476) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450596896) (lf 990876586591354906) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304224751841)) (node (node (lf 18144022470681) (lf 1135024766928781398) (lf 18144022470681) (lf 18144022470681)) (node (lf 1613893) (lf 15839158380) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 9445723845626832846880) (lf 1941613) (lf 1941613)) (lf 3522869)) (node (node (lf 15906250925) (lf 1135012667535654936) (lf 15906250925) (lf 15906250925)) (node (lf 1513262256791076936) (lf 639588116927201292) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056371) (lf 8781650074967428808752) (lf 2056371) (lf 2056371)) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 1080989265364287516) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443482325) (lf 8191075021639542636556) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 999906875724660804) (lf 16980549845) (lf 16980549845))) (node (node (lf 792721505079378060) (lf 954870333855924252) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1515671) (lf 9371981927318366765128) (lf 1515671) (lf 1515671)) (node (lf 121510330736797) (lf 792711604440793102) (lf 121510330736797) (lf 121510330736797)) (lf 2089087)) (node (node (lf 10537361549) (lf 900827140340645946) (lf 10537361549) (lf 10537361549)) (node (lf 4228243487) (lf 98416626024474) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 8781650062872800903194) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 123705863938193) (lf 138554572824700) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899528773) (lf 12013060156) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 17180917820) (lf 1957999) (lf 1957999)) (lf 3547567))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 1369129474381414440) (lf 9298023796645367906344) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150857) (lf 882782497342455820) (lf 14430150857) (lf 14430150857)) (node (lf 8658034745) (lf 1062971565098647622) (lf 8658034745) (lf 8658034745))) (node (node (lf 1237015) (lf 1026927928028200990) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 135804450734131) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664121374) (lf 1152999578522927118) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881518900173848766)) (node (node (lf 17044242358287) (lf 131954483134528) (lf 17044242358287) (lf 17044242358287)) (node (lf 70922862567473) (lf 87965628260384) (lf 70922862567473) (lf 70922862567473)) (node (lf 135255434215590) (lf 8707655924293503942688) (lf 135255434215590) (lf 135255434215590)) (lf 3326223)) (node (node (lf 11342766215) (lf 1026907586123563038) (lf 11342766215) (lf 11342766215)) (node (lf 1925327) (lf 1112511166905303108) (lf 1925327) (lf 1925327)) (node (lf 8855513644349823500462) (lf 15838576720) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342667))) (node (node (node (lf 1206980094170578948) (lf 117660831580246) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 106114751733905) (lf 8412724198492798189612) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376104027) (lf 1062926485121794060) (lf 6376104027) (lf 6376104027)) (node (lf 16980598971) (lf 8781650099156684619868) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 76973800472588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051153) (lf 107762474844186) (lf 53332690051153) (lf 53332690051153)) (lf 14167680481138641207360)) (node (node (lf 87421577519247) (lf 1008922877850550356) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197630113) (lf 16577495108) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 999887084515278880) (lf 7449976939) (lf 7449976939)) (lf 3277089)) (node (node (lf 128654538801314) (lf 131956428898400) (lf 128654538801314) (lf 128654538801314)) (node (lf 5436465167) (lf 122052099571763) (lf 5436465167) (lf 5436465167)) (node (lf 1007699) (lf 96762392526896) (lf 1007699) (lf 1007699)) (lf 3277149))) (node (node (node (lf 96217938927759) (lf 116561319460888) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 9371846814931498893376) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 720654010402734094) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658419772)) (node (node (lf 981886983952621714) (lf 1035935128356700206) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570810909) (lf 16577052686) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821471) (lf 8117450182627737239578) (lf 17248821471) (lf 17248821471)) (lf 141303956250849)) (node (node (lf 53330676293663) (lf 131956428505099) (lf 53330676293663) (lf 53330676293663)) (node (lf 11953940559313576148996) (lf 16577839214) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441399517228) (lf 11811651632) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3506487)) (node (node (lf 1433647) (lf 131956428505112) (lf 1433647) (lf 1433647)) (node (lf 184724396580936) (lf 8781289767206029213708) (lf 184724396580936) (lf 184724396580936)) (node (lf 2007157) (lf 1071964470836232252) (lf 2007157) (lf 2007157)) (lf 3195245)))) (node (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 16040452239) (lf 1135039057962696732) (lf 16040452239) (lf 16040452239)) (node (lf 2007253) (lf 9395732492) (lf 2007253) (lf 2007253)) (node (lf 16443416757) (lf 8191345268403510935620) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237139) (lf 1035935127148740636) (lf 1237139) (lf 1237139)) (node (lf 1466519) (lf 1080987070233313366) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344028) (lf 78070023684110) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 115457138711704186634747998)) (node (node (lf 14832378013) (lf 1026927929907249210) (lf 14832378013) (lf 14832378013)) (node (lf 12953575599) (lf 990890334647713818) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260036) (lf 10737991712) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424519)) (node (node (lf 1008894837821505680) (lf 1144052856904466556) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 647235) (lf 135804450734140) (lf 647235) (lf 647235)) (node (lf 13503584176538450182222) (lf 122058944790596) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3260741))) (node (node (node (lf 13490069639) (lf 3309953) (lf 13490069639) (lf 13490069639)) (node (lf 132503030849709) (lf 8486511172588747358248) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868617) (lf 882782497476739084) (lf 16711868617) (lf 16711868617)) (node (lf 17249018041) (lf 1153051255569743942) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838659591) (lf 1144021518340046878) (lf 5838659591) (lf 5838659591)) (node (lf 3825541145) (lf 806232303625043980) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862863) (lf 1071934784022380558) (lf 140202833862863) (lf 140202833862863)) (lf 70927023841377)) (node (node (lf 86441664369572614550798358) (lf 954873085252239432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96716463925156082222497824) (lf 990879885126164512) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6913040457) (lf 990879885126238240) (lf 6913040457) (lf 6913040457)) (lf 3490073)) (node (node (lf 15503581351) (lf 864785696119324716) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398220994) (lf 12013142086) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 141303419363565) (lf 129757136912476) (lf 141303419363565) (lf 141303419363565)) (lf 3260753))) (node (node (node (lf 95118293082253) (lf 16107307019) (lf 95118293082253) (lf 95118293082253)) (node (lf 8855301943827497320592) (lf 9298276000423524368428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087579) (lf 8781641047976964751372) (lf 6376087579) (lf 6376087579)) (lf 16846119099)) (node (node (lf 85232590957989897477251082) (lf 878307491996762156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738222026781) (lf 76973800554508) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 122056126218266) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002305)) (node (node (lf 122608365592719) (lf 1117009268907638868) (lf 122608365592719) (lf 122608365592719)) (node (lf 1153027620231053472) (lf 655411) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040960235) (lf 990879885126402080) (lf 16040960235) (lf 16040960235)) (lf 3440943)) (node (node (lf 1417261) (lf 131956831551590) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 129750358917200) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 1071953475719970864) (lf 2056437) (lf 2056437)) (lf 3211615))) (node (node (node (lf 927837191354318991) (lf 126456924258328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134152768102578) (lf 1117024661869101120) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725987057693) (lf 8781370833098833657870) (lf 68725987057693) (lf 68725987057693)) (lf 141304224768221)) (node (node (lf 51129505521691) (lf 1144021519413788718) (lf 51129505521691) (lf 51129505521691)) (node (lf 95509714830349899919687708) (lf 98415820718094) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15101304993) (lf 990876586591436826) (lf 15101304993) (lf 15101304993)) (lf 9482770506747171700960)) (node (node (lf 53330676293657) (lf 1144037463741677664) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026932878649893058) (lf 98418102419504) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104396091621) (lf 120958090969136) (lf 139104396091621) (lf 139104396091621)) (lf 3440955)) (node (node (lf 61026184060943) (lf 1080950782456741916) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 693631313126834188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 129749620408380) (lf 8121131061) (lf 8121131061)) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 12819243183) (lf 8264916049926136627228) (lf 12819243183) (lf 12819243183)) (node (lf 1531287651155091538) (lf 87970325725196) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7852564533) (lf 107757508804676) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715087) (lf 878288799225069596) (lf 10805715087) (lf 10805715087)) (node (lf 417831) (lf 9371900862525073948744) (lf 417831) (lf 417831)) (node (lf 12839492372788973043740) (lf 9530114062) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527069)) (node (node (lf 51129505521677) (lf 1026927929504596020) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592315) (lf 990869989521514510) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 990876586591518746) (lf 7181475939) (lf 7181475939)) (lf 9482761497348356702400)) (node (node (lf 88521357631633) (lf 1144039662764933220) (lf 88521357631633) (lf 88521357631633)) (node (lf 98531217821735768226848834) (lf 990888681219186736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127393965) (lf 13153894460) (lf 139104127393965) (lf 139104127393965)) (lf 3309885))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 1080987066475216926) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 122055186694156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974935) (lf 129749620490310) (lf 974935) (lf 974935))) (node (node (lf 14295670941) (lf 878294296917508126) (lf 14295670941) (lf 14295670941)) (node (lf 2023591) (lf 1144046261780856928) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 8707745986390446866446) (lf 69825498701911) (lf 69825498701911)) (lf 141304358887647)) (node (node (lf 18144022454287) (lf 1144021520219095098) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325179) (lf 12013797408) (lf 17114325179) (lf 17114325179)) (node (lf 134156258156740) (lf 130852622024736) (lf 134156258156740) (lf 134156258156740)) (lf 3293453)) (node (node (lf 1859747) (lf 1008892088102420508) (lf 1859747) (lf 1859747)) (node (lf 12175328519692063621130) (lf 135802839941188) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735783) (lf 14764703814) (lf 140203907735783) (lf 140203907735783)) (lf 3227975))) (node (node (node (lf 109962438246534) (lf 107213927612460) (lf 109962438246534) (lf 109962438246534)) (node (lf 132504104607919) (lf 9298275998224501112872) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867253227720) (lf 990868890010042380) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389615675) (lf 1153042459476590672) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 954870334661230632) (lf 14429642887) (lf 14429642887)) (node (lf 16711622837) (lf 16577036300) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 720660607472500762) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590881)) (node (node (lf 105014166282395) (lf 131954818703432) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228420168508112928) (lf 11811577904) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8121000009) (lf 8117450185926272122912) (lf 8121000009) (lf 8121000009)) (lf 3326235)) (node (node (lf 11879653543) (lf 864793392700719162) (lf 11879653543) (lf 11879653543)) (node (lf 14832738445) (lf 130849266253875) (lf 14832738445) (lf 14832738445)) (node (lf 132507124990128) (lf 130857722298476) (lf 132507124990128) (lf 132507124990128)) (lf 3539285))) (node (node (node (lf 112161730035853) (lf 139651064135806) (lf 112161730035853) (lf 112161730035853)) (node (lf 483379) (lf 1080987067548958766) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 693632412638461966) (lf 14967070931) (lf 14967070931)) (lf 70926889558109)) (node (node (lf 120409073885339) (lf 131954482970668) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570860061) (lf 999897532962947084) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010214945) (lf 8707655920994969059354) (lf 70925010214945) (lf 70925010214945)) (lf 141304358904001)) (node (node (lf 8191210140627843072142) (lf 1035945575126450262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 14765416540) (lf 1614019) (lf 1614019)) (node (lf 1958123) (lf 8191345248612301635616) (lf 1958123) (lf 1958123)) (lf 3375413)) (node (node (lf 1351139265865973805) (lf 774704900767711256) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 16040714383) (lf 140746079264848) (lf 16040714383) (lf 16040714383)) (node (lf 2023651) (lf 8191345257408394657840) (lf 2023651) (lf 2023651)) (lf 3440993)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 131403519221927) (lf 1080981568782778396) (lf 131403519221927) (lf 131403519221927)) (node (lf 1745107) (lf 720652910891106316) (lf 1745107) (lf 1745107)) (node (lf 16712114389) (lf 1071964470836248644) (lf 16712114389) (lf 16712114389))) (node (node (lf 11879456909) (lf 878304192388087836) (lf 11879456909) (lf 11879456909)) (node (lf 1515699) (lf 9371954905720602493000) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 130851414065166) (lf 123709890928797) (lf 123709890928797)) (lf 1153060609606910172)) (node (node (lf 10805813403) (lf 1135014320561684532) (lf 10805813403) (lf 10805813403)) (node (lf 4228341807) (lf 792718200235491354) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 1153006175592775706) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3252619)) (node (node (lf 123705863954577) (lf 1135033563021803622) (lf 123705863954577) (lf 123705863954577)) (node (lf 98531217821735768159698950) (lf 107764152565820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007368015970476) (lf 14898937916) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408193))) (node (node (node (lf 9666409167489918418951) (lf 3359103) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 1369121227842879528) (lf 8264916056523206393896) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967038103) (lf 7231916387398939181068) (lf 14967038103) (lf 14967038103)) (node (lf 2023639) (lf 1062970465587003462) (lf 2023639) (lf 2023639))) (node (node (lf 14228553874) (lf 954870333990141982) (lf 14228553874) (lf 14228553874)) (node (lf 4362543157) (lf 1135043461646352504) (lf 4362543157) (lf 4362543157)) (node (lf 69825364451359) (lf 999877188910628878) (lf 69825364451359) (lf 69825364451359)) (lf 9445881521099734106334)) (node (node (lf 34636831121423) (lf 1008913531800387648) (lf 34636831121423) (lf 34636831121423)) (node (lf 1581121) (lf 87964957171744) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 792721500716531744) (lf 6912794663) (lf 6912794663)) (lf 3244303)) (node (node (lf 6912598055) (lf 774706006990356510) (lf 6912598055) (lf 6912598055)) (node (lf 1925325) (lf 135802840023108) (lf 1925325) (lf 1925325)) (node (lf 132507191861423) (lf 17180917830) (lf 132507191861423) (lf 132507191861423)) (lf 3195211))) (node (node (node (lf 122891) (lf 107215269789760) (lf 122891) (lf 122891)) (node (lf 106114751766673) (lf 9150449846254446313516) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354475983048) (lf 1152998479011299340) (lf 136354475983048) (lf 136354475983048)) (node (lf 17114833147) (lf 1071986461069115472) (lf 17114833147) (lf 17114833147))) (node (node (lf 153935386189846) (lf 1035935127954047016) (lf 153935386189846) (lf 153935386189846)) (node (lf 1531963) (lf 882803942651101196) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 9445453626350655242266) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 14167680482238421467232)) (node (node (lf 105014166282383) (lf 1144024264971190339) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288670369) (lf 13153894451) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621351947657871400) (lf 9445615759235775758368) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3490079)) (node (node (lf 12550774947) (lf 1035937875122503752) (lf 12550774947) (lf 12550774947)) (node (lf 5436465223) (lf 120958292295760) (lf 5436465223) (lf 5436465223)) (node (lf 1007733) (lf 8191237171017337569328) (lf 1007733) (lf 1007733)) (lf 3539287))) (node (node (node (lf 9961593105864873598986) (lf 107214061027352) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1532083) (lf 9371846808334429126708) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 6493974567954688507918) (lf 16846119067) (lf 16846119067)) (lf 68727329366109)) (node (node (lf 981871590655615122) (lf 954870335063883822) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311917) (lf 806232303759261710) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321437) (lf 1071941381091983386) (lf 15101321437) (lf 15101321437)) (lf 141304224751809)) (node (node (lf 35736342749213) (lf 1144031966183538774) (lf 35736342749213) (lf 35736342749213)) (node (lf 55531042054213) (lf 16577822828) (lf 55531042054213) (lf 55531042054213)) (node (lf 68726792429613) (lf 8781650066171335786528) (lf 68726792429613) (lf 68726792429613)) (lf 3359031)) (node (node (lf 15906218125) (lf 131954817695768) (lf 15906218125) (lf 15906218125)) (node (lf 1513262256791076936) (lf 639588117598289932) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1859795) (lf 107756837699644) (lf 1859795) (lf 1859795)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 11745419407) (lf 9150611967044938924060) (lf 11745419407) (lf 11745419407)) (node (lf 1810645) (lf 8781370831999322030092) (lf 1810645) (lf 1810645)) (node (lf 16980549813) (lf 1062957271447371844) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 1117024662405972040) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 792711605111881742) (lf 139103053717661) (lf 139103053717661)) (lf 70927023726687)) (node (node (lf 14832345243) (lf 954870335869190202) (lf 14832345243) (lf 14832345243)) (node (lf 8523341871) (lf 84667764465690) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 96767761055776) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 123708011454621) (lf 139654084452478) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436416071) (lf 16576462908) (lf 5436416071) (lf 5436416071)) (node (lf 61030076833839) (lf 13153910852) (lf 61030076833839) (lf 61030076833839)) (lf 3178821))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 97318524526761) (lf 9371810772940340330536) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868629) (lf 76970512056332) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 1071978764487606342) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2080579607) (lf 1035935127282958366) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 806222408020246540) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424395685918) (lf 990869989521752078) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9408965512754617893054)) (node (node (lf 34636696870927) (lf 1116999922857476160) (lf 34636696870927) (lf 34636696870927)) (node (lf 70922862567457) (lf 98417028677664) (lf 70922862567457) (lf 70922862567457)) (node (lf 135255904018598) (lf 8781442900588476366880) (lf 135255904018598) (lf 135255904018598)) (lf 3375385)) (node (node (lf 15503532199) (lf 1134993977180651550) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 1062957276212330564) (lf 1794243) (lf 1794243)) (node (lf 9372026984762365821102) (lf 15972810832) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3178833))) (node (node (node (lf 1206988890263601156) (lf 123158389719136) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 132504104607913) (lf 8486511174787770613804) (lf 132504104607913) (lf 132504104607913)) (node (lf 6241869851) (lf 1071933684510752780) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 9445732885811436437596) (lf 17114816747) (lf 17114816747))) (node (node (lf 32437673631771) (lf 1144021519011135528) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 135799081844748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 10335338522) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002361)) (node (node (lf 105014032031887) (lf 1026937276360065108) (lf 105014032031887) (lf 105014032031887)) (node (lf 869299194036617376) (lf 573491) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449960547) (lf 1062937480237989920) (lf 7449960547) (lf 7449960547)) (lf 3326241)) (node (node (lf 128655344124076) (lf 1135030261064368224) (lf 128655344124076) (lf 128655344124076)) (node (lf 6375989319) (lf 135804584968272) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 990888681219342384) (lf 1007667) (lf 1007667)) (lf 3293533))) (node (node (node (lf 783713206245908614) (lf 117660831105048) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11363716799950966136882) (lf 1080987068756918336) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398294557) (lf 720654011073822734) (lf 51133398294557) (lf 51133398294557)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 131954482987054) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 806241099852414990) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101321377) (lf 8191237158922709663770) (lf 15101321377) (lf 15101321377)) (lf 141303956250817)) (node (node (lf 35736342732825) (lf 131956429316192) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953940565910645915652) (lf 96761050193968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 107763951239216) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522871)) (node (node (lf 26941189316623) (lf 1135033558256893976) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 5903651734897633214476) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 5369282620) (lf 8389599349) (lf 8389599349)) (lf 3244397)))) (node (node (node (node (lf 106663500726406) (lf 3539321) (lf 106663500726406) (lf 106663500726406)) (node (lf 131403384938639) (lf 1144046257217454108) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804037) (lf 107761535320076) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040562678857908) (lf 8781641078763290329156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269907) (lf 131954482839580) (lf 1269907) (lf 1269907)) (node (lf 1564839) (lf 9150621006130030886998) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811278492) (lf 78070694772750) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 115457138711704186634747966)) (node (node (lf 121506840682637) (lf 1035935129162006586) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575583) (lf 999883785980239898) (lf 12953575583) (lf 12953575583)) (node (lf 134156258156770) (lf 10738073632) (lf 134156258156770) (lf 134156258156770)) (lf 3178765)) (node (node (lf 1008911880453079196) (lf 123154966773784) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 745551) (lf 122052099407923) (lf 745551) (lf 745551)) (node (lf 13503516619794991923246) (lf 129755526299716) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3293509))) (node (node (node (lf 13490266247) (lf 13087408152) (lf 13490266247) (lf 13490266247)) (node (lf 106114751783081) (lf 1080987067146305576) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239497) (lf 882782498147827724) (lf 15101239497) (lf 15101239497)) (node (lf 1153058410315284664) (lf 1153052355081388102) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671546515) (lf 878296496611885096) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 1112477078286237708) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 1152999578523009038) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841345)) (node (node (lf 86441664369572614550765582) (lf 963880284506996808) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788228421268288241712) (lf 1112510064977739808) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6913040425) (lf 999887084515196960) (lf 6913040425) (lf 6913040425)) (lf 3522841)) (node (node (lf 15503515783) (lf 900814493138354220) (lf 15503515783) (lf 15503515783)) (node (lf 14832738501) (lf 7986610246) (lf 14832738501) (lf 14832738501)) (node (lf 132507192107185) (lf 130856648556636) (lf 132507192107185) (lf 132507192107185)) (lf 3293521))) (node (node (node (lf 112711552868493) (lf 16107307075) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855301943827497287824) (lf 9372062976718496792620) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967087323) (lf 8781650055176219508748) (lf 14967087323) (lf 14967087323)) (lf 9372081034554964132026)) (node (node (lf 85232590957988797898440714) (lf 900827139401121836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311931) (lf 135799081926668) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 129752707727386) (lf 70925010329633) (lf 70925010329633)) (lf 141304358969585)) (node (node (lf 7010483411371519295630) (lf 1135023667417153620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9445602264933327044768) (lf 1466448) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726115) (lf 999887084515360800) (lf 15906726115) (lf 15906726115)) (lf 3178801)) (node (node (lf 33538393350157) (lf 1135033559599251558) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989263) (lf 135805524607056) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 990888681219424304) (lf 2007267) (lf 2007267)) (lf 3277151))) (node (node (node (lf 927837191354310790) (lf 16107724824) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 466995) (lf 1135039060378615872) (lf 466995) (lf 466995)) (node (lf 68725718556701) (lf 96766553096206) (lf 68725718556701) (lf 68725718556701)) (lf 139105067180253)) (node (node (lf 33537051025421) (lf 878304193998700596) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899919622172) (lf 135799216062478) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345474209) (lf 999883785980395546) (lf 141302345474209) (lf 141302345474209)) (lf 9482770506747171700928)) (node (node (lf 10625612834976808796184) (lf 1035953271707844708) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1026937276696404162) (lf 96765009772592) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132507057823917) (lf 122057602613296) (lf 132507057823917) (lf 132507057823917)) (lf 3506491)) (node (node (lf 61027123585039) (lf 9371657643955939688476) (lf 61027123585039) (lf 61027123585039)) (node (lf 1744981) (lf 693631313797922828) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 130849266253884) (lf 8389566565) (lf 8389566565)) (lf 3162479))))) (node (node (node (node (node (lf 90119) (lf 3391859) (lf 90119) (lf 90119)) (node (lf 11879702671) (lf 1080958479038251036) (lf 11879702671) (lf 11879702671)) (node (lf 1531287650685304900) (lf 6493974566855176880140) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7852433461) (lf 990899676335620164) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879456911) (lf 878294296783290396) (lf 11879456911) (lf 11879456911)) (node (lf 417815) (lf 9371909869724328706120) (lf 417815) (lf 417815)) (node (lf 12839492374438441811996) (lf 120955809267726) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345131228)) (node (node (lf 51131384602653) (lf 1035935128759353396) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592303) (lf 720660606197432346) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 999883785980477466) (lf 15504023779) (lf 15504023779)) (lf 3162371)) (node (node (lf 106113677910173) (lf 131956831207435) (lf 106113677910173) (lf 106113677910173)) (node (lf 98530627489893313900199942) (lf 999895880608145456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167116) (lf 573500) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3326269))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 9298167906335885885470) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104419007622332438) (lf 129751768203276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 130849266335814) (lf 2040055) (lf 2040055))) (node (node (lf 12080873618) (lf 878297595452440606) (lf 12080873618) (lf 12080873618)) (node (lf 2023575) (lf 9372063005305799114848) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 8781532962685419290638) (lf 53332690001951) (lf 53332690001951)) (lf 141304358756543)) (node (node (lf 52229017165851) (lf 900827140743299136) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819226783) (lf 16577200160) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 140748226822176) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 1368103) (lf 1026906486611935260) (lf 1368103) (lf 1368103)) (node (lf 1695949) (lf 107757508788275) (lf 1695949) (lf 1695949)) (node (lf 132507192058031) (lf 14898937926) (lf 132507192058031) (lf 132507192058031)) (lf 3293511))) (node (node (node (lf 13423149190) (lf 107214061830190) (lf 13423149190) (lf 13423149190)) (node (lf 132503030849681) (lf 9372080988917983051816) (lf 132503030849681) (lf 132503030849681)) (node (lf 123159665344712) (lf 999876089399001100) (lf 123159665344712) (lf 123159665344712)) (node (lf 8523833435) (lf 1062971565098647632) (lf 8523833435) (lf 8523833435))) (node (node (lf 963857191810515078) (lf 963877533915988008) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526441) (lf 76969840893964) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 720660608143589402) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590849)) (node (node (lf 122606352326811) (lf 1117002671837872200) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691323553) (lf 12013928496) (lf 106115691323553) (lf 106115691323553)) (node (lf 8120999977) (lf 8191237162221244547104) (lf 8120999977) (lf 8120999977)) (lf 3490077)) (node (node (lf 12416589993) (lf 1008911879311720512) (lf 12416589993) (lf 12416589993)) (node (lf 15906480269) (lf 140749501890630) (lf 15906480269) (lf 15906480269)) (node (lf 1153054011731837104) (lf 882802288551755824) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3359063))) (node (node (node (lf 1171471) (lf 107212852920344) (lf 1171471) (lf 1171471)) (node (lf 417827) (lf 9150593962542034059310) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 693632413309550606) (lf 16846151899) (lf 16846151899)) (lf 70926889492573)) (node (node (lf 102815008776339) (lf 1116999921515298860) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977645) (lf 1062947927746248716) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976450695248) (lf 882790193923850266) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 141304358772929)) (node (node (lf 8191210140077751713934) (lf 131955758227542) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 16577691740) (lf 1728707) (lf 1728707)) (node (lf 1925347) (lf 8707854082677108604960) (lf 1925347) (lf 1925347)) (lf 3391797)) (node (node (lf 1351139265865949196) (lf 131951864545304) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 130856783569038) (lf 999920075568562268) (lf 130856783569038) (lf 130856783569038)) (node (lf 2056419) (lf 8707854091473201627184) (lf 2056419) (lf 2056419)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155279) (lf 1080987066340999196) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832804051) (lf 720652911562194956) (lf 14832804051) (lf 14832804051)) (node (lf 16712114357) (lf 1153029265336877124) (lf 16712114357) (lf 16712114357))) (node (node (lf 97317584773261) (lf 878307490923020316) (lf 97317584773261) (lf 97317584773261)) (node (lf 1564857) (lf 9371972920119112007752) (lf 1564857) (lf 1564857)) (node (lf 123709890863261) (lf 140747018862606) (lf 123709890863261) (lf 123709890863261)) (lf 1139548161054703836)) (node (node (lf 88521223397517) (lf 1144021519816441908) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341791) (lf 84666422288410) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 8191345245313766752282) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 123708011454623) (lf 1144040762276560998) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 135802839924796) (lf 1646665) (lf 1646665)) (node (lf 9298226494919463764140) (lf 15838576700) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3440961))) (node (node (node (lf 1171591) (lf 3383707) (lf 1171591) (lf 1171591)) (node (lf 1369129474381430828) (lf 8265006128515753967656) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951382) (lf 792710504929165324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 1071977664975962182) (lf 2039929) (lf 2039929))) (node (node (lf 116560313417874) (lf 963877533244899358) (lf 116560313417874) (lf 116560313417874)) (node (lf 3825639465) (lf 1144050660901109880) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 1062927584633339918) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106302)) (node (node (lf 52229017165839) (lf 1026927930309902400) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222010417) (lf 135800423940128) (lf 35738222010417) (lf 35738222010417)) (node (lf 135255904018658) (lf 8117360113933724549152) (lf 135255904018658) (lf 135255904018658)) (lf 3260687)) (node (node (lf 11342766243) (lf 810734804009386014) (lf 11342766243) (lf 11342766243)) (node (lf 1695939) (lf 990899676335603763) (lf 1695939) (lf 1695939)) (node (lf 9372026984762366017742) (lf 14764703824) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3260747))) (node (node (node (lf 221195) (lf 109964250185800) (lf 221195) (lf 221195)) (node (lf 132504104607917) (lf 9298023798844391161900) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354475966664) (lf 990868890010124300) (lf 136354475966664) (lf 136354475966664)) (node (lf 16980599019) (lf 1153051255569743952) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261038684137005078) (lf 131954482937896) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11585104751533025091634) (lf 76970511982604) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371950412022486253726) (lf 96767358402586) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14167680482238421270592)) (node (node (lf 122606352326799) (lf 1144024269602144328) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197695665) (lf 13154803780) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361843396739112) (lf 87966299504672) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3178785)) (node (node (lf 12550791331) (lf 131954818285640) (lf 12550791331) (lf 12550791331)) (node (lf 6376005711) (lf 120954265763920) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 8707746005082144538672) (lf 958547) (lf 958547)) (lf 3178845))) (node (node (node (lf 81605370723245044522893318) (lf 107215269134360) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1466531) (lf 9371846811632964010042) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675162) (lf 720654009731645454) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68726792364093)) (node (node (lf 981886983952629915) (lf 1008913530592428078) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311901) (lf 9529876494) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 882790194058133530) (lf 141302345490653) (lf 141302345490653)) (lf 141304224686305)) (node (node (lf 35736342749209) (lf 1026943873429831776) (lf 35736342749209) (lf 35736342749209)) (node (lf 11953940565910847266882) (lf 15972810803) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1639378441399517284) (lf 9445732852826087604256) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408183)) (node (node (lf 130304007577741) (lf 1144024264971190296) (lf 130304007577741) (lf 130304007577741)) (node (lf 184723389923400) (lf 639588118269378572) (lf 184723389923400) (lf 184723389923400)) (node (lf 1859763) (lf 990899676335603772) (lf 1859763) (lf 1859763)) (lf 3441003)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 1080990364875931676) (lf 16040452263) (lf 16040452263)) (node (lf 16443416773) (lf 9445453618654073847820) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 1071964470836330564) (lf 16443547861) (lf 16443547861))) (node (node (lf 1812127763) (lf 1008913529384468508) (lf 1812127763) (lf 1812127763)) (node (lf 1564851) (lf 1144046260170244168) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 8781442890692871716878) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023726655)) (node (node (lf 121506572230797) (lf 963877535123947578) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341855) (lf 135800021450778) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681093) (lf 10737909792) (lf 130307497681093) (lf 130307497681093)) (lf 3358983)) (node (node (lf 123708011454609) (lf 1135043458626453624) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436416069) (lf 120952453562419) (lf 5436416069) (lf 5436416069)) (node (lf 69826438324271) (lf 13153992772) (lf 69826438324271) (lf 69826438324271)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 1080973873006575656) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101255881) (lf 990868890009960460) (lf 15101255881) (lf 15101255881)) (node (lf 17249018101) (lf 1153043558988234822) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838675991) (lf 131954482855966) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 806229005090111500) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862875) (lf 999877188910710798) (lf 140202833862875) (lf 140202833862875)) (lf 2105473)) (node (node (lf 52228882915343) (lf 1135014321366990912) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862534689) (lf 87966299349024) (lf 70922862534689) (lf 70922862534689)) (node (lf 1108016365720846502) (lf 882793492458733600) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408153)) (node (node (lf 11745419427) (lf 810742500590780460) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 1071964475467087940) (lf 1925315) (lf 1925315)) (node (lf 9372026984762097385646) (lf 17180917840) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3211601))) (node (node (node (lf 1206988891270258698) (lf 125357412974692) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132503030800529) (lf 1080989266438029356) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376087635) (lf 1152998479011381260) (lf 6376087635) (lf 6376087635)) (lf 17114816731)) (node (node (lf 85231410240267290920763402) (lf 878300894926897196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738222026805) (lf 76971183071244) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051105) (lf 10335420442) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002353)) (node (node (lf 122606218076303) (lf 1035944475614822484) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620231119024) (lf 1466438) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8255299691) (lf 1071944679626948640) (lf 8255299691) (lf 8255299691)) (lf 3457325)) (node (node (lf 128655344107682) (lf 131956697333860) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449731143) (lf 129749620490291) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 999895880608301104) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3342685))) (node (node (node (lf 927828394321764486) (lf 123158389325848) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1387172460663054386) (lf 9150593972437638709312) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725987057749) (lf 8117288046444081840142) (lf 68725987057749) (lf 68725987057749)) (lf 114852565098911132447113276)) (node (node (lf 18143888236557) (lf 1116999921649516590) (lf 18143888236557) (lf 18143888236557)) (node (lf 95507501207548606221221916) (lf 78069352521742) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490593) (lf 9445615755937240875034) (lf 141302345490593) (lf 141302345490593)) (lf 141303956119745)) (node (node (lf 53328528777241) (lf 1117015865977405536) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172896167502018) (lf 882803945067020336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639378441399468076) (lf 11811733552) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3359035)) (node (node (lf 61026184060967) (lf 139654083887128) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 84671790792716) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 120952453644348) (lf 8121131109) (lf 8121131109)) (lf 3260781)))) (node (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715618958) (lf 8412490003615593103390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482325) (lf 9395814412) (lf 16443482325) (lf 16443482325)) (node (lf 991351) (lf 8781650085962545086532) (lf 991351) (lf 991351))) (node (node (lf 1728659) (lf 1116999920441557020) (lf 1728659) (lf 1728659)) (node (lf 1564823) (lf 1080989269927690336) (lf 1564823) (lf 1564823)) (node (lf 9298154428528259072156) (lf 882783596988366862) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 115457138711704186634616894)) (node (node (lf 14832345229) (lf 131954483085370) (lf 14832345229) (lf 14832345229)) (node (lf 17114341567) (lf 1071941381091909658) (lf 17114341567) (lf 17114341567)) (node (lf 129757741859012) (lf 120957017227296) (lf 129757741859012) (lf 129757741859012)) (lf 3195149)) (node (node (lf 1008911880453079184) (lf 16107307032) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 876623) (lf 130849266171955) (lf 876623) (lf 876623)) (node (lf 13503584176538449985582) (lf 130855037943876) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342661))) (node (node (node (lf 13490266257) (lf 107212853870620) (lf 13490266257) (lf 13490266257)) (node (lf 97318524493969) (lf 9298167911833444024360) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950549) (lf 8191237151226128269324) (lf 16711950549) (lf 16711950549)) (node (lf 2056315) (lf 999920069864292432) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 878300894658461736) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 9395658764) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 87971265249306) (lf 140202699612375) (lf 140202699612375)) (lf 70927023808609)) (node (node (lf 86441664369572064459407374) (lf 1008916280780783688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 96718788228421268288241696) (lf 999887084515123232) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121016393) (lf 1071944679626866720) (lf 8121016393) (lf 8121016393)) (lf 3162395)) (node (node (lf 8486285992611741450374) (lf 1035922481959714860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480325) (lf 16576544838) (lf 15906480325) (lf 15906480325)) (node (lf 141303419363505) (lf 140752253354076) (lf 141303419363505) (lf 141303419363505)) (lf 3342673))) (node (node (node (lf 94568470151309) (lf 16107724944) (lf 94568470151309) (lf 94568470151309)) (node (lf 8855301943827363070096) (lf 9372080991117006307372) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832853203) (lf 84671925010446) (lf 14832853203) (lf 14832853203)) (lf 2072701)) (node (node (lf 85232590957989897410068490) (lf 1008913530458210348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 33539064504365) (lf 990890333708189708) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010313297) (lf 130852219371546) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969569)) (node (node (lf 8191075032088930599054) (lf 1144030866671910996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027619828400288) (lf 974928) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1941739) (lf 1062937480238071840) (lf 1941739) (lf 1941739)) (lf 3211569)) (node (node (lf 59927477755949) (lf 136355549151352) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731087) (lf 130849266335795) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 999895880608383024) (lf 2007251) (lf 2007251)) (lf 3318163))) (node (node (node (lf 9731956877) (lf 136352529055768) (lf 9731956877) (lf 9731956877)) (node (lf 516153) (lf 1144046259633373248) (lf 516153) (lf 516153)) (node (lf 12839492374438441861204) (lf 9529950222) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224719085)) (node (node (lf 51129237069837) (lf 878307492533633076) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714816837451367415836) (lf 78070694699022) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 17248821409) (lf 1062934181703106586) (lf 17248821409) (lf 17248821409)) (lf 9482770506747171569856)) (node (node (lf 10625756950164884652056) (lf 131956697751652) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1026937276964839618) (lf 96762392371248) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104396091565) (lf 129754184122416) (lf 139104396091565) (lf 139104396091565)) (lf 3178813)) (node (node (lf 11142328850567662002214) (lf 8412471988117571960860) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 51132995625029) (lf 8117261023746805940236) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 140746078863420) (lf 8389566549) (lf 8389566549)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 16040468655) (lf 7895990175650529263644) (lf 16040468655) (lf 16040468655)) (node (lf 1531287651155091524) (lf 720652910220017676) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16980582645) (lf 999906875724578884) (lf 16980582645) (lf 16980582645))) (node (node (lf 97317584773263) (lf 878296495806578716) (lf 97317584773263) (lf 97317584773263)) (node (lf 516119) (lf 8486511190180933402696) (lf 516119) (lf 516119)) (node (lf 139103053766869) (lf 122055320911886) (lf 139103053766869) (lf 139103053766869)) (lf 1153060609606975724)) (node (node (lf 51131384569869) (lf 131954483036212) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592287) (lf 10335182874) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 1062934181703188506) (lf 15369789603) (lf 15369789603)) (lf 3195139)) (node (node (lf 123705863954589) (lf 131956831969382) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 1071953475719815216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007368016167084) (lf 655420) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (node (lf 35737416605737) (lf 1080989265498505246) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422856248573974) (lf 130851279847436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2089207) (lf 140746078945350) (lf 2089207) (lf 2089207))) (node (node (lf 14228357266) (lf 878307491057238046) (lf 14228357266) (lf 14228357266)) (node (lf 9076653869361316282518) (lf 1080990369707769956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 78070694854670) (lf 69825498701855) (lf 69825498701855)) (lf 140204578824415)) (node (node (lf 18144022421519) (lf 954870336271843392) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325167) (lf 792721498770374688) (lf 17114325167) (lf 17114325167)) (node (lf 6913024071) (lf 7231916398394055458848) (lf 6913024071) (lf 6913024071)) (lf 3162383)) (node (node (lf 3154452519) (lf 131951865495580) (lf 3154452519) (lf 3154452519)) (node (lf 1679555) (lf 107764152664132) (lf 1679555) (lf 1679555)) (node (lf 140203907735759) (lf 15838576710) (lf 140203907735759) (lf 140203907735759)) (lf 3342663))) (node (node (node (lf 13423149200) (lf 107214464483380) (lf 13423149200) (lf 13423149200)) (node (lf 106114751766697) (lf 8265006130714777223212) (lf 106114751766697) (lf 106114751766697)) (node (lf 136354475983060) (lf 1062926485121712140) (lf 136354475983060) (lf 136354475983060)) (node (lf 8523833403) (lf 1071978764487606352) (lf 8523833403) (lf 8523833403))) (node (node (lf 153933775577110) (lf 1008913530189774888) (lf 153933775577110) (lf 153933775577110)) (node (lf 16711688377) (lf 98415686418444) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194654) (lf 8117288053041151606810) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889394241)) (node (node (lf 88521357582479) (lf 1135017070347386952) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744817) (lf 491571) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778593321) (lf 8707745996286051516448) (lf 6778593321) (lf 6778593321)) (lf 3359007)) (node (node (lf 101166882300070) (lf 131954281414720) (lf 101166882300070) (lf 101166882300070)) (node (lf 1062970472097415308) (lf 140754065293382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663541424) (lf 882802288686039088) (lf 140753663541424) (lf 140753663541424)) (lf 3408215))) (node (node (node (lf 9961593097067773902854) (lf 107212987154456) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 417811) (lf 9298276001523035996206) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 8191048001141289992206) (lf 14967070875) (lf 14967070875)) (lf 70926889492541)) (node (node (lf 120409073901723) (lf 878307492130979886) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221977629) (lf 1071955127001006092) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 84667093450778) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304224751857)) (node (node (lf 1318945) (lf 1117010368419266646) (lf 1318945) (lf 1318945)) (node (lf 1859779) (lf 16577708126) (lf 1859779) (lf 1859779)) (node (lf 2056427) (lf 8781641058972081029152) (lf 2056427) (lf 2056427)) (lf 3506485)) (node (node (lf 11879686285) (lf 131952669949976) (lf 11879686285) (lf 11879686285)) (node (lf 53331750412361) (lf 78074720927756) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056403) (lf 8781641067768174051376) (lf 2056403) (lf 2056403)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 131404458762415) (lf 8486529180390187106332) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804037) (lf 8117288045344570212364) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 990899676335702084) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879587985) (lf 900827138327379996) (lf 11879587985) (lf 11879587985)) (node (lf 1515687) (lf 1080990367828721736) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 7231916388498450808846) (lf 139103322218653) (lf 139103322218653)) (lf 1153060609204256988)) (node (node (lf 121506840682651) (lf 878307492936286266) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523341883) (lf 882803943590625306) (lf 8523341883) (lf 8523341883)) (node (lf 6778806341) (lf 8707854079378573721626) (lf 6778806341) (lf 6778806341)) (lf 3416479)) (node (node (lf 106113677893777) (lf 136355549569144) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 4698112051) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007367613317292) (lf 15972810812) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3522881))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 1369129474381430824) (lf 9150449844055423057960) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101255893) (lf 792710505600253964) (lf 15101255893) (lf 15101255893)) (node (lf 8658034805) (lf 1153042459476590662) (lf 8658034805) (lf 8658034805))) (node (node (lf 14228553884) (lf 1008913529518686238) (lf 14228553884) (lf 14228553884)) (node (lf 3825639449) (lf 1144052859924365436) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 1071934784022298638) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099733975230)) (node (node (lf 52231030448159) (lf 1035935129564659776) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738221944865) (lf 882803943993278496) (lf 35738221944865) (lf 35738221944865)) (node (lf 1108016365720846502) (lf 8191147090228696973344) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293455)) (node (node (lf 11745435815) (lf 837756401773658142) (lf 11745435815) (lf 11745435815)) (node (lf 1794255) (lf 999906881429028932) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017710) (lf 14898937936) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3293515))) (node (node (node (lf 1155085) (lf 116561319952468) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 9371810775139363586092) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 999876089399083020) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1153052355081388112) (lf 16980599003) (lf 16980599003))) (node (node (lf 153935386247193) (lf 1116999921246863400) (lf 153935386247193) (lf 153935386247193)) (node (lf 94905178124558541550665754) (lf 98415686500364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 10335256602) (lf 1843297) (lf 1843297)) (lf 14167680482238152835136)) (node (node (lf 122608365609119) (lf 963886881576763476) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197695649) (lf 13154312260) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 990879885126320160) (lf 1925227) (lf 1925227)) (lf 3211553)) (node (node (lf 102266259734690) (lf 1035951069262037088) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449747535) (lf 135804450734160) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 8781532981377116962864) (lf 958515) (lf 958515)) (lf 3195229))) (node (node (node (lf 96216999387271) (lf 109964249595928) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466515) (lf 1080973874617188416) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 7231844330904412749838) (lf 1810525) (lf 1810525)) (lf 114852675792889672658419804)) (node (node (lf 981886983818403986) (lf 1026927929101942830) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570810925) (lf 12013649934) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025212065) (lf 882790194729222170) (lf 123710025212065) (lf 123710025212065)) (lf 141304224686273)) (node (node (lf 53328528793625) (lf 1035951072684589152) (lf 53328528793625) (lf 53328528793625)) (node (lf 11953868501719538221060) (lf 15973376110) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639370194860933164) (lf 8781713116566119088160) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3424567)) (node (node (lf 129754184654988) (lf 1035951066443415576) (lf 129754184654988) (lf 129754184654988)) (node (lf 184724396580942) (lf 8190993956846249820172) (lf 184724396580942) (lf 184724396580942)) (node (lf 9224480056518695862450) (lf 1062957271447273532) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 9150620974244193681436) (lf 16040583343) (lf 16040583343)) (node (lf 1745093) (lf 96766418878476) (lf 1745093) (lf 1745093)) (node (lf 16443547829) (lf 1153029265336959044) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570256915) (lf 1026927927893983260) (lf 5570256915) (lf 5570256915)) (node (lf 1466535) (lf 9372081006510169096264) (lf 1466535) (lf 1466535)) (node (lf 8265136760400524181660) (lf 882783596854083598) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 69826438225983)) (node (node (lf 10805813389) (lf 1008913531397734458) (lf 10805813389) (lf 10805813389)) (node (lf 12953575611) (lf 990876586591281178) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 107762877497376) (lf 134706081079493) (lf 134706081079493)) (lf 3383707)) (node (node (lf 864779649745649808) (lf 1144050657881211000) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1646789) (lf 120958292295740) (lf 1646789) (lf 1646789)) (node (lf 69826438291503) (lf 120959433146436) (lf 69826438291503) (lf 69826438291503)) (lf 3227973))) (node (node (node (lf 11342585991) (lf 3211649) (lf 11342585991) (lf 11342585991)) (node (lf 97318524526737) (lf 9371846801737359360040) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711950551) (lf 1071933684510588940) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 1071986461069115462) (lf 16712114361) (lf 16712114361))) (node (node (lf 5838725143) (lf 1116999920575774750) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 1112473779751305228) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 1062927584633421838) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841401)) (node (node (lf 52228882882575) (lf 1144021520621748288) (lf 52228882882575) (lf 52228882882575)) (node (lf 70922862469153) (lf 98417028759584) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121016421) (lf 87965628334112) (lf 8121016421) (lf 8121016421)) (lf 3424537)) (node (node (lf 15503515811) (lf 837764098355052588) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 5369282611) (lf 1925339) (lf 1925339)) (node (lf 9372022478413690945710) (lf 122060555403356) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3244369))) (node (node (node (lf 9887652997285959254020) (lf 126456924602470) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132504104607889) (lf 1135039059036438572) (lf 132504104607889) (lf 132504104607889)) (node (lf 8255168603) (lf 8191345237617185357836) (lf 8255168603) (lf 8255168603)) (lf 17114816699)) (node (node (lf 85232590831888008332066826) (lf 878304193461829676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026797) (lf 98415686582284) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010329681) (lf 120956614574106) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002337)) (node (node (lf 122606218043535) (lf 131955624009812) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231119008) (lf 2023494) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13355992209000642732130) (lf 1153009474127577120) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3522861)) (node (node (lf 128655344124066) (lf 1135032460087623780) (lf 128655344124066) (lf 128655344124066)) (node (lf 5302181903) (lf 129754385449040) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 1062946276331012144) (lf 2023669) (lf 2023669)) (lf 3162463))) (node (node (node (lf 927837190414786694) (lf 125357412614168) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16443187381) (lf 9150611986836148224064) (lf 16443187381) (lf 16443187381)) (node (lf 53332555767837) (lf 8707583856803861233678) (lf 53332555767837) (lf 53332555767837)) (lf 141304224768237)) (node (node (lf 33537319477275) (lf 1135014320159031342) (lf 33537319477275) (lf 33537319477275)) (node (lf 95509714830349899919687724) (lf 882803942785318926) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 17248821469) (lf 84667764621338) (lf 17248821469) (lf 17248821469)) (lf 141303419248833)) (node (node (lf 53330676293661) (lf 1135030264486920288) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284611965122) (lf 96761721282608) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 139104396091627) (lf 11811815472) (lf 139104396091627) (lf 139104396091627)) (lf 3391803)) (node (node (lf 61027123601455) (lf 8412426952121298173980) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430134419) (lf 693631312455745548) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 122052099489852) (lf 8121131093) (lf 8121131093)) (lf 3309933)))) (node (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 1080969474288910366) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 9395896332) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 120952453726278) (lf 1040503) (lf 1040503))) (node (node (lf 10403111059) (lf 1135014318951071772) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 1117024664016584800) (lf 2023615) (lf 2023615)) (node (lf 9298167940976408625308) (lf 882783597659455502) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358985967)) (node (node (lf 990879889489084556) (lf 1116999922454822970) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325103) (lf 1153006175592538138) (lf 12819325103) (lf 12819325103)) (node (lf 134155788370116) (lf 122056528871456) (lf 134155788370116) (lf 134155788370116)) (lf 3244301)) (node (node (lf 1008911880453062800) (lf 864776900026302492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 647179) (lf 107756837699635) (lf 647179) (lf 647179)) (node (lf 13503584176538181550126) (lf 140750642741316) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3162439))) (node (node (node (lf 11275468934) (lf 107212988088350) (lf 11275468934) (lf 11275468934)) (node (lf 132503030849705) (lf 1080990365681238056) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711852233) (lf 8707745985290935238668) (lf 16711852233) (lf 16711852233)) (node (lf 8523849851) (lf 1062970465587003472) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546503) (lf 878307491728326696) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 12013633548) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 720660606801412122) (lf 140202699612319) (lf 140202699612319)) (lf 70927023808577)) (node (node (lf 88521357615255) (lf 1026930679290298440) (lf 88521357615255) (lf 88521357615255)) (node (lf 96718788228421268288176160) (lf 1112511164489383968) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8121016361) (lf 882793492593016864) (lf 8121016361) (lf 8121016361)) (lf 3195163)) (node (node (lf 1384489) (lf 837768496401563700) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 120952453644339) (lf 13758931085) (lf 13758931085)) (node (lf 141303419347121) (lf 129757271130206) (lf 141303419347121) (lf 141303419347121)) (lf 3391829))) (node (node (node (lf 112160656195725) (lf 136352529252472) (lf 112160656195725) (lf 112160656195725)) (node (lf 1466419) (lf 9150422825756193669166) (lf 1466419) (lf 1466419)) (node (lf 16846135515) (lf 693632411967373326) (lf 16846135515) (lf 16846135515)) (lf 70926889607277)) (node (node (lf 102815008792731) (lf 1026927928967725100) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860085) (lf 1112510063635562508) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555735073) (lf 140747824168986) (lf 53332555735073) (lf 53332555735073)) (lf 141304358969537)) (node (node (lf 8191210140627843104918) (lf 1008923977362178134) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 565315) (lf 2023504) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 1071944679627030560) (lf 16040943843) (lf 16040943843)) (lf 3309873)) (node (node (lf 59926672416781) (lf 138554572406908) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 130849870561360) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 1062946276331094064) (lf 2007219) (lf 2007219)) (lf 3342687))) (node (node (node (lf 88520417992845) (lf 138551552344088) (lf 88520417992845) (lf 88520417992845)) (node (lf 466967) (lf 9298276011418640646208) (lf 466967) (lf 466967)) (node (lf 12839366271999406669852) (lf 107761669537806) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224719069)) (node (node (lf 51131384569883) (lf 900827139937992756) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899516968988) (lf 98415820800014) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1153045214564941984) (lf 1071941381092065306) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482770506746634698944)) (node (node (lf 10625756967207516225564) (lf 1117018065000661092) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 56630687899719) (lf 98418102501424) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057627309) (lf 130853695766576) (lf 132507057627309) (lf 132507057627309)) (lf 3195197)) (node (node (lf 11142328850567594819598) (lf 8486258964412544385052) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 8191048000041778364428) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566517) (lf 122052099571772) (lf 8389566517) (lf 8389566517)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p29805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a27aec45b1eb91a9e1e1811b08b6132424b849b0d4e18443434f8587923e0e016807d00e93e06082848093a713cc26e89d29eff0e742e285710fee1f7439183d1073e3df45f58c9900aa3d0407d80f319521a3c6314f7d873a17142b887f1103e1d741e48f7b0fa51a3e04d868e9ef700b404180748fa700b43e9807a9edb104c05347d383e208b419883371a6d17161e88cad1bf20cc47bd85c51eca38ac26e87d28b8b0f446568df906620f247bd8f6d079a38c435a821f06b2354c27187d3138a24ac5238e2b00b6116c2e24f7b9bf20f247b78f79903e1d747bbc22d03e23dd6016807a9ee70b2c7b8c56303ad3dbe62383c9073e1c7402a802d020201d40418d529edb37e419883cd1c62133c3e984eb1c553dae08080548fa737e41e68e310fa603cc07f8cfd1ed3026c7b3c46701d51f4e6fc8e91188e0f4465683c9073612043e987dd0ebe08b40f8807d00f13a461cf839b020e3a427b0c39d1c623d846fb4f65878601fc08d805e9ec70e746a98d371ec307742b845c5899229cc79185c49ebf3cb43dd4f5d89d613227adc3e7073e0e64267849b09323cac1fd8efe9eab0ea41d28f538c56189c2614f518a22370a3cdc79b06e13d2e10880769e573d2c79583cb073e0e747a884dd1c1a38e41df8c4b1e8237f27a8c3cb1ea6364a7a5cf4b1eaa3d427accd531e82302a7aac3cb079e0f447a984df1ea93d5e0a6815519853d566d483a50752133c35184c91902053468c4f5387760f2c6d14f519e963cac1e583cf07a20e7c1cd84cf07520e9464e8e0b0d461324090814d02aa34fc67684df1c0a0f0c61c80f51e9e37aa3a0c7fd0e813d3e61c8e0907560e940f080550e36207439e80d9059608640e985b30b7a07ba7a6c6a309913c0e3f787f7103a1f7439e87231e053d2e1e58f49879a36927a3c417014d3d063368f409e8b105c7a1c09b014d3d060f081071e7f15c473480549e7b132c3e94f3b86920d3c1534f399cd215c279bc26f04da006a79ac21900f53cce0bc8045037e08c2798c7030b521bf2797c21900ed3cae79583c1077a0f2c70283cb09ba3832795c3bd07960f347958e069e5b1f743af4f2b87820ef41e583d1099e0ea41d28f2b0d46132464e8e05029a137c69f4f2b87960f3c7054eff803a3bfa794c3c500c53a2e1e08e8a9e4f051c0a582a69e4b137c1f844cb8fba1fda263c4cb075e131a791c5a70b420ee275dc62706463aea357c6270d5d3c861cb837a9e3f0a4414681649e3b13bc24d47b18f620e8a78dc7950f693c6639287870f793b9e18e835490573b9c4154f178e523c5640f87f09e27182c31d4f11863a1b8c1ad42cf84c6034c1674f0f84c60b3a786c82d105518ee31282c90c753c2e22c813501ad3c260c983589e0f063c1ac4f059dfa014a781c0510006035a3cac81f0f293a9e75383709e0339b438d4eff80a20dbc77ec7250f0e1e7277dc7a3101e1caa3bac82d0ee93be612a80908ecb06cc298470f8e1e1d941394ec79d8e09ca77bc6250c753ade3128eb69deb18941648eb69de7179c3444ef1864e16c23e2c2c5063a094c1aa47699dce1f12389c7130ed109ce13082729ddf189c32586aa9ddb204c775c8250f7d3ba676d80ca9d7f18a475f4ee7905a2042772c2bf06a93b8e2be868a9dc31e3440ac81710293b7e30786889dbb033476dc71110313b6632586869daf3af44094161882602b20aec15d053a058276ac24f0b913b4e38e8ed1903e1d3a767c60f0af214642f286849d9b184c344478f8e261e3a75cceb901991cde40b87369d9718943048ebf051e18ea764c6250c1a0b0c31d4ec79d820322762c8250e69200e39980c88e2f1c5c40185d49d873abc3994ec19d7a1cd275fc5050a613af641287649d77195c357476b8e2e1dac1444e73851239cc3994eb98e6e205c3c64eb78c0e18ea3c4c5e9054d0ce63c483388e73031415347118e221ce275ac26b0c4e195c2f7427984d209e2759c30b1d63190c166c26305993abe41687c49467192c3564a2f89f204640cf468f88c203aa345c68f0bb21a2a291c6110d190d061828341051239cc3c4451d8c5206dc284852e86bb14742ed852286b30d741468358945b28cc51686bd145d2aae53c8aab0d762ab2756c41b092d3aae0a28ea9813603aa3f5c6150a311b96372831d0d5d0d3608b805e868f0d341a382a68f371e6c2a5870d8e1a1faa753c7f31d4b203c3cb4ea385360d52213c623084d3a861e1811d00bd3a7e3ac88170edd3a761df80609cc709bc05d8e629d3706cc2994e9984563a5e38e881f0eb93a5610385b08e17014c38f870b0f2e0dc2749c5110add3a4602a84811d1f1c84746c7fd0fa106d60db81b50b613a2e2ae83b89d1315641dc4e87834617ba742c1eb0b113a0e23185ee9d0307e40344e7f88ce0ee273ec1ad038d014e024805280d3012c0344e7b840a01da73cc4230baa1f1c73bc82510091e7e40e879e9ceb0a243b18e73905a1daa738c02500d11b5e194864b0dad39be38d8727903a1c9a736c81d0e7939ae39f881f0e5139a63fb87dd0e45399e181826305ae0b32732c3f308451b5e31384bb0dae1aba731c62903660a9a730c3230cae0b4a72fc3e300f539761df83789cb70c1c0b883408a6b06e429a4e59836614ba72bc05903dd2a6e31086231535297e181830514bd395615582d50675) (ReplayFast.packedGroup 6 0x1ec4d0c12102fe133c4cfc413092912361e789d31816355c6aa8f571ed613b438d881d1f0d025e7b0839d0776025c1e8848c812f0eec7b0839d012e3cd4246ce23188235347018fc719f5025e04b8da109220eac7b083c9073e0e6c1e7848d195a311c71b80551f061c6c0908155103a33f439e821901b201dc165801103ad12466618c7102022faa246c5c50cce0eec1d48f610cba087c24689a709223d6c6384491843e0f24197899f06b21bdc37184991346130c1f38431134112361dd8f61073e0e742468beb1f923272246c48d1eaa12442e28667079e0eec7b0821f07923d6c1978da91f0605640ab821900ee003c01a80ab04d20a9c15f81ef13713d6e1e789d31aaa3d5c0908f9b1f89025e1dd8f61012e3cd47118c411a9a04047e64f359ec20f346a88c451c6204047e540979b42087c0488cc3012e00b41d48f610b8a19741e4839f1e6a354c623832f00aa3d6c391871d0fba207c3af874f1e9f08b40bf81f1024201ea79ac3cf043e0244661802d07763d842e286671b523cd409081551f4e3d841ce8f4e812f0eec7b080f3012e3f3471183cd1c613f366d08fcb873e0e741e68c451c0e3f2602a8fc78e461f743fb8e929f873b1471283d91c413b161e783cd1c65025e079821f012200b41dd846f1ec217141e4839f07360e647e18e231aa6311c704832f00aa1c8c38d871d0fba207440f875f0e7a1d3c116823103e201ec090815502f605fc67e82b907ce035c77f8095012e17f420180cb0f7f3b143df4fc3843e02447e18da90b8a199c079802d07763d8410f839d1e6a04840aa8fa71e9f3f1c7a78e9319d93f1e1ce8e931c193d3e1ce839f07361a8c7498f4e9f8b0e747498d3e9e6b0f2479a4fc3879e3682076c46701d93f060d181d69e9b13d47a64fbf8d5213227dec5db0bca1a327ddce311e8238a27dcc65103ad3ede35185b29f6b181c3464fb386ce17ba7d5c10d1f56017a3bfc81f0efd3ec626984809f5f0b141aa4fad873e0e6c3f787f7103a1f7439e872301ae000c02b4fab875203aa7a4c81d0e7a3d2406c4fa9865608b27d3c39f0fee3e6c3ee8bf90e4601527d2c39f073a38dc6248f411c593e8e1fd84828b8b17146d04fa188ce03c27cec1550d1d330e7d081551f3a330c07d8c0a9f4303cc7d08c0b1ed23e727d0c0f30202041c07d8d4f0d1e330a7c4c7fd0f013d860ee81db188d2bee3c387248b8b0e741e886a70b8a2bec6568c990ae21fdc3ee87230fea1ff43e887ef103a1cf41e883cd19563d84638814518c63dac5f58f8901fe32a47c9c0891d413e261e883cd1956051463183cf195e04841e4839f0736035c0498563022e3e24654848307f6029a7c4c11708b60f0c7508e2b07720624658833111193dae1cf80fb00a93d863fa87fd0fa21e041e883cd19560cbc7c48ca908b63d8407980f718c6026c07782cb05ee09c40524f6187a21fd43fe87d11f1232a43fb87dd0e4633ec5f583cd19560cbc3f8881f0e9e04840bf84e31c5632c267dc39f1ed52bee2e28121079a0f3c1cf839b15f605340a08e331bee3d8467d87ef103a1cf47d08f9318893e861e4839f073601fc7a480d901fe3a847144f49859608642b181d7002201da57dc5c502421a9c1e6839d15f637dc6fc8d3702aa15c467387f10fea207c3fe874f0fa23d8c619807d1e9203cc07c805f078637d27b1c39f073603d47814f49879a37dc7a48df51c5637f4271833702fd3d261cd84df090138ae22d83c3023a13b47c64afb95f63d223a8c7fd0ea12bee35385c50242055457d8f631e7e38aa7cfc75d04593cfe1e48e91805a01f47974e2b865e171409086a7043e0e7c1ce8f9d1e7e38ac2b88f9b17f23d0467c4e2b988e38ac26f8e909f3b040407b8bf89e7f0e7c1ce8f9d17f23cfc67e4f9d873e0e741cd8f9b0ae2311c02a87230e361f7440e87830e7a0bfc06b82710126104c0554f9b873e0e6c3f78f99903a1cf406c82191f2f0b2c7cac56303de074a7b1c6a70b8a04840aa8afb07920e7c1cd8f631eae00b410c807700fa302c7c9c0fb1e053e4640f87ce9f1f158c2d94f878e7a116c09083c9073e0e6c7ab82191f0e03640798f8d8826125a7c3c2cb1ebb158c0eb801907712bee1e7839f073a0e6c71b8d551f0e33fc2b880f71e061fbc624881d0e7a035c049811d1ed917161e883cf0d4e0f341e4839d0b8a3d746578cad195632c464c88370d4615c465487f10fea207c3fe875d0fa23e2463884f5098e10ac57d8af9073e0e747a08beb011206741958f3b046200c47c5c1bf007d3e261cd8f889ebb0f3c35385c5079a0f241ce8f5d1bee37f46fc8dfb0ae220dc3fa8df50ffa1f447c58f7b1a6d3e2e1e68df70736137c24080f301f23da46734f5d87923dec7ae4033806a00cc79d819c9f07086403c4f5d8d4e17141e48f831eb93e2626f8f809f0f0f3c1ce839b1c6e38b42b884df020a3dfe3fa8e8d09013df603d80131ef3158c1dc4f6f88b613227aec3c913a60cbc7bc839d0fe215c47b7483788b61a8c41b49d3879a0f3c1e4839f073a355c6a88d551eb21a8c6a7845b106f13b426446a79b0a07746d345c5873a17142b886b5079a0f3c1e883c91efe3df46578cab19320cc441b8c7101121a9c654868b13a51a9e27786a6906f0f441e68cab0fea1ff43e887f1103e20dc1e4839b09c61b343488f5d1f02)) (q (ReplayFast.packedGroup 6 0xe740ee83990ae21fdc3ee872300660f5c1e583e707122fb467d8c7287cf0f4c1e58c4f19f6356a1c4c03303ba0e741cc85710fee1f7439183e70fe2207c3ae83cb043e0f241c488370cf204840ac8155083a0cbc67d822d15ae07c41698f9481530e7c1cd8cfb17f603dc06b82ff012609c4054441d981a331407d8fac87cf0f541e58d5f19f6314a1c4c033071210721ccc03307aa0f5c1e983cb079219741cc83c307ce32d465c845b09210f9e1cc865d00660f9c1e583d307aa3cfc723439980660e6432e83d3079610746d745c588360df220ec45b133d0e660ee83d707960eec1cc8bed18e6107464f4399877607741e983cb0712313c708841d1ab50e261dd81dd07aa0f2c1e4839f073a0e6c1cc8389181a314c61d8837024205545fd80f70722144474987ef0fe62074407873d0f2e035c001837087130eec1d483d507960f246d986a3106e130c0908155083e07741e5839f073a0e6c1cc85c51a8233bc197810119f63d8c39187250e3615bc3ee8787103a1d7c3d3873d0462035c29d8547000e0e222e2c1dd1815025e00e85110e1500ce04b8df90b8a37cc1e68df7134e37d43328dfd09e200ca523c47f0d4f3e443da4033948e025c6f983cd1bee37e42e289a71bea19946fe83d119321a9c5c88b93079238ec03f814d006601d271dcdf507a232641e68df71a6e137c71d8deb06c60efc7538f1d103e1ed4792838d082e0dda78ec363073a0e6c3f887cf0ade11fc28683fb06f93a9e07980f919ce3a460aa8f689c770e741ca8e9307e2355e3f8881f0f69291e04b8df3079a37dc4d383d119321a9c1e48f03148d35560f8822c948f30cc6fa8df9073e0e741cd8d3709be040c02a87230e4a1f743c387f70f7a1f542b783f108fe14341c683fb06d637ac1bdc36306f5269e04b8df307a232641e68df7079e37ec35385c50cba0f244d38f6509d6291a67cc3fb0939291e69b83c308b6087c24d83f51bfa0d6419b84e3148e01644e243f5906e05641fa49a7812e37cc1e68df709d6269a661c1ef1491269e04b8df318660f346fb83d119320f3c6fd86a71bf2171432e821f134e330c1e483cd1bee0f447818c98998737f46f9821f1a6e0d6419b84e30b9229ca4d3c45b07920e744d388371a6e04840ac815519ce0fd47b183bb1d2637aa20ec101083932c674985111d4d10761cf80550e461f743fb839d1d25025e04b8da087cf0f0c22d83e6812f17141e8841d1aaa0f3c04b83c919623a4471b4cb1879e0f243368e911c592f1e016807d00ed2f1610c8f8e883b0f341e880970b8a19741e1841d023626847b28caa9343116c78e441d812e0f342e2841d134238c24e9c07d1d4126861e686671c6a0f0c32e811d09ee330a3a9c7870ea5107604b83c3079e0f442e2865d0792116c20e8cad195e199c65884ed092320dc351849b092a130c08a80c102b60c6c248441d879e025c2e2865d13a605640aa841d0cce369a20ec45b0786087c1e489a107ea0d646ab8bc5178e340419780f7023a1274446841d081a33e41dc43f588b613b43518495098618ac1fa843308221bf41a9828b051e33e41dc83670a6208642db4cf98ac2157c2f749d38b8a197404b83cf13a6199c71b845b19f1274e22d89d319f30f0c1e482191ef9274e1e789a188b60f0c71d84ed07cf047424d40978b8a0f2404b89d313420f441e683e71aaa33e4781c14d1ef533e61cf839d1f75269e0a68f4c9343388c3368e1e87cf171404b89d31ec2087c1e4839f07360f441e78fa5134e0cbc0808cfb0e461c6c38e87dd103a207c3af873d0e9e08b40f88d5507ce26847ba812102aa1f4c26f8cf91f2e03626aaccad0cda32a24e9cc470cda310a1f3c097078e0da479589a70e3a0f9c40f81210e9e1f4a4d3c39f073a3d646a747d3865e05fa1f3c7230fba1d7c7b083c90fa6274c1978f76812f3d842e2809707ce269c6aa8e231882199c71384fb0cba302c70181190836127a6aac65d079a38c43338e3509f60464661c413093d269e32e845b09de046424d43e79ec20eec1f389a71c46330c62049a79ec20e741e68c451c62269c70343e78776025c7b0839d07ce388c6208e03134f00744d34cc39c06302e00e839d134f3f1c02943e787920f441e789a707ce32b471b814d1f050f9e1e783d107760ea47b085c507920e7c1ce839b0cce0f9c5f58caf196232747a68121028a318c07d8f031d25269e6d383cf07a213bc1d485c50cba0f2433383e7195e32c47a686a3030606242618499092310cc37e43e787920f3c2e28667029a36a441b8daa812f3d8404b83e71342388c6a68c4119f61c8c3ee839d092126867b083cd134238c24d1c2bf06a526861ce83cd1aa2311467d87230fba12463fb856f0a1a04047e6848d86c60e5c1bc43e7812e171432e845b07ce388c33389a71c4d0f9e04b83e71aa63d8462383d1195a171432e802d13450f9e1e88491079e116c04b8f610b8a19741e4839f0732199c661848d18e22fac6578cb1065e33ec27688370e3a1254090881f07f61d3c0bf840f07ce3bfc64e448d87a2124422d8f610b8a19741e4848d18160cbc67d87230e3a1f7440f875f0e9e08b40f889a100f1330e2e28667012e3d8432e821f012200b424689a31817116c62589a789da267a4d1c32f07a2124422d83c919f61c8c38e87dd103e1d7c3a7822d03e2) (ReplayFast.packedGroup 6 0xd8c1bb46b18c4e1ac2298c6290a6114d631485348a5b18a42964d398c523962297c6290a5d14ce31485328a170d9c285437586c60dd21bec36306f90de61b18378885b18ac216421b87c6086a686c6e71de92a6e30e8a9a99f70d8c72e47fd87f6125a3edc7fd0fb5072e00a81cb01dd117622f845c99d30eec7564cc78a0e006a104c209054d1ffe3ee87fe8b8b0d8c2e24cc587c63d2a661c3bb06c6103c1cb837699370d2c3ac4c358ca207523acc02f00620a9a0fec75903f9303e1ef845b09de1312605c38f003a0fb43da871d00a12ff61c983ec97ef158c10381d097e719b42404be38512175473b876c843700d410d807697af0afc0524bcd858202925c9c151054d117622e85ee97233f0c1e983d51c8d05665c8810102b12e4660680fb19891dce14487910ee52c0637f8fb50e011cfe40f873e948b291407f8105198929166ac80f71a05290e2b28fc08f9f3b443e74a3d947a301c5fb80f9186928f651e80f5020633a251ecd3901fa32fa38ec81f0e39269e1b283b8933f09ac73047d1925624dc35e89328f331f443fe8798900b201462b80ff17fd201607d81071a191fde0a0868e8feb195435747f38cda15c23f8ca43147a1af452247979d2e08b23c0c02d007d0b4e135832105a51d7e3af810101ee04145fe47618432397a3afc75f020e03fc5f9475f981e03ec663475d88ca10e4261430b873a0e6c336830a8e970cbc4e345618bca158429885b68e7b0164425472589c2120220ec26b05a50e26197822c812b159c2f7403380660e2404a83cb07920f5c64d83d31e0637fa1ccc4ef08b63e321c4c03307120e621cfc11703310e661e583d719050e2604a803307a60f2c1c48399073e05340a08d051eca03fc71e439f879200cc1e58095071201fc7b283d5073201d40078fab1f06390407f8d08873302541c4807f00660f541e983cb07920e7c1ce839b083a04840a681411c8e39146828f65073238f433685711e921fba20ec095071201fc01983d507960f2403c8219079201fc03c81f11eca0e741cd8e4b1c82077433685710fe21fd440f87fd0eba1f4424084cf1f5206721c4c09500660f4c1e58389083a04840a681411a0a0e6462780fb043e0e7c1cd80551f321c6a248c56303a5107604a83c91ef50f9e3c38760873307746d8438987960f546d941ff89d63e3204ac033012a07fa185cf7f0ae107fe1e58d86815320142ea409580660f4c1e5839d012a02a40ff8e3d1c8a356c33681dd0ae21fc440f875d07a60f2c1eb830b196907fe01981ff079636c20ffc0a9012a00cc1eb83cb073a0e6c0ee81ff065e0e241cc8cb30cda04142b887ef0fea20743fe873d0f021f4417f848304e20fec1f38111013602b21f3c3d7079604841cf839b18ca035c04980aa87330e241e58155073203dc0828d0287330e240aa812103ba0f2c1ce83e7073215c43f8881f0eba0c2e197830a87330cbc0ee83c9073e0e6c333866d1c86340c351839901b21cf440e875b06150e665e782cb0432158c1cc43e7865e07741ea83cb073e0e741cd8e411a1219b42b887ef0fea20743fe873d0f021f4406b82ff0906024c13883fb01550e2619781dd07aa0f5c1e583c9073a0e6c1c48f85160232cc65c866d0ae21fc43fa881f0ffa1d743c087d105f6120416584cf09c232ec35184c9076e35541ccc5b703ae068c0d08530871303cc07b81051ed2340a0ffc0330796346a054c09500660f4c1e5839f073a02a471e8c4f1e823912054c09500660f5c1e5839f073a02a45f68cb31e8232da054c03307960f5c04a8389065e0f541e481ff00660f2c04a83d707120f9c19783d5073a0e6c0ee83990242055408f841d0cda15c43f787f50fee20743fe87dd0e7a1e043e887231f4602a220ecbcd1792313420e8d02873300cc1e583d5012a0e641e482191ee90fd63f2874a87cf04040828c4c87330e7c1ce8e411e82314a1c4c39f073a35746ac8f411819025601983d3079636bc275809482b303dc5fd409580660f5c1e983cb043e05641ac809507860e2465a8c7308b60cbc1cc80f301ee126c24b8c650c22026c343865101dd0e661e983cb07ae32d422d83d519720f0c1e48563023a22341dc438993a60252185c3c9045a07c45e3409587ae0f2c1ce830b012a2fb465b8c731976077c3338f3919f50c2e1e983cb073a313c7248e4503be199c79c83e6812b0f541eb83cb0792116c1c4832f012a07fe5ea8bd918a2076c67d87230fba1d7c11681f11eea04840aa841d1a0d025619783d507ae0f2c1ce81dd073204840aa83f50cce15c43f787f10fea1fdc40e881f0ffa1f7439e875d0f021c8c67d8231045a2b645fd80f7034e0f541eb839f07360bec17f8263055a0c2c06b809503fd0fd662a8be317c21074685439983ba0cbc10f83d507960f241ce8f75099207c41cc86670ae21fc440f8f9e87330d6472785a919850e261ce8d5d1ac230340ee86670ae21fdc3ee8723071203cc07d8f9d19890e261cf805482b300cc1ea83d707a60f2c10f83c907122f545eb8e4517b232dc7258d5d08b620dc090815902aa341c20e8c5107860fd433c82d30731107607b832f073e0e6c0ed8cfb0e461c6c38e87dd103a207c3af873d0e9e08b411880d701b205ec0d3830b012a0ae40ffc2891d3e07fa1c4c03307120f4c1e58e2b1b5d0e6610c8f5c8713))) (q (q (ReplayFast.packedGroup 6 0x4d422c902500cd41ae22d83df077141a61e783eca0cf412c6fb506589a20fa2359c3290d6540fe27b903ea0c70094033504f821a413a806d00d1d5141861db8588a0bf043c82ec461092d416e1db8496a0b313b479c5057823a018a82ac46720a70444754505182060142827c14503313ce61ef8f389d57042c7554fbb8b1e16243268fbaa09b1c2438f425d86a20972825c7310f7941263b687b2a08f02341a650458246019a821c4df07d5410635184c6a07f1a0424a503d87d240ee3d187b6a0733c64028503787c2131281acf1900a540ce2298770a0631c9c3ad502f87b604b4035502d8e4e4052815c00f008940a62338162a04f0efc7a450258e621ec2811c61704f13e9e2b18fa6a03f194420e4f8f878a3e3a104c08103ce407a0abc20902ae01d2810c00f0155407e102806100ee0eac00881d0a03b14142f7456788ca159a80dc46508c6145a80cc4cb0edd405e3b9881aa02b00941eb8066a0273b2422341ff88b604740ff501183f201aa740c3dd1d01403e0fc8df70e561e8c64d43238cae0c8c356500d864203ba805c08b201307b4030455f8abe3d6228bc5150a2e17ba803c79f193540167a68fe30e621f522b3c5670771400e0f38062a0030efc7ffc08b1ffb079c0304ffb8836029a7fcc4eb0929054e1e0858882a305440a9881f0f013fde2a8856e9cf700b473d4ff588b63a2a104c075041201da7e0cfc100ad3fce460854512893fc622d8fef89d6125a104c32504113d3626a8f4c9cf7021473d4fed8226026c0774feb824a3fa622c80d69727054c5c947ad8f821eb27f3c3f30846100c77587c69d8b0ef47624f2188a6048c79080d69fcb1d443964fe387b604b4033442981363db21fcc42907f13f8601283d7024603d47efc0671cde01427eec5591cfd3f6e7e080509e1714347854fd98ac639fa7ebc4d308f93f4e1e28fd29fab01fc1a64fd383d6018a7e8cfbf1bed3f3e10081d09f9b0f6c09a806a9f97029430c80a69f931944169414d829a0f847bd421b81060f8c10d8f271ef53f1e041802d1e5f0f8c7974fc5882602ba27dc4fb09353f0e1ea852907053f0677e83709f7f1ca438e80529f77156c2f74fa387823e8a7dac0a51bf2029a7ccc55903b23e642c5860f17ee3eb60d1851e9f530e1c0f885250b61121e243858c9f4f08640eb47d98ee21f627d2c363077a0ee27d1c5890b1a3e7e34085c69f370f6c7cd4efb870e3bec6fb4f9d8aba07a40e849a7828201ea341c6830cf611744d385ee9cb3050472c4f9b826a019a7ccc1d90aba16227cbc3c501123e3e0f580608f0f0b240e345578f0e155a7c6c083005a052c0a38f87903e00fa7c2c67d0bdd3e0e1e086810b093dfe394871d00a93df638d80569eef1c0c380864b0d653dae19186570d65326e1ea8c9a9ed302a439a4f65874a0ec42c44f6383e208aa7adc74107453d6620484150bdd3d5e22980da9e9b114423f4e8795f60142235c31f083911a6071846908d63a1c0ea4f4b877a3d2620b8eac9e7f18443444f398d46130a79ac65905a502fe05d80bf00353cae39380669e431d0439680669e3b13e424d4f0b8cba15ca781c6650ae93bfe00780409deb02241a64ed183ce2fda73fc3df1cfd3b1620b83769d5b0e5c1bb4ea78cca15c274fc3a500bd3a6e0468e609cef1d6401f4e7183ce0172732c3bf00bd39860f38e9c9cbb0d445fe4e5982163aa272ac5b7098e0e2e292841f0715391e22980d89c7710ec0cf4e2b8ae237fe1d084809bfb042c7a1480d88ce20326fcc61904f1326e29483868f4b1ffc3d24bfd811e06725e2c345193517161dd85c497230ec40e8483980a60004034483783f237da416c13510122096003806690470054052459d8aa207e42ce481f83860714153481d87760de23cdc35f0f3515862f08560902f012477f470b803a1c2a407c3cb17f9025e1af8096901b0f7c7a6480b87be3efa404c04d1e150dbe1af836e86e70d7c1b9436d86be0db21b8c35f06e10b4613182d08847188c21148078c463992319c61d0c65109631184248d3b187c34e46998c3e1a6234dc61f0d350e2e1b0838a81bb013406e40d5809a035206dc04d01b5036602680d887070d841c1438786c20e1a06bc04d01ad01ae025806a84eb098413a406d809601b2033c04b00cd0e161b0838490030c0c72a40518092014202ac04900a9015e02480568fef042c3fb47fb8f562e423f2c3e317891eae1e58ec48f230f7c41b47578f221d5a39dc7910e751e1e40b87aa8e33205c38c4707902e1c1a3c2c7870f091d0e3c387428e631e1c3984771903e1dc2006c81f00191f263f287c88f831f943e047458fca1d123aac8010ea902a641280a88fdb20944114777904a1dda015c82d00551d1e41687468fbb1f7441c47838fba1e0a384c80f0e111fa640787e88f47203c3d1476d903a1db2382c81d0e091f5e40e87fa8f5f20743eb45d5901a17523d6c80b0ba91eae40385d48f5320242ea45578fda155a1d1c7ad07451dc63d583a28edf1ebc1d1476d8f520e8a144c77105111c663b782888e2b1db4144402b8e2a00aa383c71900550036383800c8e131c2400647058e0a00326fbc3d7009639c26f9c3631e411d9631487649467189c51947c58dc61f12372c6270dc935563148e9a8d57189c35546b38c4e1aca356c6270d590fe61b283f886ef) (ReplayFast.packedGroup 6 0x165425851b389a642828d1c1db2345050e08581431a760c5c0cd51b18c2e14628d7c1d917ed46b67ab8b0716b246bc8d683952362424438e87b523022cc28d8c103166146be1e8801d06be012c1338265004a0e3c382904d0f261ecc1b7847707d546b65ac83d1003a37f41fd8395218f431c1b74f5781fa424c7808f56a273010408591a1178a44e27abc26704c63d5a826c26704ca007482690909de33bc42d651ab89de125a89bc09b01de3aa419091371f0d46a626e83ee8ffb42cc3fe9090a34f0d7c40b51a582261a3a8d1c26304c2040419782f49ff3116c7fc51a1808200bc40f8046a01f0094807519fa2a23c648ac519d805a466e04180408f3714a43cd51998a5227628cbc529154d46560f3808b00b941961e6906482a715740a95183879a460a8c9c45109013ece1b28fb2a323077c04b518f823a3d0a8c6c36108a20f4c3b6518b89761aba755c4671d55462623f83cd0f733a343dc51878aba074208ac3c302293cd603d80e781ce3cd28c2c1d903a1460e26c83ea895f04b41ed84d508a212ba8c0c3d1208532c61af8cb0998b0e4c64d45b5805a021466245af8b6a0ec42d74d3b813603a265fc42b098928f665f81351a751d7e3af8a3ca2ff129413f467185d615ac338517d857a43da83bc0c102c93ae605982b51d7241da8bdc5ff04e5443e15f82798c2609e22fcc5f9221d45e619386b0a2ef1aec8bac63f0d3945ce0a4814f1f0d45c68258fcc9dc317cc77040d788a6035c78080548c8f191c34e516fa1863c6402a516d8a1a3f6a8b5c02100461c628b4c31b06ad3ea61eb8fa8a2cf015c17e8f899f121c828b2c85300353b9e16386df1dcd3eae0a0810d1f56017c00783a500e93a5e1188e9700a91a96352814f09911f7e304863a895f1f7c25751638366071a8b0d02b1ed9427e407909f0f65457e035903104593d7e7af822ca2bb1a448adc3310cd21b328acc10300a9423e10c908ea0cf419c4074def84560acc1164c3f9bde076c61f515783b6041c02a51558222017a8a9d0310455454626f83eea29f0ed42db513b866244ea0ffc3c303fd45360909120a29708642e15149811e011a8a3c025193545161d581d4a2871a9c2405141876a006a824d04907d108260f38208a27f00840938066a27b141429647df8fbe1cc40334f27805a07140e18f2700e544ee33482faa273050c0cb5137813e04fc0755135820a1f4a899c0990155035e07e80d6a2633a3c02a512f89a244b61e683eea2570f3c1e68e1ca0c30ea4830512984c60c343b95127879e0fba84fc3d7213d4496418869ca1c30e5486390e09f530094393879f1f5201a2104c08100c20e941045123865e08c2890c45301f2035a756c3bf1d59447e08284d508a22fca859c01d06dd427e3cf8727004a427c033841f216544761e083b70aee127288dc65d0ad944660ef80528ffb03cc3fe4cf98cba33e288bce7520fd3a1e2408e870fa944567808050a15742ac02a511388b640fe1e0903e880f0abc064427f816e201a067c4750bfa101a063c0cf04fe031a888c63f0d31443e1588632a21b18341618278a0bb0efc1bb4115822a41727d7c2511f5d442e07d882ca2130f541c25107802a02aa882c3f308051ee63dc83ea97c709040e845018a022f8a881c0f521213b5e76b8274a203092c1ac50ff85ae270287ec3d7213d43ee1ca83eca1f30f441f5437587760dd287bc5f70c6543d624486110d0943ce25d83290d6143c663f85111911439630e82bd01661c620b0c26904de058222ed0e508b943be2528fe6a1db267c2d950eb933e16da874c01d00a5439e10a8217054d43960ef90d4905b39b439383db1059438e38e87b507d94386288839506e1437e2dc906ca1bb41cc842819ca1b70e547ed50d98c5618942234fdb803a3f6a05ec0bd0035435e0f08d70a1ab35f4862c1db1b1911768628c248823104422e50d38e261752868c4a3100d433e78687e0a19b08940d38340a1970f44035406d804a0f5c03650c987a20fb2863cf1b07d943160ef81dd18313c1600e8f0506dd430e1e583eca1830edc1d790bf8c52189c2d650bd81f60152385c35f0e1542ee2888b4c9cd7104c24c48099cd6202285cc759008942de2a883cf0ed93cae795871a8adf0fc42b7838d0a1a0dea85ac1df0ae142ce09084c4a163209406b50af8e3a424a856c089008142ae747847e8ee311441e68770a1531c7c38e8ea50f6a0dbc1f583fb099e126224fc025070d126624c83a9093d429e07a81df00a9429638e8727212a0142851c01d20a1428634984b0a13f00941c2509d83d6426e2ae81d48f330dbc3cc847e86970d141a58fb50eb202647c350999e320fba84bc38f20853e1e0478f86a12b0004033509381fa424600e80509d3f3a7c5e3500b878a402a847c3e3178d163e13a8ec10195161e2c383ab0b1d14d62d28534a11b06bc0e347e78e761f9a845c0b5055e032439987351d5e3af421185cd04e5193e059816f01991936326864f07714226189869aa10f0e3c1f55085862e1072841c19306ad420631f869aa0ff17f415a907d85d209ca519c6d5064e16a45194edb8bee032476d8632a0f71aec184833ca0f3168c3585077860e0cf283ac0b3019141ce06f82d2a0e30c1c770c6c5056e18cc770833ca0df0f441f6904b00d141b62ac858a9f6311447d850258096)) (q (ReplayFast.packedGroup 6 0x15a409e816704ca2d1c17e82f5066219bc4108747021e03545834283871e430a06ac0db01aa116409d410f821e0a0a132c13d003a0d7c024826504ce00ac0ec80530e361c1400f879d078203cc4d08b4701f60a0c58d83cd21520e348cd479d8f3a4134558c1411ef60ebc72c479d8e9204f601581d9003a014c391878302791d265a181e900551c1e090869109610a0e2308f1c805700340158aec84bf015c7c482f4827b2d1c8d18b2080572d6409e802b0a1a097c3a4850d16e61c1c5c18395156104f6015825f003a04f4286825f05061d261ca801d06e21e7457d805303b62d1a141c50d16e62c9c08090da8057097c01582830e0e0f0400e8749168e076c02987230f062f44413c1db04c6098432e868105fa0bdc07d8331163d11ae0ea846b03a11d2612f802b05061d240878461028203ac00b83c10aba3a2c2c683e31f3d1c1e1338263003a2dcc3838b0b01f6014438d8e6d01aa036c090844f08b22e141f08f008e0f03442308b38850700ac12f801d050604f65be8d87027a2cd2141c46f04be003414282670ba60a0c2e7826304ca09842b4801d06be01245898b17161a076c02987230e361e0c736870523462c1483180db05ea0bf41cd83310cde302c3838826961b099c131801d00922c3483180510e3639b406d839b18162e3a58bc25f162600740898e91168e076c02987230e3a1e0c3da91a3167a0f341f6838f16612c4e1338263003a01245b98b270202014438d8e6d16262c2c06d839b18162dda589cb27003a014438e87b504f62e140aa91a484f71364896402b84be00ac13d8b7d1b0e2f2458b8f570cba2c4c5e18e5884f700ac3a4825f003a09ec5b08f5716562c340ed8b1700a619a438e8b1f0f6a16e48e38b1c965739641d483b70b1a197458b8b4684f700745b98b8317c2041c7558bc100a100ae12f827b00562df46c38b3521463e248d1402b84be09ec7ab8749001a00ac5c38b2b0e461e0c5c48b0d23462c125c4c74916561c743da912f06be1c843a8825f170e19742ae858d07522e240798b9b08ea0e5440b4b9b872a0fc25c4c09b1d2203ac59e8b9b0242137c89a4b2b803a014c02890a305e62caa5c3cb73164e19a48518b890e3a16e43da8b87079e454278dcf1b07e141365b08f57160d2f865858f5717052f462ae858c97870ea41db858c97831c745c28b958f6a44ba3a4c25f001a41842c3865d02a61d2413d802b16fa2c5c6c347498e923d5c59c8b171cb22c3258bc26304c2007458b4b399cb22c2a015c26304c2007413d802b164e2cac58bc1db020e459a3a4c26304c200745ca8b8303b6014c391878305fa03ec72c8b1684f700745ca8b83167204f60ed91a31f12014a015cf57050a09ec141828106be0124851810309be1c8438e904d0ea23a343da8481212e1144383802b0e921ccc09e80cb02f92efe84c8050976f0f8403d4b9d813603c25b6c3a5076216325a9c5d90bca147a581c62b01820a9a57ec2bf22d11a3e2ae8fad03a919ee307851e84bf00345768085005a097c1e08e7b07920ec45ac868f0a1a163433d8049040a074c03982d302822d1c5a98b210202302a57ac69313c11a3e00e8bc10a3b0074407838f0745097e006801d04be1a3c2dd85bf0a3a2bd45b68afd020e40e48da451d9eae00b40428e7b07920eb41d783e116062e745898be1176e2f4472c809b09a614a427f801b0a3a273a5cecf57003a46d41ca87b50e3a1e5402890a306de041c1fd8b0d1bfa2caa581c04917ba2e745e1810718151a3e8e5825f1eae473400e83690b6a39ec1d683b10b12162c286860f16061a3c016809b1f5a006a581cbdd173a2f0c1c78ab1820e3f6a12fc00d04be01245ca8b031562472401683c9075e2f245df8c0b01e603ec0808b17226e2ce28e6c3a51cf6472e0068aeca39339ec58151c7a36a2c4a8e2c08500ed44e60479138a343023c8d04f2781063c9a866c2b32199163e157858ea04b0f6c8124f2181f23c82234c3b708d119c62fd867090730f4441c4eb982da3ae206bc0fd01ad425e1e590969db70af476d5075855e41d2838c5f320e13d060248f408d4b13d435250bd83c242f286bc1df21ad470e0ef90c4a1070afc84151c1859242327d5c07f1f5545de1849176893f0f5c24f4647861e191a74fc07d1d3d0fe623183f8901b051440650578786415a8dfc3bf06f946f61d8858aa35b0e441b84bc1976e0e543a0c3a307d91c261c88c9a8d1f46e458943a39e360dc2006c3a316a6003400e835f0096099c132802507ae1c24826872b01e6019c090868f160d0e8e8d68b608733044c214400da35a00741af804b04ce098c5e080f301f62e540068b9b07b604d422c80dd0e821c8439683a30a9e014c7e681d903e2074400a8f6c801b46b45e080fb172a0f04079839900192f06133826321221c6c73680db089e0354090882d0e461e0c025835f209a009400691ad04c22e3c5df8bc1078213bc08c819b09360cac32e82f89e0313bc1318ff50992267c08c888a801b099c1319063001a048c8488f0101a900360068b34a0c703d407d8b2a801b0034133826321221c6c73680d502462cc2006c265003a012c1af8267004a00343d087090e561c143d9879307ae46b414285cf071e418c1b790f921de0e128ddc3d121c146e61ca83711e3641a28dbc55d0b1546d61ca90688b2b) (ReplayFast.packedGroup 6 0x4264029440d881a02740534a3595262a3c29f8a34a43f0ccc17d52038a4a3a52412c123104a44828b6d16d2406025c00e8d211b1a0404028871d0f6a43246d85203a2da487c04b801d1b1a36c40839202a43f025c90f81191b71487e04b808f16d62da46dc834b145d480e028871d240548761fd8dfd19b545b604b8c88934314341fd89a0a10f0f2c84345878782161c582916d0935486e07e882c986b30d4235521983d2162a8d5c45b023246aa583c01d020e2c1c7d8c6691f61485e0928c64a42b0edc24e5213849208fc0e8516d81e645b2908c09b241f042c052520d8246448278dcf1b06e142861ee8459026a42825e8c12d2029025e04b801d03c2361c90685b517a2363a906c1e1003a46ec63e520b863a16ca904caef1bee2d52107d10d0155082e105820ea40f02143c0407587c2055403a520581ea302a74ac5631d29083e10782a6a4071ed486451e79e32428a884c2071ee13ce62788f389627107c884479b9e1a1a72385c70b010e00b48f38073028e2c4c1d8879d0b6a48043cd80870f011e6e0df881f16e21e6c5ab520184d609b40eb51ff820e03ec6814cb18aa232c28f3c2050e15475e1ed876c8e17479c8eb870aa3fb004402051fb823239aa8f6c5510ad91c2e8f6870aa3f3189c2d751eda3da025a385c56906d243c43854b41968241a28fbc3a108f93e7e08c84131f3e39aa8fac66713bd47ce2158149098d47c61ca91d6a3df18943138700a3db07848f48d86a3d70f4438251e7803a46ec8f351e9803a46ea8f3c56906d243c41ca870b8e16078463e47fd8e3a1e543fe51e582061c928f1c0f5024a2d1a392c6650e4946b600e849509360fec07987f69487187c3108598812b075c5218094a3270f3c3824f63837e3d8a749c4d523251e6e288879a99c7007428891ac8f3700741c8879a964f338c5938d7682bf154474940998132057a735c4f91cd5478627c81190932066c88780aea23b104c88e428187a60a028efc0bb03ad445607a911523a147760f781d0a3b7077c8ecc51107221c2a8dec33703012c9e8de8b27003a446438f8ea519c614441b891d787223682820c4f12081115e2aa84570ed947560dc8532a3a7118407851d181ea3faa8decdb119c70e5467150cf8c1e148281ac69d219e139a74cce992231359e81a90c299c747446718083237a3f1c671cb2723a6338c6b38d749bcb00748704d67803a359a671c0491a62375c1e58c0b01e603d40818ce3085237928e9cb27232247466d38b27003a430c3da871d21aa014a8e7c26b04da3dc28e6c01d21aa472e02991c99e3243ea8e3c11701493cf679e8574a38b355c1f451bd86d2170c8d1c51106ba27528cdc62b0c4e131a8c7c51122cf07743368574a26f1ed4832512d89ba0fc288ec119014d436e33680ff0901418e3ca836ca0c3355c2ba504d86320d527f6c62508953e7e13c80ae9f13026400d4f73866235827abc12123493c962a883d50ed939e61ff83fd1cf11e1618e86b088171e1417f43f988160fe278ec7b51e49057e04d815e87f302741fc470787c608643f2870700f52f260268bc89e030cdc34986cc8f5b0fcc3d691049dfb07743368e918aa215c2747c1bf224539660ee866d1c5704147154e538786047424e4d67879643825e8c3cf21c12c9e5e88d67164d037600a809301b92c9e5938c1e97a32c9c6288e2300fa423c72585c30a522f443c04bc988a642da593cb271ace2f226b6c31b06a5027e04f801a9acf0da41ae851100fa275484785c297c309bc13480aa97932f245934bc18d462f025e4cda7211e2f225e8cd5513b12f262e1807d06d21e046aa89d906ba27542948f50978313c43804b27964e30925dcc099014d2e76016876085ef0cc433382f6871307741c44b27964e2e7460e83cb101e086487087b3184e00048034b9d964e144460e83cb101e43843da87b300021e543cf8385070e0db4384841f0a4a0fec61383e30ac616c42db85c90db61b842234b8f81320312072c077075a0ec41f0801b03ae01cc05dc0bb01c92e1e0928b869713130437e4b8781ee1f4a5c1c39507222ef23f9c1dd0fe52df615081c696570e5459540dd9ee603725b9c45316e52dde1ca839117711e163c287f896e703e423f4b618826463a5a3c33709b605fa5a1c04d08a645445a0d0b70f652cf63bb87149673026c08880a6850301341404b3588ce2e72593c395164d2cc688381d0964f0e345938c1e81cb0c84072815e96570e446204b27805a01f40204b21820a135488f87cf0fa5104624d841109312c7e080817e963b11847f64b1b89c22c5e199817e962700b48e24b0d8202041c6ac4b0b973a047a583ce8f00ad2c161d483b70b1526861e08587223a1632413cd3d020e359a3fbc0571dfa0dba3cec087041a052c0394749847e3c9a3a3c01d0e0b40d41f645d38976130422345cf89a213746b643a382063d3217ec3a523790a161d19182850311643b6426788a61144682415787c200b4042815681b3116409280d884cb157410281d2827b09bc13580ee821f347407e8cbc805713642718e52801b00340158aec81ab0e3c1f6402b8e922d6401581d9003a014c39187830f3a03545a386810cba098c13091a3104e0bdc19887f71681035601581d9003a014c133871b1cda1c8c3c1879d078211bc00682850ba60a042e7826304c2)))) (q (q (q (ReplayFast.packedGroup 6 0x5c41f74a6f8e521cbc393871d1e5a1ecc02a822d02ee0fba4e0c0e9043e27240ec8b1115722acc1e889c122be0cbc56349c19566048c8144583805a397a14cc01d1fb6014c07990a880df2d245918b11052e0a54145829904d601bc08080f7020a2adc58e8adc80df2d541e580e916460cbc136855d04d6075c0f8821f052a0a2c1a98b971622160c4e0809100de1e745378acb1ebe0352537cb97175e03a22c1cb5501d22c8c197826d0aba09ac0eb81f1165e087c14a828b06a62e5c2c0857d0b0629bc5d7c79700a929be58889c7126240dc1bc8a6f071e2b2a5cbc1d9165f09b4135909a96232b9c58880e9205a2cbc5d98ba107962e5c57b8baf004a019c5c5872f1e5a0e24136826b03e207e47b88bb4972f2cbc10f8295051600b403e8b971e6d40b6074821f164e2bbc0748b55071e0094136826b20de07c45f2c1f91ee22dba5cbc35317160cbc4254b19865e22324e4c297052a09b413581cf03aa158c10e49c184d609a44e089c305be2722588cae701d22c8c3ce8b190ac62d240168b6f162207e45774b1995ce03a45918b4904da09ac0eb81f10f3a00b4588cb69241240c41c44ae784da09ac84e4acf8742120a074cb4523ce2c8c90f8aef01d22d520b0ce6f212103a61e8816101d200947f0837500063c845a68cc316c526ce3da90a50f6503a60b08b55136600940748b0886eb0e3c8b640e987a203a407980550e361c7439387b500ce3f8c090837522a22f924d9c16116d217a60f08b4886eb09ac13791d282c30dd42f4816113662ad60128b5493670f44393806702422c24135826f01e20ea47ff49af882e41720b0c7b302c217a41ba89af022203a24d7cb191622425c8138b0e82c305842f4c37504d62ad48148b1d07a22b745748ace86eb0f441ba85e915ba40b44d6c3d115cd17a614a829901a2056c09183d10bd2177c136826b04d209bc045883f135e26b400d801f00ce1c9c3d991090d1a26cc5cb510987a24542574c72715cf1ecc8a849b385be26ca1bac16106e92b960f3905686eb0a5414c80d102b62b940918ae315ce0dd4567d015159d0dd639383750f66449a571c26d04d644221bac7270f661ca478a84e309b22ba4571879115ce2b3c2a89069071e0e341ba8acaa43f481c5a2502d8e4e39b44125029824209ac1378ab3156a04b4078846715c503a614a829904d609bc074902902793e86816871a975f09ac1378121024604b45878fa1175d2f96135826f16323e845f2520784da09ac0f4909aa40b07c47b8421184220f8c2ac85bb0b61479e0428b44a26f105c5f0511b88262f82861c07d00bd42de016879c82c304740b0503780723cda804ce691fed3fe60028009216d2d4628683fb06f50546082815086eb0eec2078ff916a20dd2803c6170bdd3fd672184d51c913fc65e487b29f1b2bec02a4f5b8cd20ccc3664cb19962057c00090070fdd3c9e32886889cf7068c9114b7188b23d6c06c4b6b8ee244da1b9c3730e3d2d5e2338155206d2d46286911a954f0f847fa49cb878a40222dac15516691216333921e82a319b4242408582a202142da8b70828f0e5c8ce408582a22d5c5538147010a05441c985290c520e5c4e54aa796be05420a3c151028e2d420a8c085005a1d1c0a847e9998636ea0a8c151028e16d46ce415182a200b479b83ad1cf51e761b18f3682a31e740a3802d010a054402083971b2509960f482648f6f03d4028871d0f6a09ea3cec02d010a1e740208781103e3c9c7c6823b171e10d40ce4151805a02140a88747872e01020a8c02d010a081403981511cf60f840a38041071a1fa43db8d9906c2366c2a88d170e8e33423dbc085005a081403981e90f6e09923f4c1471b291ede1908b6a82a302140a847499986368a2f0c4e307dd152e6618c20841b430c81d8c9a82af07846c14147841216d40a38c2702ae02143c08369041a0d742da8d55028e30945618abf183a1d242948511154d055e0a38c1f240e07140df85e1028e3fc45618abf183a300c0ab85290a22308c2a591830fd21eda7f8c20d028e30925c8c3950722388a5b5ce7b03d2099433d81a324462daa5b6c5e30a3d2ade55b8ab5054d19ee1028f9c84670d9c1d383b50b1619ec2c4420d9cf60da4016920703862db4106823296db0da40429207038a0ec4016807303d23e7413280150346488c190922516d7407c5b6474785021ecc8c145e1828e2caa119c3ad1e6e0714119823f17210dce7528372883b05545fa41478e8e00b40428781028e488404b8e7b040a0eb479b8b6b1e4d051e3a3802d0f3a0214102855d03d201cc90081d3028e050420e85e11f0d397627e8e5c9de717747794f8989f22a8a4d0c01d0e3a1e54028837106de03cc4d04b9387823fc25c8c3ad1eca0bf4307851f0bc6141c7c482a6964b479c84b4747a442025c1b4802d010a39ec10283c9074a0ec4039874703b22e440e980150342068c190803f038a488c5929225172601246d88da7240a336a912c1d301be3ed2592c20503b2074c1908097164a34845c9d01f0b192c969008b2517251d1e73d83b1040a00b40428073074a0f24910809706d2481c0e281c301ca068c9118747040a48046d88b5f03d209942c68b931f91488e28f86170c2a441a5c8ce7b040a2e42910c38d005a0214020402b89be00aa549c4e11c791e262f08788951f) (ReplayFast.packedGroup 6 0x179e260832901821abc2f3842ca4cf0c44059876aa4cb16c435640438062010a931c36306ce147a930c65b1f65497e18e86df06b549760128708a4971bdc2e45215956e02428a7c31b0632343a8a0d01d1b3541366bc904d184143be1218f9ca06b0e9c1da858c9bdb02dc8774a138c7e129c18a9034859f0c341674a0f894e0c548ba4a01912e006a4ffc88f003527f64fe8a01142527f650789fd0a6e27fa507c53f0a8a283a6b2c3ad229d343e0168072905720ac3234cf19a1e33c407b80ff1a3933c667881051979343e6678d1501f233c2664cd0f1b1a041407f8cc89a1f36346b280f71a1d33c668e8cd701ee3622660cded1982350c07b8cf09bdb37b467280f91a69330608280ff19812e661d283a9099120164028d8a840308040d0914103ad290607c8c5e947f0eac90a415982b2361a13fc4ad04fd28d65208a350a7a152451f4b3b86c62aa62bc8518948328d4554854114810396072898e942f150c5544a01942e14ec5004b2d8032075a072c545119900d60d0803501c92b7e0f0866d0ae52b265968abb15be04145644b2d965a2e640808b3a965b040c0838b2c987f15447a04c31987e07740ef8c30836306c49254325835e01c4192525b8726203c81d90fca4b303f491c5201872e011a5e6c0471dfe2f3490052578ac63962662c025198948ce91991e0a4ab1a048fd522b804a0e4c9158cc49f7f00747df8fe2935b0f4409180670e4e26b2929c07d00c149460969010a49f3aec2d74793a49e360a3b7c76f20921db426587930ada11d41b6524f9b0e493c04b8c18a49f0e4c1ca8deaa49b081c248524b835a006a329c6530d5549261e0845b0d02444c24d83fb01e6469a923c4170899491600e81071f8140261c780969d130f8c744481f8d0212620e2d00900a9070e8a481c5038649140a7814916063fb440f5245811e466c0ce8bc50081416e1d5905aa48715740e946598cb211aa2f5c5eb0bca11b2920c369247f48fc6904a3d947a31b291fc5111a2d48f60f59056a4770f444129180a4730f2c91bc049181548d680a904b210d46ae20991aaa467000487047b7803a1eda918c79f1ff23312809c0252451103658e8413023213e45dc840d085a404a917c31b06a948b60418a2ea45740ec8645031858209e2816c1af20590d0e13482c1054d0cfe1a1827d067d2abe36d909a955740c45558aaf14f948a68c1904b1fc547867f1904b04f515961dd8564a15713f485550318d2240c227dc3c109f532c61c88cb084670d8c119428186c20a02806c41323c135b60c28d6c8b9f137c2e7459d87ba1672599c2c71665181604d900c84eb181413a4b8f805e2e3a913c0830f012cde0378b369cab0f7c72a52258ca60ee2911c39122d92ba61e58ae9106d48863938b96a43f105c6fe4e7181360444233812101d5023604681171ce1483e2528d8a9df7009435183df0b6616b40f885251df548261ed804b0e4e1db40048fe2a4033bfc7da50ab869e067a792c3611e4915be85587230e3a0fec26587b50add479e1ca8d86a3cb00741c78d66a3a7044402e48258f6a20943d951cf878a3d228e3c1eb0b192c163408b0509f546fe0408b26a37b1c743da91b480f30f8c03c50198aa240647fb4f179e2e20da8afc5ad1de21fd28a9c3371b2142d62a890b4a2130ec42c250d5a1aa1e4a03ccf2f0ac608640088013077201e40738f70a0230f7480850d58f3e1c22854c3d121c2000483750a58cca19b46c847a5a28e1e9484ec5290aa20f542cd509b8b520c9c3565097a1ae4352826c1df1b7140de18f81d4a0632aac5579030864b0c9410e4aaf8d7e2aba818c6b714f52abe3628aaea05b0c945814a758d7229d2814c23b058a41321b9c01d06e6015a80ec1df1ae53fee2888c249fdf454c0344fd5847e42323eac4610226125a1d1c3a3020640143ea800115f641427d3c09b02263fea27dc68109f53d7e81185849cd710b42234a2f945e046458e910f1cd5399628691be881f116c2078fee88cb0de41bb861508c939661ef85b70b621a8c2e44dff83f208b2076cb0b01d92f965a98584904b1cfc393882480eb00b403a4565883646aa232c5650a35118e2318465076e0f7c35185b921be16242d6867d20392ede26f91510f6a3e4478a8e58976b077c8ac87230e42132c7468ea7074247925d9c02d176d14260db85090a612e5e09190148ae70154391872109963a346ff857296d3045c5a4c0891cc92cce3798ef684eb0abc13a455b9ae6076c6c1450b8ab6142a25cc363077641aa25ac4b9096a0ee2597c3c10d02437a591c0fd00a12c2627091bc8f3b01bc5d341cf87262d52078caef00de205c385826d04d609bc1e890c90f6a1ecc38e8727169a1e74837806703e2048490081cf076e07640788055169203ec584479d803e1e7258ec1191f892c46134826f241d205e89b881716992bae134826f01492b761ef8fb6959709a413791c6958f0f147ea4ab98ab20f04835481796d22b9c5f083fb04de09a405280f306be2ddc40b8abe956f021459349c180aa03cc052407f80fe0efc1a640e983e2473a037c0e9043e01bc4e08b27216e2d32559c26d04d63e9a4e0caef138207c4074826d04d62f924e0c9c115d6419c5994a6f8f6a1ecc38e872710712706074821f139207644e08aef07a229bc41c806b0e461c7479687b5045a)) (q (ReplayFast.packedGroup 6 0x134c74344438c4a110a538cd9103b63602536c367198d29ae0dd853094c3417467d83fb0a1a3cf42414a4383be290c0fc80011d3128de78a8f9109ba19948fb8ea6944315f4373868a9413192c30386d30d0d27b62518f0d1d5e45d414390d092970b141298f108c8b191474849498ca21a32419c6090a3120a6146828b05260a447c347d991ee1b1447a47bf8be63b8431982871db9027e017809e8f6302cc183876a880b0fcc3ce87bf08091d8e2f986c30c6519d62018ab50de62a52178c2af0bfe0bc47634673834e1daa2edc6eb1569100e3068a6b0c162a0c3038a970bb218d431b89ed0bb629c420182df05e229b4504831720e60d5c5108167230220ca2edc60d14d627b4157860b150618d41308609151a181c54b8eb905d241fc3b187670e263abc3e087b1086e2a2c23a86c70ce5100e51b8a610c1a29ac1308609151a2a5c2fe89ed055e09cc3b187670e263abc38887c11052176c3d88437151611d406784030a2219d23d8c9ed0bfa0fec4a4894b150a111431183f3016a201c2129105099e140c1e984510fb212c22edc60d14d60abc13085db0caa1ec45488a8b086e2a143119267034a14c275ccec914d646040b691891506182c21e843315162a142528f27152e0ba43638eb89e4f422c17382d5141229b42498f26a3133b244198a6aa30302cc4f64a37858e2ad42ed8609230228dc11d908ca3032a3429d8a950a6a2a428b5c48f22d545c60c38071012145ae3768ee2a28b016404845238926148a892c0b5106543ae06f8fc8a1c713f476450bb8de23b2285bc2c5048e0d5284cc2c5048e0d4a599c60916653d9e1cb80449ebb438c02a48238c162ad2356c62305121f24213413981a604e22d0c0d30b41195631081ab24cd169e0d392668b4302cc09c405b84ae0c7437185a11e0e44040c48f670b8e19542d485a700b63d722d0c257063a1b8c7728f07220206247b3909b0d5a168441181d68aff095c37185c880b7016c2bf8f949ecf195c75d899f0d5a3d9c23380171e4615fc2e441b98b5a06e42d95095877a0dda7f6c5090a620d9c00d4e9787a220941f74a4f865e040474b4a4b9496293a781c62b1fd9270626e89c11e0541f68b8912ea0eb19748db4a8f87a22a3a829c1212019413e54f8aa10d8a29ca7f7d0992231297639385510eda00247404a5b8f6a07644d04a598b7641b2526c291051a058a525ca59149a1adc5254a598d7e1aec52c4a4f94ba293c3628a5a9faf0d8c1ae4fb7862e0c640eb4f838cee19f47d94f25874215b2787c4510cca3f5a5b7c1eb0aba0f8c10c918703a6004400c807b01ce2dba73ece7d03a104e61868f0f02720fd61fa877a9e3b0c6c0b14641860a3b82281c5fb0c82140c2ea4ec187a2019c8259180821b022c6c38ae51b123ff41d483bf1b06021463e810d1a2a0e541e8918124761ed43d98ccf0f2a1c9c59c905307f6048484a836e821b361c0428c7d07a2012c7fe83bf1b060f146c683ab074a2b946c491f10a223b042a88d8f232a079c7688207249a0434761c50921d53b061af8ec11b1613cc3b78453209e333a3b7c35f0edd3b062688451209139961cb81c389e6070a6abc4d108a246225bfc1df1fee1fbc3fc872715f63a04000911896f31c7478e420d872608325bbc1111fa52dd680a904b101d2dbe2ae83c507712d8e36f86ac96b7190c1674b55905a1f325a2c1db1a2913b6276924896030f6c0fc86930b3d2bfe52383e895f307ac8c34af7872a4642579c50d1f052bbe1e281eb24a52b8e1ef85b91f6d284e02591d68ed309841838e75156517de23a816f0d72284a13fc5f704fe1da43194ad7856e17dc0b690751d8209ca55ac2c71ded2ace2ff907c954b0fcc202483384ea3b0420345d1836201122e5c6070b023ef428c44038b961744201481d816a033236cc4ad062a09fc8ba87c91065030e36c8354817b030c05e47b1816605bc203479d816a032a385c0b507e6109476180ca8ce717f413987670e261f0441484030ba219ca2f6c6531dde162a2f4c3cf235114861fd8e648a37147c2c2426d8aa20f743d841cf968a09b4135851b03ce073a28dcb45240e146c0428521154a2b5a290cb7722d9146e89b88170ad22d143ce808f01d217b42ef852121762752238c3fb1be509be3518b0081e3063c53d40e981d22acc5ad40e981d203c440b41cfa28a3ffa078c5e9157d03a60e7808516b603a40e7851b0e16205c55f804901e20e3413787230e361c7426587b51fee3a44893850d103a2d8c2388f2516a91c2e28d881700de073c3858b4c954b205c037870b8e162afa28dc0e9102e15a42f685df0a36355c40b90bb1fee1fbc3cf8ab5198a2d52074c0e916dd1fc651687f10d761b143638aa4956b2bdc6588af8948707e41ee8fee8c8b0f3c2a887ef0fae290c3fc83e70e4e07e42ce8e8100d608b46f783091ff212ac8b586452249073e07488170ad2170a074c0e924d62dd457140e9839e2bbc074808900de2d6a074caf3071a03a455a906f16b52bce10f82970516071c0234aef839e2acc57f926b216d2ace565806e839f2acc5778b5b157e2bcc0e790c895e709b4135920514dd2b8e571826d04d62dfc5798b79240a419a935c569102d2dd60428b74a4d314f44bf50b7956e42dc5d34d57872e33ea5bacab7216e2dd24e0cd5707dd09be134826f1381) (ReplayFast.packedGroup 6 0x245c2d08874a5170d9c29a5287a50a26643608976a50b1b1c35d8978a5071b1c36489948c6f18dc4ca86c912ed4a064cb86bb132949fe60586370d8a1aec8798996a4ef49946e283371a69499619883331a4d35960c8885e8dcb1b0c49546378d8a1b1c4ba462f90fa1b14436458180ee062403d4403862e075a156c6e506ce0ab42c084030c5e15f42d286371aca15142a18fd592821d9446045a586ce0d8c4c488e50a5a1d942d288cf11ea08846b94d658b0218bc2be82ad0dca0d9c31b85451aca3f54901c5a30a593f561d38363119623842ad803d00c135966058ffd0d7e3adc90188cb1faa35942e34fd5858a3f52901c3670a623a8e1478ea29ffb0d9c4c6876511a53ade1b38ffd125d18de2bc8c0b06ce25ec29685310b460a3c14d898306aa1afc496462f8806160415686e518160d9c31b81bf0c5e14b429885a31d6e480c2a289810d6e260a901c29b051e302c0098995132e1aec35c893312ea0d6c0ca803e9dbf151c2a4897e9d6f0ed400c8367055a160420186370c5e14b42d2857b03a118be6058989131618c431785490d8625044b7843b086a21e44aa840512c518de2018581055a1b9460586371312474c4c588cb0d6e1b0c162898d12de3c440ca88568c6f0d9c31b852c96670d9c4bd8765119118de1b387650b46233c46886b711a5100e2c086e518160d9c31b852d0eca14c429a85a31d960a3c14d8eb71dee100c1aa8935117e24b449b85470d722494220892a8807302c1b18b33080623dc1128d728807302c36386bb12f2260c220854708052cce46886bb11a518de7648581055a0d8c48286370afa181c47085db24ee24ba31bcec9055a302c00b898b1666263435c863696670ab44c58581076a0e9c76f892f1666163402d88569dbf3b2460580170d8e18de4b7843d0155160615686e506ce261c3b28531051e0a6c76f80e525020d5449842ad855a160431b9283055a160431b8fbb0a4a1b944be898f12620b1493f8c0b076a0d8c1d689910d6e2d4c0e38993053606bc9324fbba406263a31bcedf058e24c22c0c2ad18164a1c31285df1dbe4a1431b8fbb251225f446685810a8226444a186c7088225ca944c53b11994a1e1569281250714dc4c752818656302c9409282a50b0b2476f5283a1a249fc4bf52818656302c31690d112fa49fe2c08232a4fb189c3258fb2a4f324cc29b892c95670aac55947c5a0521f146b242ad855a49b493c9249007a2154934c53710bd49269249269127d492629c9248a4f349e4156527b927214e44a952798c7649ce3059274855b49b4939857d24f214ec29f8541130225fc49f8ec9087e240c4a982ad0bfe10e44b0840510ed49e646485390a6e2304467843f24eb005c1075273a4da1b941b1903524e649d44648537119e3b2475b88bd058e22fc93bc2e51b0549d61b1853b0a7e25fc75b82c7125a089c6b9527391be14ec45d526f8a7e15044a2455b8ab6306a936c36306ce147c30a8617246f005c05547d98fb2239a877c3631b9e14a46e346e5803248dc9379273246e49b42bc857b06ce1b942968c0b24e243bc8eb920524ea14fc93b51d7a3ae234293bc99505d624ca82ed05d108143be00c90eea4eb0d8c6f585291be149ce91b926d0af20d9c372852d003249cc7ce527186ce0d8c938527398160d9c1b1824323a649c6304851ea4df08fc7ce526d876a0e9c93681e90b1949b691b83b5003215f40e88245047e499e009803ea49314dc4a2523783d208ca903c98f130e480e29f88cc8dcb1b941d683b50b7642fc1d3836706c6177c76f828f0c6e14c47d985ad0c96146a7ddc3a706ce0d8c1b2851f1f753b7e1da83a71d6e3bdc30485848bbf0a2c2ef8ef68dcb0eb42dd9203043e073c1d683b50b7642fc605836706c6261c3b2853101ca0a3c14d81b912fa3b7c84590d116a61b9427983569dbf0ed41d38367075a1a0c3258edea3a7474c4c5520591ca238429f88baa3ef14fc4a051d7917e1b1446751d393121b144975189924a25143628946a303264c4c786bf126143464c8898f0d8a24c2845c97313221b0c4c74edd92021b044864ec7876a00640f481d49997264c35d8990982b04b47ef4c0b9b563b7461483631b3e30546c881010092302c6da4c159b223b747638c15211603ec6658107073235a2845cedd1d8e30540248db506c6352c605c3cb1815417629f885e82df05bc4578179114d40863b285b09ffb1d9445f4f878a8a24ca76ecedd1b693c9e29d89409dbb3c9c6c0808b1db9235646a88d905ba23f246ac2d705aa23520b7c16f02da24aa76ecedd1e4f3b1c6928f271f0e087c2e48fd31b560f2c06a87b30f3e1ed43ca8ec7043e0d646c8832f071e212c1da83a700b223647fe89350b1a0bbc28688fd0e820db476480010bfa24cc4368cc707093ff64258059076a00640888c349f0f3b1c692821f1d8e36441ac832f12613cf61c783d7003a431a795c3d7246d3c9e1b18d9e9dd309245fb4edd9b020e9c7fe4ec79d8e0e9c77a8c289d8f0d8c6cf8db5072a36ac00e8049002e0f2c8638c0b07f63ae607980a680a700740ed8f2b00a53a9e446890f05c624d274cc08b23a5331e05a82bd1dd218ca232c3ab08c92a5e27387e78fce031a54ac3d3004a04b403387d39fca1f4a548c837209641a2546d02100892a0e2288a82950b06e475f85ac9507))) (q (q (ReplayFast.packedGroup 6 0x434431b8a0917c6474c3108419085e3ad443e8967123e0ad40b980b504c60c0c06487330eea1dac5ad81ab116e1f642d4927e89131c643bc8eb2855b0ca48c5424d92fa0dac4ab4239a50e24dc49a86b9125505a63018930815b02b476487c28213177c93e40d393221b1c4b940ad847209341568c0b06c6122405690d1132a366c39e840112fe15ac4728ed510bd02b60848239015a122448f8169002e03cc1d980ef18160d8c24586d7116e034c587927d0c261cf2244c4890212302c3628169047203cc12682ad21a22f8c8e9853713021004201410982d208e407980ad049a0ab4605836706c624cc2c790d1126a3a9c6cd8be30cbe199436191d312560424453832909761abc2ec851924f1163e1268489126505a63e18c0b049a05a449989370d6e248449a4169981628240b4848992421f0a0b4cc0b14120ab4244868a815b08e4079824d055a302c00b80ad0dca163c0b48a088b1f302c12680ad0dca08e407982ad002e24cc49b86b7126a05a6328858f02d11b9638987d0815b0934605836706ca3ad43a280ad0c6e24cc3728934815b08e407982ad002e163c30880ac8e8b08e40798ad7133d05a687a80ac8213243c06982cf0ef61d14084816910d92b5e1d9801701de2ad40754a09a5021b1435f899892430ab411c824d18161a2c134861324fa005c0798921126e1af4905892a924309a4309927d002e03cc90587129113189c32580e91f651f0e11c873d81e6100a244cc0b04720934499848b09121a16079861b802e029a2c7c6130ca21a1a245c0f3002e1c4c4ba86270c9628240748fb30c22184c056440186ce0d8c8d842398802443420082390b1e1a1412682ad18160ed400c848b0d8a1afc30d90d111122b5c4cc461b8c36302a245c4010472163c34282ad1816122c30dc48f0c263b64389448b98160ab41b1824d21a208e431b8685076a006442f8191113e49dc12281d088030ab4605836308021f0c6cd848b132a199c6c1448b88021cf428687c30d0a163c60582390c6e122c30d836706ca1b1435f890b13323ad449082d524052ace4b98a098d92263a3e1cc0b04721004342858f091e124c39e87c30d92242438983a706c6360c19982d51a2e247c82f899e8f8725d43e188838a8a231a3e1c3670eca14dc4b747138e2625e435f89748e271b2436089968c07264c360897288031004342858f091e08e41568c0b06c62d34303862506c63ecc50486511dba360c16a89170d82248a200c73d0a1a2acc4858ee92522180c11c82ab0b1e11bc3428c0b06ce0d94789848b12b6220c665843712d20fcc20087c30e2649cc75a892105aa09ca789c3b3074e3c4c24a4ee98b1e0ecc1d3843f08821252559c73d0472163c3428c0b07660e9c5598ee91f0e4a1424a853b0a8e2f8c21f89409f0f0ab41b18d9b0e7a15ac34284411f0e236c44f884c9f0f151c39e4ee98bf61b1c2378ee895671cf42fd823918161b1c2c7846f0d0a2acc774c90712e610dc245896512ae0fcc20087c30e2641fc43d4ab38e7a17ec11c8c0b0d8e163c2378685110622f4463848b086e230c46283f308021f0c3898ab291070ab400c85c91dd2170239ec2390b1e1a141568c0b002e1cf4441883313021b1c4b6848b0155220e1b1835d13021b144bf473d86ce0d8c247873d219e25b4364897e8e7b20cc4b686c11412260a11cc2ad06c60d74126836711064a0c49a8239117e1d946869279125d08e6126892d049a3e1c1b1824d250624d4342858f091e24ac9498d8311060ab41da80190c0e1a1c328890f11aa075c11c873d03dd4a4e12682ad1816184c88686871266192c35e8936a5070ab41b18d9b1816199c901c3631b05220e12689308b1f163c1269203110624d22c7d2030b1d49961bf8986a4070ab460583631143366c3328d968b1f220c2c786851816265435f8999049a43441da801911422b5e0e883b50032426c32b81d49143302c12690d1055a218444fc059049e07ba444d28312ee4344444889f03222182444c337066622246b8489f86c634d49328889849e21822c7c883221a242c15688331302180c43f9275086625a405a858e90670d9c1b1883291070ab43454685849a0ab4605888d1106222444e8ad70d8e1b0444f88a10c0e192c3424ad79112227444a888b802e10f405348899106093444682ad18161b14345889e910709344468c0b0766005c9019293113a1b2435f88951142226c24486270dae192c074889101d6220c7d9899f0c26222c44482d515ae2192949c24d111a480c1568c0b252622543608a0911414a4e126888d2406005c905c489014d480e60583b3074e126c44f849d0d8a10f444e505d931e264c35b89909f5f1af44c74319876a0eb418c920a9d4700645fb4dcd8222044c1ab9169062e2c2a6e2c3a700be092c0314ab589763aea201c017014909362018ab5048709341da8019048607425f1c36724052ad615685c90805238e82e8856880721741b388e304963a8c29882ad17c6261c1da8019156a40a42018fae956b4a247dd897d0c122ad25f1c24b0b91238e15688e304ae1722471c3b500322f8c15683a706c63c1c4718063186230ac6e681e11b894a4646889470a8e2602072c0e512f94a3e1b3828f058a14c4903528da51a4a3c4bc86b712ed4a3e35e86c313314a364ca89970d7225d22d0c8af112a) (ReplayFast.packedGroup 6 0x2cb409cc0d30486264c00c801306462fdc1258247007d016e60582390d86034c064805b126e24ac09c84f31d7504e660582390d86032402d892b0272062c42541398192016c60582390d8624ac0b381390322212a09cc0c9114e243c321888d1d4e0b3c3bc886d061a098c06980c9126e302c86880b30276439202dcc0b04721b0c0b380d3076600640098017055e03cc09c928d2116459418e805b0312237445780eb10ea0bcc4cf891704c6190c1868b5b0b421de425090e50f0a41e42d4896f035623b209ccc0b0d860abc07981670766005c0c6819501d620fc431883b0272267c424413981660c7442e82630c860b8c18682cf02721de425090e50f0a41e42d4885703562112157c2af0326065441e42af8032004c00b8895031e459211cc0d3019224cc4cb831d04720afc1aa80c91266302c1578307211508e643e80d3132e08e405980b5116e179c4b34239819224cc484816710be063c178889c81a70324605869101a64a3482e82390d6e24cc1668307832a217a166cc0b0d6e0d64157c25710bd0ab615f831706ad09361da83b3053e0c5c9304239819224d460580d30d224174946824d04720ab2126c24d1316034c4ca853f11a10ab606489351816034c348905d058a094c0e3424d81a6032449a8c0b0d22417494683670a6208e6430829b051e095c0ca835a81a71a4460580d304720ab4126843d04d20b32126cc0b04720ab421e8957015a241c21b844112ca250c43d824d055e3b2c4c3837f0e150ab64c886b912e508e600b823904eb10fc76480aa847349c411c82ad128d08e693880e901a61a4460586b9047225b421e82cd087a48da11cc63f18161ae430f80ad0bf609d4220843f10ea10e4764895112be08e4480427598161ae40698275060e0ce44118950867310f41b3854711861d9429c8954860f24f421e893884eb18fc60586b90c3e02b41b5827512790b3631283b50766005c3068fb30cb60c5c84180a684eb02b41b585fb1d9210dc43788ff127608e61f982610a1e434c13a40d38d2203240568c0b047210f44939271088224b41b58924819302b4605832b01921a4435d82391412110421e9271128e256c1b5898081930324069899518160cac1669189060e15248eb4327a1a206a40d391d325161f62183c995181646241b38765060b14f48e942cd8192034c4ca8c0b065643444cc8be323a614fc8eb803d10c1034e93880c9015a302c4c082cd060a034a166c0c9130202b41668977060b11044a3836b087a256a166c0c913322f8c4c586211d92242c13082ab055a251c166863b087217644b4887f155e02d40bc88f7080e0c140d58e72859b260429d88d0855b2604056838d06d6256c305863b2521032660586c701920b341568307250e034c84d85d90c7615aa183c2ad01920b34056843d24e20ce4220928b0c5e10dc19385a9213643cc35885d90c7a195c250863b0916177c183854111862554438894f0a02244a2a0c36b119225ec43b89611232140615981a9016a0dfc13186ac8917230449c893f10de24ec4888941056606a42fe80b50c460fcc13183030a010ce693880ad049a163a156c0c9059a02b419c848b087a0ab42a0844124e218ba2a0c0ad21e6110493885411286230449f85a31e4d150612685a30c6e0dac464854112f518de93d8954855b02b43ef84410c5e0ab42ec863a8c5f25344c1836b12b9122e60586c706ce4a1c47685e7060a257c311848b1d9218ec3b289010c1625bc13082ab12a206ac43a80b5222d122e60580d30ad64a1a19cc0c9059a302c3638339250e034c47688af091615ae2b5927112d915ae4638be30a7625ba245c30518161b1c1b38ec90c761d94480860b12de098415589510c4206ac31b88748673032416680ad06ce0ce4220848b03b249c481a843d0c5e3b243b286550ad62e4447488a9128223fc437862103560aac05987688cab254c47788b112f6240c43b83050c4206ac13082ab0c6f41fc0598e748c5f032431782cc86730b34605836706ca332c47988b5087a10dc182895712ca188c31b897d0fbe18244668eb50566069c112887b123a05b413182db0f620ce231bc0ad06d6163e22089428917032416680ad0032004c00b84410916221c447863714020dac21e889089170324166844100260eb403d80ad0b1e10f4245862f0fbe1954427836b10a9195677c825500b240d42e4448b91b6122c42646378af620ca317c4410c07004c02245df91620dac455458f81920b34220801303220102297c2b506ce1ec432a81a710ae1d94420448986ce3f52166cc0b0d8a0cac00983ad113a434431b8a0909120b3448f8657213601ec1fa88e51aca217c245c24f22890fd61da801923090b36605832b0c5e0b6c32182630656302c36286371412163c24488b7060e434415a816d0166122c38c813b8276168c2d491d303561f6209dc1a5181643441b3852f23a606ac0d487d923ae0c9c8bc823f09420874032813b07ea0b322c7cc0b21a20d9c310862323a6259c2d1852f096e0a6c358448b98161b1424488b705b60c1c3bc8eb08913302c504863706564344194927f097641e42d491d30fb20ca425d8c0b0d8a2ad448f927f0b52297c2f390791536259c60586c503560b6c131887d056a02d424440c981e6005c0648ec90149032634282ed18161b14195836706ca)) (q (ReplayFast.packedGroup 6 0x191e36388528697302c1a5831b10ba1b9c42f434b8562030c18d862d0dae302c1a58b3724fa1c04389864711ba15f40f7464785621b5c605834b166e0c6c38988430caa047c06882b10dae302c1a58b37018618b418d927d0e021a141d9857d12921a34585863d0c8e1ddc424830305a1191e15b882f102643dc323892306121a7425084a301822452323c78b105e0c0c19e82d50e7a08ec323473d921a028c4ae4685863649f460580c3076624dc08f80d10e2623642be89490d1a2c2c487863d061e0b443bb882f0c8e128406086848e271c4c5948c051ae23e0c0f08d308e272d1455d8c071f061c2e0ee8d208daf18b4061831b0dca1c2c93e86c90dad0d2e061834a85630c6c30382b110be214c60580c30d92212a158c2b10636184c42342b18636181c42f86b50be20ac232ac0171f961c4c061834b033e2cdc18d83b3075a49f4429883d10c6195411d8f53167d19561b383650caa17ba389c853002e029c605831b0c221b1a387c0c310951c2e061831b0dca49f407489728daf03a449846c78186212c18d86c110ba222443146c38d92217a35dc019002e004c8b2831b07660d9c1b283ad24fa17bc4318f530476362a35bcb2718751a1649484a3126d17ee2fd88d28ceb005c5eb465f85260a7c1a946558766005c328867901de1d7a31bd10f014918be7d789728bb7181c93e458fa21e100a18cc3670ad614b2129c60710bd030e06181bf24cd063605692710882063211dc5db0b1d030e42080c310ba0c6c12986ef0b8d030e420831b06ce030c3b286ef0f89030e420856b063208ec16280c3063508ee1da8367075a094c11d90208b2f264c2cb89868bf717ec25388a285470a8c14b8f8286370c6c933460d92fe14fc4bd45ff918e14ec4b645fb8942128c06088c48bc323dc945898a8bbf233c29b88c88bb7128425180c110a117361da83a71ebd168e00e8fc08b43260448182e91259163e253883e8ad70ed400983ad002e06e47f685ac8a830d9c1b28269200d140631286270df512ee4c78965198e21ea25bc98f130e14dc4be448b86ce14c2231cb271c25115e1b38d388637217418d8860884702d4399873b1d5e206c21185cd07b10ac61588ed70bf103061b280c1085905161d983ad028a1322213c36706c617c42f985fb0a3225fa1ecc2bd0c650ce615e82b512650c6e02d86b50032004c00b83390d220c6c1ec842702ce13f437e843f087245944278851094611d410987e109cd109e1ec831b06721a4402d83b3074e006400983ad002e109c37e9165069610fc21c8495109e214426184750946358a213c3d91076016c35a86f1086a217c42884078be6331a1ecc01300810dae70583931c290c969248b331282150c4c4431b80b61bdc37982c5067218fc35a83670eca03a419280190026005c42b885f22ca20ec15e876310222064786871105c60d6c41f8845063640b4428881d02ce0d4a1adc59721110ce602d833900b60d6c43186e106970064009801706950d6e431805b0db61b8400c8013002e217c425916510760adc3b1881906af1c44063434b909645940bc883a86731b8c431432781920d94060842d09e22e22064c0c900b624d2069c05b01a62662192d26710ba0c8e1da801924250c3631683670b7a14b44714307894a25aa182caeb0695084e35c89ec806b084c01a42f3872e491a178c539142d0b8e35c8a0e85bf061457e42c7858e497a167c23d06490b3630385da80b7197402d42af87ae3bea144c04d16e109ce1d48462849b0f045824247879e1782121c3d908ad08e60828b1a82772c4489c413986ce1d9202dc13b0272016c0098243129608e41ac4243827604e402d80d306b2095c431423984ae00fa09dc0d3132604e402d831d06ae04ec9478138846b0ed400c8201849607420c6c855109a0dac427413b8276016c09c82c701a606344c9413b8272016c0698017027608041388235031619d211ac2c71e22252c12b9266840304e4163820101a63b2448642018272016c0c6c31d06ad04ee8f880ac8273034c0648937027224c49388be3125a24bc29c80c9027204ec00b8925031710fc0554139819224cc605805b01a624dc09d88fd0bfe434415886c31256062c75d890f05be063409c9188835704d465e418d886a13fc494846f0876249c13991050f821d9a0c5c0c9181624cc361892b027623f415885ff04c2034c49b84a1096e12ec49488a7016e062c48782df031a4624100880703550806064893305621c3c3e341ab8876249a0c6c0c912660984158818b121e02dc30e8c0b031a1f2c89483270a7a3ada0c6c0b7015a0e44213418b816e0324499861d18164344069893706ce0d9432b8eb50646426c2d187d923a60c440d582890f9214dc403892d0c2a249a09dcec90192302c86880d3126e04ec30b8be324f2474a09dc62704d23ecc8688be323a649e41b18b5282732f8c182405b80b63b24064805b0272059c47e9271125a02b4436813b124e0dac4928439224a24a209dd271125a182c21f863b124a151c45f413980b604e40c9888a8273016c06983b306ca0eb409c829d052a0c7418d8317049a25e449188b909921834216890d12d60b7c90741398272016c1638354827304e4069824313260d1402d82c70026005c09d8b630d62062c100878883170ecc1d68149197d04ee1da8ea3046a) (ReplayFast.packedGroup 6 0x123c1da8019069609a41da83a71f061624149902283531524247805f0322125c08483b300260eb400b8c0b1d9a13fc3458651088210d426682df230215e401e85f504f20a3c1548fed153609fc39e861910fa247c4b389890f3a098c05a81a88c331afc2fcc545130517d646988cf0d7e22fa2edc933044e233a2a4c497002e10ec05545418a8203922a1c6250c0e3eca130c8d5121e098447d454186ce0d8c867453d84ae3c1a166ce5700bd042602f83b50032042436a8a3303a215f476a4109892e017c01e81090a7a0b34072453d8026005c14b80e90a5f3fb490341098c0e1b4c08441a9835239ca28cc05f076a00647c18651242a08de11b81d6894f1894303836706ca17bc3288ec706b1125e8f880b0892729146c3430d86c616fc1ae42e7861a02c41b18b8305ce0c3400b80ab09131854931442f853e0a547c1433f9186249c11288ea86430c840eb433d83f20cee00e8fd0864718bc4c9431b8bea331a187c6850e02302a186c0b106ce3b7c924832516661d942a188ce860f0c344bc830711710c3618688af094622b2186c4a7095a257a061c36706ca030a181c3670a9214f44668765130d0b9e5a9854085af016490a42cd8c1e49f211dc0e905ad02c64a180e9047602c415582cd05af1b6c2ed80c8859b02c411d894305560ac62268925127a25143648c0b0daa251c1b3836505620ba416d88ff1222186475a42b1927a251449286c918161b544a385f310de0f6440d878f02f20adc02f836706ca41c4320833d115223a41818f3112220b3c75a861505610aae0748925127a0d9c1b1894d0d820c2460582cd128a1bf415b82ab10de11340bc8611067a1e3478188151f060f642fa8519127d0aae49e894d059a03a41b3801906ca004c00b844d0c223c0c2f7865112220b5416c82aa859b1b0460586e7128e0b34174910d11fd0b363608c0b0dce251c16688350f1e0b5c83d817910dd0b5e15a886e859b45dc17184a1094622a4060893a855723fc05189fe847702c411d82ab128603a493e86110c0e1132155c23b016224f44a689430dde302c35e82cd1289094e0319214846b08d402f42018482080211ac241046908ee4a3805b04761b8c4a14235846a017a11dc94700b602c411d88c10556094c4a042ab8556251c02d82d7129a24f449d84a3128e18fc02d86b5128a1be415d928b0ec623a440883130f350aae4a3894d0c7e016c35a893d0556250416b89450df20aec945876311d220441898f0d0d3a0b8c25080c111510b5e37983188557251c02d8253a4de1bcc4a1423b928e253431f805b0d6a02c449e81bf058a250c07486f3091225142f9823b04a62044786835b05c623a481688a8847725142f9805b0d6a24ec251823b10622054129c3d910dd08ee31f805b0d6a017c1ad823b222223a44548591059d02c6058894284770c542569174816302c446082ab128a0aec16b86b50dee1bb43708925128e253418485f30c66206c3c78ff3127e094c11d42d781620aac02d8947031a0ac64a288c10a8a24fa155c8c100be03a41b383650c4a1bc421b805b10de24ec4a382b9016a188c303927d0bde253431e86511222098c18782ab124a0ac4122824f11d2236c0d38b3d1ccd0ac602d89470c4a03a41b383650c0e17bc32889110b9215f446d822705ae35c2155c05f04ae06541ac40b1816225143788d0d00b6251a058c1bf091218b4058805b128e063492440b1837e122402f83650d6a1bdc37686e109e224944a3894d056e17cc31f83090c66204478691770d360d6c2c888e9059e22a4256893b085e10b44378939016205b476d4253831a251c02d86f7124a0894474928b23ed08ee19d82eb05d2236c47f857b0801063630786d680bf08ec02f8253087a0632129c31b0556094c307885484a71c3c42e823b18160c6c1b3836304a61afc554897e84a72174074831b24fa094c4c142ab86ce004c01f876524d2215a13fc93324f224b42a28eb684a7217436b831a8477017c18d86ed10b9030e13486130bdd017e061884b0032004c00b916500be0c6c36386c904a5017e02f831b05ce124c427836706ca302c33f86790476211c15582b105aa212413590eb1d6a17bc41f88630c561894428827f10bd0ac618d805f0cf219fc15842e780be0c6c1d983a7107a125c3088647181619e411d884705ce0ac635d80e910b9098617288d684770c6c02f86790cfe0d9c1b282690bde104c86c417792b2255429b895280bf0c6c1d3817700c2017c061884b10ba2884771885f0d6a1b5430e82b1108e08ec13085f921d60724408883f108a14bc41d42b182ee217418d83a700be018477186d510c6030c4258a2110be1ad42be8019002e004c8b2861301461a3441d884f0c7a1b0c8be417786360ac40bb86070c8e302c373885c82ef006400b801322ca030c425821f0636217c3648c0b02ee211c134861324fa1c04191830c82ef030c425885f056e1b2418d85f910361e3c72d8801107e2124875883d02ee0b9c19f434b92920752158c85d0696302c158865506361b9c36a92670e8a030c18d823b21d6067211dc0190026005c8b2885f10c6212411d8847105617e23a2d03106351cf6184830312451c4e15b827e8daf0d9c59d46c386122044786823b0d390d2e061834b10961b0c4294685956624c21a5c31b0c0e191a158c2b10696))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6c47a423785ce0b7c21a926d046e23142a28960846f17f4031805b01921ad46634235a4da08d411b805b0672018c06486b50166092c0b680cd0e76206c12b8959132a265c36c896684af018c02d80c90d6a45f4037895a8497018c02d80c90d6a249c49489350db224da11bc8b1116e1514451423580c6016c06486b510e221f4436888110e61c4c43341a9a3c205a68228cd88147256423a899480df018c02d80c90d6a17cc1ec8633056e21b202dc36706c6028c0d4806f046e016c37982e70dc605a405183b3075a10c4261824b1b5e092c037805f046e016c37982e7014608d40c7816907661b8c1d684310986347c13a84130515092e037805f046e016c37982e705be028c11a818f08621b8c0b48256846b08dc02d806f0de60b9c051843102d20b7c371806307660e9c24d824b046a095e183826102d20ecc11b805b00de1b8c1d686f305ce028c02f84310986095c1b385310a5a0a842dc8b271e3908d60b483b300c60e9c24d8235051708dc02d806f0de60b9c0b483b30dc60eb40518431098636da11ac169046e016c03786f305ce0b7c00c8013002e08d423c889d140215144424275846e016c03786f305ce028c21886b502d2137c4ba895f080e21d2125c3b3075a130c35a805f002e059c0c48089060e03ac4028893113a219415e8423103901be24b827500de028c0b4849700be0a2c0c78063046e016c13a86f9063a0a4c125909906a60a3c75f920685270ed41d3836706c6162c3f5428b802e0a2c052867520450a2e24b806f04eb10fc05142378146018c11b899504c710fc24b423780c6028c31682e705be234424482018a8a26020d4c6150a3d05a6051843d08760b9a069ceb503ad030622385d30181028e051805f01a615fc02f83b5003208040b480a3063a004c00b8ee706a60a3c162852e81a7018c0a280d302d3017c0c7861a828b017c1da83a704ae092c2c540d381460b1c17382df01460b1c03180d30dc62f8c02d88d1132a14fc4c540d381460b1c18e8367240e14c414783528147018c02f80d301461bd437b82e7007a0c649034109802e268c05540a380be005c051806324ea017c06986f904ae0ecc1b283ad002e02ac05382bf1ada0d4c264829d1cd5028e0c780a680df0d9c25b876501c9018e00b8497021206a40378063181609d4372406380de06a4084849701460c3c8f780631f0610fc5f040638352042403780a3061e051403183b50032075402f83b5003208dc166414584d619442a140a3892e06a403180f3028a042402f83b5076600641d680a30992060c87581d5049e0b5a051c4970352018c0798145031a1b9c16f810906ca004c00b8169014610b41508fed04c308d42fd82538c1a151429d8988846b25b4441897481472adc02f806f00c606a40848363088e0c1c051818302ba04446c68793242905a624b81a900c603cc0a286e71b1601bc03181a906ca004c00b80a3088e10b41508fed156e042402f83b500320eb40b481f10b6e170c12781d082d3125c1c68dbf1b5e42a464340a380be028c2918651113e09820a2c0e9071a0ecc1d686811f063d4c86c83fb16ca2d9c6ab8b5e80df018c02f813d00de1bbc29e413d80be03be01e849680df018c02f818f00de087c1ac865f01de10bc1458f8281df017c031818f00de087c1ac86eb0a8101be031805f031e073c11a83590cbe1bac7c1854080c706a4084805f076a0064031813d061e08040d4810900c604f418783b500323edc0d4810900c604f418781450cea0d4a031c0630212017c1d680e900de181c37385431dee17042e4828f048a1582037c063028a06a4084805f074e01bc60586e52202095c129406f80c605140d48109092e0ecc1d680170d6a1bbc0378ab70806184c06186d70ca219e407780a70862130c18d815d19920c1c288827f1b160b6448c406f80c605140d48109092e0ecc1d68f53053e0a94315805f00de46fc0b1830716cd01be1c6805f242a02148b68ac280c7051424b83a706ce01bc07482df0afa15e4031813d02d21a042dc8f830a5a2b244fe4169827a06a40848017181618dc372413d892e005c131406f828a06a4084829300de302c93584a702d101be312814507661a043758f83039e04f459b806f09262c646c34293828a06a4084830f0646302c340842f05163e0c32f8dc51592226a145c28b039e087c1a9414580be02240a280171ed905160d4849702120514149834b0b1e066a1a5cc0b00be0ecc1d68017031205a437280e91dee150c21c8291051a1944261808301de0592149c1a902120514605805f07660eb430386e50312132402f81a90212302c30383230dca095c3088365088e10b4148829d06a905160d4810900be0ed400c834b0dde1b9c149808f033614642ec861103de111c060814508d5146600b84970a3210c4053451983520d2c373844703520ecc08483ad09860d2c377819b0526252420183b3002e03bc55b8f1f1bf10c6e432889d11260c6c44b429381d23e0c149827908050d2e24b805f007a042418c8497002e481c131c43f014d06a600b8263069615240d4826900be064402c85f50526146406145f5892e1524220834b0dda40c481180e48697125c22081a90876042402f80171816029c0c8916b2202460216fc03d00bd06a600b81a904c7125c21d80a6835306a437685490c26) (ReplayFast.packedGroup 6 0x18fc8409111211209f41438315094223b443580cd114a10b425181751ada281a0c6c0df027a4a2c06080a305be016c05683670a5a16f41fa8fd70b4a22ec2a288de82e7016c1b18d72827b016c1b180df0182017c051838d027a238412781731b8e37241e583ed0f661e7c24f8387191e000403e8d67185505ce0518989031a262c2f980df027a030416f88cb0576187402d8363071a02b435a83b3074e05cc19586f70dc625bc4c681911132126c23c8e051c1e2eb41e583ed0f761ecc796879f045a0e1c31981a70626009c80b419180be04f444f88e082e7028c0c6805f01be04f4470824f01820b7c465892f044a23c40b985a90b8505ce051892f1316262402d80ad131a1bf41848879032205cc1768ee08323030443c805f11c2093c1c6805b06c6226402c819122e222cc0b68d411a7e45bc604418d81be028c06082df11960634129413d80b60d8c6cd805f076a00640ec81d1048a04f206fc0c100be00f41b1835d01c9028e051836306ba037a051c0df0146149406081bd05be15ec90241bd8182017c01e8fba834b0ed41d386110c2a16120bbc8d1044a24d20b7c8d3044a24da051c0a301bd04f602d83631ae607746c140df8a4a030412982df0bbd028e0ec805b015a0ed41d983a706ce0d8c06f81bf1fae04f40b7858b21be0c3487785db0dee25d428f8615207e028c6cb416f81be06fc0c68fba827b14fc06f40ef80b602b41b18b8b171a3e0a06fc1d90182016c05686b506ce0d8c7eb823305be063446888cf0be621a41ec82bd10263af428f8617117a0bbc8bd40c18182016c05680df027a03bc37986f1055504f606f80c100b602b437186db0dc20ac206fc13d00b602b406080ef0dce037c1c986f30c06443402d836306ce1d940df8deb0b4214e44c5890505d23ada09ed27101df180c0df83670eca49b419240df80b60d8c6ca40d38202078402a40c5919e23d411289328183250c0bb816f0182250c02d80ad00be0ed41d98013002e189431a8639086e1b743748fb3063215ac32d8045018a037c0d782cf063e1ce2064c103182903061b380c1027a05bc02d80ad034a18d47d980c90a5a250c06283b500320d9407780d301bd03be02d80ad034a18e402f8013037a03bc02241bd802606bc02241a5928605de181898e82df250c02d836317420e4c5d3413d8c56110a077c23d038d037e2cb88f2818b016c1b1836a8183250c02d836301822e84062836700260c0c4c7860b008a3ecc3b280df130e1fac29c897c81830e4c06040df80b602b41da83a706ce0d8c33b851a81830d9c1b184190a3e0d8c02d8ba7018a10647d98013008a032422b80c112fa10cc17840c980b602b434f856a818b016c1b18ba312860e4c5d540c1a4ca259202dc05f01de016a05ac37f070212ba058c4d1246901be1e5908700c740ec1c3405ba4da01bc8f880b100b61104072405b80c6016c064806f0a0249b41b387030dfe18d405a85310a5a0a5c34f8fb2816b25f4944898680df01bc131861b00c60ed41d9805b00de08ec07486250192125c31a8fb30cb61bc41d6843909860e9c24a86b501be02d40de897912ee257c36c88ae816b018c02d80c906ce01bc11d86f101820ecc1d38495092e0eb421c84c3076a03a431286351f66196c06f80c502ee14b42de8531034a14d4183816f027a1ad44ae88c3124e253c19f88eb0c3e0acc05a8b85068106f6031805b01920d9c037823b0de203041d983a7092a125c1d6843909860ed407486250c6a3ecc32d80df018a05dc29685bd0b2214d4183816f0c7a04f435a81bd0d3224dc4cc88d311f211d41128de2837b20c439b80c682ef22cc4c5898d12aa17dc4b740c580c6125c037843900b60324378823b07660e9c24a83ad09860ed407486250c6a3ecc32d80df060e005c00980c1018a05bc31e8639027a49b435a80190a4a05dc2c681c9037a0a9c18080c70e663c34757869d12ba25ac4bc917f117105de02f8063092e05bc00b801300de10e402d80c90de20ecc1d3849504760eb426183b501d2189431a8fb30cb6037c06283070402023c292863902ee170a100c52500c6016c064806f0de20ecc11d83ad092e10e426186390c4a03a41da8d510a5235ac0bbd0e70b6d037e02f818301bd05be03183b50766016c037823b01d2189406484970c6a3ecc32d86f1075a10e426183a7092a030402f816702de037e06f815d00fa047a060c06300b6032403786f1047649b435a8497087210fc43f8875110221dc43988710bfa11d4109863f10421444337406fa4da0b9c16f823700b649b413f82e705be08d402d806301921bf45f1926d00de05e42ff896e80df0304173926d00de10c40bb406f80b60ce4100806301921bf412b806f049620644af87111039095e93682568497018c02d80c90d6a01bc3df881905b60bb4388881d0c9e245444988ad0cae41ca100d26d00c60802060c05b00c6032437e83fb018249b435a824b02de0d5c40c917d04af094c467424ba4da08da11ac2e705be49b411a823790fa21dc2a28868846b0b9c03182df24da08d4100c8d10402265211ac2e708760b7c936823512a625642a288c2846b016c19c82e705be018c06486e1087610d411a926d0d6a08dc499897f132e259c30d879d0c7e0c2402f83670e661cd478687ed210219c42c888e50a5a093c02c898922e2)) (q (ReplayFast.packedGroup 6 0x80603a8c031a2e345468e8107247105e62de8e9480eb01d47508178831720247cd4179a04e0824109820902f2079c76882070ac63ffc92683a51d8505e603a82090402346401281790316084e0f38e9883170d844e58d1d071e32f40c58d231fe241a20c5c02503150826104820107a2084c6948d3f1a6e353c6a9870b0479084e68982090402084c68e420980ea3e3a06ac3d101a901d604580751a2502c60fc906e80eb02c46618d19002602c41e180750412080411b856320d603bc6a28cbd026a2dd211bc0130162082410083c30ac641ac0128d1f05061ecc3938f9b04670e6465e421189ae48d2104c20904220e3c68b420980ea0f2c1048c7918de48f43858cb118ed02c668980b1204e34741008d190427345469083930cda1c2c1e883ed0f6a3c5491f8574840301d463440b196ee01d465e82130162473c1008d2918d60e4c2b1802520ce2dd403181f1026a149472c8d2e8403473c65e8075046e114c1198d370402354a119ccbd049609141c980ff07960fb4119856307960fb43d987270f3e37dc24f81f10a4a396468f4245997a092c012856316ea0e4c8338063147a07c4122424b88a631b463b820181fe080211bd1cf197a01d46a78c75004a2dd41c9906700c604d40f8852524ae358a119c82d0f6502c61098cbd00ea08cc6948c6b1a5a35c4693802508a603fc1c780b11a5e08dc6c082350ac641bc0f88063048b149472c42358ab208d211bc66909ba450c87c4233842601d41198d1d046e34fc69b8d5318e2077433683d1047508de6348cbd046e330469a8d470ac619b440780250796114c3da87b31f221c9c3cf882d090240546fb8d45099e137409081f11caa1a8c6a54237879608dc9208d211a2a43ec3369060847b19b411dc51120c243ea11bcd2103ba3452119c21300ea346463482331a2d08d62dc82ae846707ac7e980f30ab208ca058c135016108ce1c78025079632f487d806320ce1ecc29281f1105a124468f899f07be16da100c1dd0401084e1098d12844b17a433484dd2285084e68c807518d20e4c108ca911a45075632c81d4841331b469e8d3501ab20dc82580d480eb08248478074840319b41cb8a6080eb409c03a41ed88a21344240407583da15a4593807d1a7e349c6a480751d42350a03ac361040232f403a8d451a6a114477e92310fdd08062a88bc90fde1fcc69a41ed80fa3e3c01a8d531ade170c2999198839718a48fc41c98422142433d41bd83da415a0ddc015186906de3518a84834b116c82c419184861eb20c6c3310461062e1068d6e82f308346a44177820e2fca0bac66d0ae20c2c8e241738cee3e120b7c2190ec2158c00891dc828b042c69d413d8aba075a09cc1b31d7d042634083c10b0e07648d68299076e2bca077c11d20ae118407240eb872a44b2072c013013603ac3028163039602fa06fc02507ae3c840018fe0819f412c92840cda072091a062c2c12045030e7ba80908183004c0db81bb003502b600987f5244a1aba051c2b50f62200a031c3cb00c6203a02fc609082a0dea02dcf7f172d00665298a510a7628aa00bcfad03a1004e00b910d0025005e0608013002e062a009c0c1018a017c009805b015a033437d843501460e9c1da80190b0a030c314913d0d3e3ecc2f886b509750336051801900b602b41b385b90a590316051805f0026016c056870317c61bf2051c05f0026028c02d80ad0d6a26244c5892f0be60adc062896f0c66206443c871102f2193c40e88b3064e258a062c0a31312004c49782b700b602b435a805f131617cc060843512c618cc4098eeb154a10ec4aa40c3a4d6006202fc0130032028c077805f125e030c134826b120a0b5448d40c38146017c061896f0032016c056867d07660d8c1d68f8324fa18ac7a9898d12c6128c5d840c38146017c02d80ad0dda261a02fc01900b602b4151848a8027006402d80ad00261bbc151805f02723afc072405f80b602b400986ef0146261a009c0c100b602b402f80c30dc6004c01e92068027030c00c805b015a1b8c066831d0c4e05141b38013002e14b47f6869f052e3ecc0d2840300be063c08440c38032028c02d80ad0d6a0d9c06280cd0b721bdc29680c31312262c43c895512de17cc1ec8eed019d033615f85cc818b48dc061c0190146030402d80ad0d6a0d9c21d84310df216e42968989131621e4203896280330d9c1b18017003210043f580aa8033063406f805b027a02b41b3852d0b7a005c00c82cd0149006606f813d0c52031494583b500323ee406140c58146037c06082df00b604f405683670a5a16f40b980cd018a05dc2f040c5818a037c06082df00b604f405683670a5a16f40b9859117c64a2c35a842702de20c440a8633056e09fa0b7c05b015a1ad40b788f911ce0c24840416f80b602b435a816f0c7e4222062c0df01820b7c02d813d015a0d9c29685bd02e64a2c06240cd8182017c06f813d002e004c7f6829b051e016c05683670a5a16f42c88be325160b7c35a86f7019a233c4ca887d12ea265c47a82b90c7e422441887370c9e22dc0c48352819b030416f80cd1302151446840cd8182016c05682df0d6a17cc066863307b20aec43440cd81be016c05686f7027a4a2c00b80131fda028c1b3852d0b7a0a3c150859117c603342fc8ffc819b206438888111e1a016c05686b506ca) (ReplayFast.packedGroup 6 0x1d466881a919ba0d8c25c427380ea0f2c1f687b30e4e414c80a419781aa01fc03a83c31e92366a06ac07507320f2c03a8f9321f61ed43ca809f00fe3a848df836920ae076408e83c301aa0c24878835704760db422d8cf881ab0f2c87d87b30e4e027c03a802501aa2e5c0d482cf19b901fe91e807480f346ac8068f1f1f3d01d61c9807900ea065c0458e61043e0c6203cc275056201fc1df827300fa0aec01a80790a66170c8cc8dba85772bbc158c273032e321213ac0751b2e09ce03a819704e6409c6b983cb101e1eec7968c7f04ea027c6cd8bb71b0509d603e8117244e3a7c1d3805c84e7065c03a83c51e920f2c1398117013e410c16f83c518fe0c5415d4273878a430c63f4197832e01d48138d9684c3081c926899f0b5d065e1308075032e022c7308b750242065c012808d04e5065e0cb802516d2027c9148ec124760f2c82183030f6a3e4478a84df06ea00947608121247648a418d4197804a08345ba906700c604840f88525032e09ce04f922924760c1a0cbc1171dea02241d283ab0332065c92585b11b3909861e28ef50766027a03ac07504c22adc642826100ea09cc0458025041a0da41ae8db90a2227540868dbb0b7a1a2c6de866713ad09ce1308075004a2adc6dc82d9101e14445ba90a900c61ed40f885250f2a158c1b68e5907f636dc0968135013e37f466b426180ea0b5c1e28ef5013e402c03a8025245201941e582d91b6e43ec14c87b32442335a03ac07504c209cc55b8369079643c4046809f09be410c3da810d06123e4478a830084e7098403a8273013e2adc1b483cb06120c9c63d4273822e022402e81d907962adc1b4835d061243c4407823b134a1ed423d906284c301d41e58261011a027c82187b51f223c5426f8369061a0434288830084c3009403a8261013e3b0491d922902420da4186831d0645098608b8ef501120e941d583cb04c2133c0cc8121202a1c9c3d990fa84c30da41ae8025041a0f2c1f592350f6604840cc819724963ea47a889d480eb0f1477a900b00ea0f2c82187b30f6a1e541d9879f09be09cc1068fc30002009c78d836f0a1e09845778c7a84c30fec1e28ef500ea2ce457786230796410c3da836115da0b9c1308c5c84e70f1477a807507660ed41e28ef500ea0f2c82183b30f763cb4139827506aa363c03e81d91d1e1e02139c3c51dea01d41e590430f6a0ecc7c884df0ad2205c2ac831518fa2bc41738c8707be0a640f580e7056209cc3348c8c85cf0f2c82187bd0ea60b9a18ad25303b20c52173c4df18fa04145c38d5705ce31721dad00b078a31ec0568d7e87670f2c82187b30f3e33141d94323864633321d9c3cb20861ecc3cf849f0a4a1c9c6fb81f1004a48ec03287bb0fba137c1e282750ab20ecc1ef8235053216dc66f8ccf0d223d6a1d9cb7703510eb6057844521c611220dbc3df036d0e9e0ec8f6287030efc14543158f763cb41f1831486ff119c79c4375860214840a843018cda3c94180407180e227421adc3bb06b50dae1258ab686cb04841b24367a34a30021b2d1a517e90d8e2a7811d20ae106c2e28a3f03b23c2a1adc45b051d0d5e6438c5d09b2460c3de875303ce31ec5c38c7c859f0f0c2b1827c854b04748b0429f859e36041998d7082b70a9414f815b23350d569298c8a86a7453c84c434b810a31721a0c3a10e490cfe286847086730f2c1b08c2716862fd2193cbb718f90c9633684df22a21ed47c88f151c550c8e82a8d7a863f10ac5c7431d89be0f2c1f787b30e4e4054090802523c22edc4d6831b999e41546c5431998fe02146b9431580fa00b45e381f11f1608aa189cab7190d0c3e62e8ab719a10c3601284df1b360e3c91a922924760c0e09083028613322455b8d9a860f334482a8d988607336c82a8dbe860319b47c042f18c42188c1c142ef87be43047a942e982422e72173c3fb16710b7e5778c8e85770aec6b942db878a157474242d99b7635e406a8c8485af2bbc64242cf865e454a166c21903a10b1e7f28238857b0f7c85f8e8301cd0aee6ce8ae915de31fa159cbe7004a48a47d483df18450ac61588481089e114c07383df1d26319a158c105148109d6645923b16ee3372130ce790aaa01360269032849f0f7c13a42459486151c5bf4201803a472a04fc09f1a3105e62288706813f01d410082451806093c1308393010a31a4012839708ca330c833925b00c63d2420b81f1083e14941d2809f089205e40ec8ec916610abe1cb8f49082e0e946f98e950a0a29ac09c804485570e5c77f8f46854704840f88e54848b344c122820119862d1404fc3cb07263d740798f45021d004e009809e817f004c05f42a18026174205ec013017906c600981b0853b004c744429980263f7214bc013154d0a4e00984b4851f004c7bc428b80263f62143c0131e6d09fe009864c84fb004c83542758026159a135c0131cfd09a60098e8a84c7004c79140e780260ee200dc013003502b60098559005a0f8c74482190ec2039c7b885090b6216dc2dc8329097e02b2130cf4b0401095e2e78d68849f0214691922b18d1082610481d923c908264d087b50505080668b82010412093c1224253810a0dd2127cd15010a31a4795823381f608ca125c0131571091603a8c02846f15641c783cb05061d043d9850d1eca3ea2104c0751a26300c68b8b4523c9))) (q (q (ReplayFast.packedGroup 6 0xe941d581d28413055c10483971d8a425a104c20902ae0e5c1c983cb101e1c147ae919f0f660004079809f0f3e0e1420f8417075908260ab820900ea330c1cb8ec5209908260c881570fd20e4c1e58397101e1c147ae87b3000203cc3cf8063070a149420b8f471d8a3d2420f8449015e40ac23283a5088a47040e9d0bb0b61055e1e583090412055c6f2825303a62c9404f81e3811e09620e9c20906120f2c0ab8de504a616ec00e81e303b2074c11b826482af078c104821f06120c640ab85bb0ab207641c9880f20ce1ecc0f88fa91eca0bf4307801682af055c129420983a60824108827307960e4c00e90c707f6203c3da871d03b636245929093013e37f46674209861a203c3d9879f0f6a3e44104856903a606440248393079647943828f5d1b2e2d2c5a7800101fa467c26e8063070a334404f85271d5637f46cc83fb08a24634210847d0cc2198c2ab430d861208240e981e30422076453885b9061a35e46b88b25020e027c795831518f50c3600e81d903b648e411b8d8902060c6c04f421183c601d42ad420983a601d41e581e3209a45046f2830d164a496479e921d013d078e0e98393079608046cb8d83020e3d720e9c30903a6084412985bb078208247cc81e28413074c108825307260c7410486811b2202146468f2b01f60e6466f431d83a608441298309043e0e4c18c8d9f004a08d43408d99245247ec04f421187963794108815703c508461e58de502ae0842129c2531b3508461c983cb101e1c147ae91e50f6600040798d9f0f3e0e142098fc509ee0c720e9c30903a60f041a58d73042202b463d434b8612074c1a881e303b6203c3d9879f0e4e1eec3ee83c10726360c104851d015a19741258c7d1b16419c92d9015093e129411185370da1078e40787b30f3e1ad41c983cb0e0a3d748f2800101e6078c1c284131f8a03d41a5435186a207645978a7086a30e4c1e58f5d23ca03cc6cf8413068b13dc40f41d386120e4c1a286b50b92203c3d9879f06a2366c18691e520ce127c0ec81f10ac614940e98e59249d0d4640787b30f3e1ed438e86b507260f2c6f2901d1ae61c147ae800101e6078c1c284131f8a429c1a5c41f1d92027c27c8446868b0f2c1a291cd1b350d161c983cb1bca203c80e8d9f0f661c147ae84f70f3e0004079838508263f1418ec41f221a111a184c1911b3a06441e5801d0726363c91c90c7020203ec1fd809f1bfa337212cc5bb040e07a45fb924d04b214241a283511d2a16bc1ef86570d5d06461c9922b20d208343da80010e3a01440c8809f20a203d4184826507320d2a184c39320d21ed438e820d000201440c8809f020241441848cc31b110c261c990690f6a1c74106800100a2064404f810120a236241c990690f6a1c74106800100a2064404f80f50202414407983cb0e0a07643d9879f1f861eec3ee8795004e48ac2c8835703c60dbc1b8830d06c6144c10484cf09ee3f9c32e8d711e0236420f1c39919a106461c990690f6a1c74106800100a21ecc3cf8fc307961c1400f922b00ea0d841c5819104ca0d54083821f0c461e54915804907260f2c1b0831920120dbc1b8830907e60ffc23b84730a1e0034824855503c61d543d4419187960e4c915820d00021c141c781911e96051c6444273863a35e20c8c3cb24560e4c10680010e0a01d483483610f661e7c7e1838b0ab609cc1e5922b072608340008705071e0c3400690690f6a1e541b8850f0a261ecc3cf8fc306de0fcc1b080750716059c311871d00a21644024814d0106064423b8473209215542ea873b018e266c4ce84fd0b8d06463118361032236da139c39320d21ed43ca820d00020dbc1fd871d2456164413990931bfa31721c7cde503be40740a38c7a871741a43da871d00a203cc38287950f66164427c838b043e0e3c661821f08de188c079804906320dbc1b883fb0a26143c184800d17260644191438f809237945a08319089e33a21c5c4f900a203cc0ec835706c6330c2ad436386de0dc418683fb0a1a416c7d143579bca077c661831886ab023c3a3408783d2021a193c50d1be50c8e0428c8684cb02146424205820619b40a88b510ae5021e04382650cf60814008807700e60bf40a08fc884233cac1c782090d0235c46c0810101f6027c6668eab234a35ec0908210863b0e3c592809f003a0f2c91c90c701fa0fec6fe8ccc863731f418ac3e30ab208643f282cd2486267c00889a6861b2c9c64443078ee22e52181c4df02062efa180c66d159e3d02173cfc7013d05e6016817885bf00b438342d98e360f7c01287270f3e01a480a81f1024216c41c58c0e85af041c7d842cf8ab22b8a151c0250e4e1e7c03482a320290aee26e83ef0f6a27045a88a36842b085479d42b18cca107c78784ad07f61b2c316844884fb0f0c801421d8062087213ac6a90b6509ce16c8d9684c31424130426f849e09ba0d4c3df051e158c0ea41978596490a0c5c4df013d01fe012818a80eb0e4c03a8b6100ea3a8404589d3032e01fc04f880f0f6633349108c7a832f3e4c03a407f80ea2d8403f40d58cba47ea03fc3cb00fe0fb43da8f1500ea03540cb8f93013e415c0ec83c313a631fc2e283630a1a3fdc645827d06ad01fe0cb80d500fe01d41e189d31e92328a0cbc19704e60f2c1f687b30e4e027c5cb87b51e2a009483781f901aa) (ReplayFast.packedGroup 6 0x18c42ba8719044607f2031c07502ae0014612880f0f661c9c3da879507260f2c0318c1b21c22adc7fd800117ce0db47cd83fb1bfa2fd2031c07502ae00a46138005184a203c3dd87dd0f6a3e441c98fc717ce2dd492d84ad094a107c661839718420ac461484fd1512112c36d8a8a805301d40ab8005184a203c3d9879f072607348a38c23029a2f9a002c15700ea001403180291845018e0ab807500c6092c6104029800a055c03a8071013e018c61083c1072613641f887b30f7a1c9c3a98bd117ce0a740428461182e2fd45c38c18800b055c03a80631842309c0028c23041a009414b8be6800b01d40ab8c270a5201c404f806318422af4560839307960d8426c901307e22f9c66187b50f761ecc0428c1b0f2a3cb43ff879f182e01bc12a8fc300020014014802708420a141b782430aba1434300850f01523e8c38a8c1903b20704891407180ea055c0388be701b6309c0318c21072605e41048c2282f301d40ab807117ce00940318c211986306c14187b30e4e40547cd836481b7055c03a807124562f9a038c15700ea018c9168c2080c7036c03a815702f2308c1ef855907260f2c031809f09be410c3dd87b30fba1c9c3cf807117ce08d46fb849f185207c429285b70d223d6c60c407187260f2c0ab807500c6027c82187bd0ea61eec79687b509be036c0bc8c2307be2b0c55f8361010a305c10d8071185208dc60d83bd04a60a645fa4237866e07041c983cb20861ef43a987b30f3e1eec3ee87b50f2a137c03a8157157a2b0411b85270a7e14ec36786d106e20db431f866308f600041fe80a916120e1439a879c846f0e4c1e590430f661e7c3dd87dd0f6a1e5426f807502ae2af45608387070600040138f1b06de15142878e790d9e18fc368407182ae01d41c983cb00c6027c82187b30f3e137c06d817918460f7c2ac85b9059e1a8c2d685250706107c27880712081086e0428c1704360cbc60c421b810a305c11781f1176604840aa817f01f22fd2031c0db00ea055c0bc8c2307be15641c9814d17ce009411a8c29225a137483380630f761ecc0f885250fba3ea42db85bb0d22061c60b41798436027c0ab807502f230a41c990650f661c9c5e88be7010a305c19b802d046e06fc3de87530f3e1eec3ee87b50f2a13441e582490a7e14ec36786d11ece306c1b8836d000211ec1c284ad168d092610d809f02ae01d40bc8c29072641943d9872717a22f9c0428c17066e08dc3de87530f3e1eec3ee87b50f2a13441e58387070600047a58c1b06e20dbc2a286cf0da212b423d8b46846f055c03a817918520e4c83287bd0ea61ecc3d787270f763cb422884d101b615641e5821b013e2f445f38085005a0f8c60b8337045e07c472f8121168e12c407c869117ea16dc04d80c181823fb210dc15700ea0e4c83287b30e4e134406d8fc717ce00947cd8bf50436305c2dd808f139a274421d8dfc843701d40ab839320ca1ecc393879f21fa4054256817918521eec3ee84d1030f456c60c417981b616e42ac821b02ae01d4268839320ca1ecc3d78187013e0acc1e58178830f1ad41c990650f661e7c39384d100ea055c55e8ac102ce061c5f390151bee43f424f80b703e24334292853f09fa29cc2d786df153d086e06d85b9072641943d984d10ab2055c03a821b0566027c27e824913a200f4544421b81b616e41c990650f661ebc22884d107960b7a0f2c9e7007a27aa0c3c15700ea0f8c2688ac3157e086c0418f7b2156061c4e840db82ae0e4c03a83cb06c2309c294820d20d200040038029004e00943da87bb0f662f9c3ee879f010a3f0c60b841f03ca308c0a683e1013e137c11b8c2904b2070406d8bf508ce0554266915d183109660428c17066e0f8483487bb0e1a3cb43da854d045e18c40f880db083a2eca11bc07502ae309c106802517ce0794611814d013e0f841e5839320d214a40428c170f661e7c7e1841f0f6a009c014800700020d8411b81c101b62fd42788b5681b7137c39f8f91157a2b045618abf04a603e45b98453009a448460d80db09020ff48dc91290a0508de0a6809f09be309c834841f0f6a1cfc278823716ae47545fa914d1765079603a8157184e0f2c1c990690f761ffc294820d004a2f9c0428c170f661e7c7e1841f0f7a1d4c3868f2d0f6a1e540138029000a00042b48abd15820d841218421060e13447a58553183646e41b7851307f602a42ea88130eae095438a81c10a9a18b431884471852079427e809e84ab07dc34b859e83cb15346638633056e08c40c0810503c9094e1de8f91009a2dcc2a783fb1f4a406c1be42498b7213f451d4237950e273c01e8a388413116c1ef84ef213d074e1ef84cd076e16da0e6c80f0f661e7c3dd87ff07260f2c2948551041a3f0c2cc84a91ff106462da81cd176501e61e084130faa01e20abc157072e3b140c881570412074c0ec839717ee0abc00891fd04aa01120c8c19103a6370c0f08d8e83a708240ab839703a60e4c1e5919f013e023c8a489bb049227320e9c20902ae330c132802516ca0e5c0e981d903221fa489b839320ce018c0f88525046e36e41de85bb0ab242542c48a590b5e10243258516846f055c66181d303c23622108cb9719ad074e0c881570fd208246618265004a0e5c1c983cb1eba419c92d806301e607c420f8525082e3d240578449088a)) (q (ReplayFast.packedGroup 6 0x2bbc05640e7879a0802056c013039230740738d93072a09540568da284ab0b9c129cb792145092e07c812307b613545c382498e9e1d3439f87272161090e091812d19b1078e52691688393004c6d08013190207240f1809f002607ac11d90571b4508ee26f8e9716ee334a0e4c1c903c6004c64083d1013e3074110823a83970cbc58f41c98ad2205c2dd820703d249340e58f9d0a12068c74a85af07be0bf47b286571d7619f428f81c90a2d08ee8cf82011b46330c6c941e39f2e078a0cbc1f1032d08de0ed8200846b31f40ed8c7a845f041c5df4227803a0e548f542239af2076c6c44221844235d20f1c0131b42004c0f18f4b183a364c00e8d75190247c48f5822183b63612104cda323e20f4486390c907f61ed46fe871d2126334a0fec4d108a2291c89741e5879a0f4465541c9872e102484a41b1965630ea0d5c149063d066e2eb8b6c831b06c40e3414189b62c5a03fc07f105a000c7be40d981fe2fea009c01301b248f40fe40ad878202b208dc11b1fa5038609681aa81b3038406c801300f313e403c40e19f8e036600980d9000a330c6ca40d9802600740028d1b23e203646418fe10732335206cc00516ba003400e83c108de0a741b584611b5e33541e9910301ea445438d91a71fb6001c736879f0502144c287838501b219243d640bb83b6361a05bc141028902868ac90e91a81018604d810b1f6900e6083913a8037053c4054013802600146d640199646414465e40139e96006c009801903c600146ca85bb004a156400283911b0e041c8488fdb0e3614347d483df1eca076468d8fbf1b5d00de1e290468037004c002900b183d004e00280131aed00660098005003207246414019800a35da009cf4b000a36b400280a10025005e04d810b1f6a029415f819a8027018400981fd000a361c6ca81db020e015438d8727202a1e7c87e80b7024237dc0f983d705e2127c3918f2d000a0034922853b149e08c40c68d1b0656028c6da84fd0b7207940ce401380320f142ac81eb15ce0b6c7c78fd320da2d4c307851f0d1e005c34485e30a0a141c235801301c2439c00d8639006e00e451a401980c2087c002801901430e446ca40619e9600142b4820919060f8c0508559005a1f9410c8fc7173a16c403085090d46075c05d801a84373cb43a883371e9d039e1de80ac814300140508c83077a039c2bd848c81cf0ef414e83e30ab20b3410c924300223cd2050c00501423f1c64140a18b7215a4104800500c3320c6da8dad1b2a346c851810309c20cdc390875105d205fa00cc0a1043608bc0f580e7000a361c2dc83c50ab23ca4030858d01e60224783820509fe090c92191870ca2142411186891e7e181c00c8249145900660df82211b5a346c6d784d50031039e0028d870b720f142ac81f10b5637dc11180e70e5e09fc7968227178508be10d80a10b720f142ac83df049e088c0f885b70a122be2111c0051b0e37dc397872b1e5a1e8c24f8223044f076411b822c84470f1479480610b1a02247838689040a181c117853f0a7629da10dc0a10b7203a41e28559000a15ec7678f2900c203cc044822309fe08d40f885ab1bee039c397872b1e5a1e8c24f8d871e0e0814121822f0a7e089c312860908d22d4c10d42279496089c53f8a75150108d61e2857b00c202242dc822309fe3ca40798ecf014215640028d871e0e090c11a823b002e1fc430a8249807a1132121ce431ac2392426a8a94847708ec1108a4a847737dc39587a3093e14fc5328a690d72299a111c3c50af6156414c824f1cf611aa050c5b90b5202841114237866236d2111cebb03d61242050c0a1078a1aa414c85a903d60f142ac858d203e1242050c3c50b5216e42bd8f2900c202240508ebb092102862ac85b90446098c2bd85a9097a028411a844a814300e40508447046b182400b40a18c2a147c0508a6c84470a4c27f421b8bd611b42ee851e841b026c00d420983a608240028db084132dbc0fe42059b0e0a7c7b98d2a83fb001460f41d3800a320a0e6c29b1d7e3bc20bcc3f70859034e069871d0f6a1c8474681e109be410c1c6820482df0eec145416b87323392031c1df00aa1c8474687230996018c180415783be3d720a9c1071ae1036e286815281ab105c05740758206040470040718a260ffc1b6406f81aa08ea031c33f22cd00a622990da800b00a403a8157000a309440787b30f3e1c9c3dd87dd0f6a3c547c8839300c601bc61183df00e22f9c0128b7520de2e5c92d849f024207c45fa841f0a4a074c23384c50d221a8c2678c2901b613ac61040db8cca1b2c366853702d60d042b6407180c601d40ab806f18460f7c0028ab7183601c41ad8c2080e3055c03a808500de308c0318005101e1ed41e5807117ea05540b74071805a021439f836108a601342a78b9d0432048472c80dd018101be014807502ae001440787b30e4e2f445f38ab71836152c0ab8075000a309440780290f6a3e4488f8c1880c700a403a8157000a309440787b30f3e1eec3ff83930796309c0e6909d041a451c61181f100022f9c5d990e102aa306c19c854a8053027c03a8157000a309440787b30f3e1eec3ee87b51e2a2af456083930052309c0318c23029a2f9c0128b7520de496c24f8121062202dc0f8841f0a4a14ac0e98c0f0d221a8c6108c2909ba199436586cd0a6e) (ReplayFast.packedGroup 6 0xe40de8039010e00dc009811b013e07a406d40a389ae1ad405140db87821ad434984d7002617b41e683ef0f761f7406d8be9066641d436640db8d261ad409680db01020ccc562411b879a135c6098bf107de04b43de8753186e050407980f706ce3004526809b1f6902de040878521e6287a040ca2903c629f201cc08709ae00dc35a801309fe00e4040809f015b0d6414f8a728103135c35a809f015a135c0408c26815b1a4c051caa3030e1ac419480ad1445020604089d08073135c35a80a3007102b60b689f080730f3426b80391bce3254699812d07de1ef43a982391ae100e6691900b18b22fc461b812d020a00e411c4087879a135c01b8013010e02b400e8085016e027c08d80cc816f00740e440ad810e021416b4087810e0f041e684d7006e1ad400980b7015a003400e809f0f6e03341f781010f6a1c7487481d90bda036c1cc8c5e81b70f3426b83ef0f661ebc39380050d261ad48f0812d227e008c51490cb096212cc526916903f61154311842514fa1f2c19a8772815b00dc04380b7079a135c01b8d1707de1ecc3de87af0ea602b464b8101028204848d282b0815b4284056816a816f135c00980db016d07266998bbf023704046b840db803a0f3426b801301b62efc08080f5073233aa06dc01d18f22a3c0ec839501b61d0205bc3cd1a9232941f7812d136604046f8408789ae00dc35a801309fe021c051c69315461e14777828d209d021e01b8013010e028c00e83cd09ae01d45df40a3810a373a043c0370026021c00983951a46094c6dd4087879a35246528e1b225e04b408189b280731f3c7d84037814636bc01c80a3006e046c6114037814600dc0098d8b010e076c0028d9921d21c743da91b51c65021e0428d7a8073028c01b81c91f5608bc7088e3d189e00746c58107010e37740ed80570e461e0c01c82cb016d08be01b81c91f56028c6118013006e028c0e483231b1608bc0028e28845f007426e8669020e08bc1cd8e8686473eac61e8e191b1602146e591571e320cfa0e4c0a31b5e028c01b801303920c8c5638c56864707241a08ac71b1620141918bfe86832b1c62d432388a608920e4cd8b009e20140e481db000a015438e87b5067e0c8c2f48e28867f44ac8d48e188393362c19f81c90682021c6f14341879e0074117433f810a372a191c0eb1ca108d61918d7a8393021c6f440a3806e1ad400981c901461a4c11a8036863f00146c942d7800a371a0e4c083039108d604189e083931ac48bc814b1a1d028e16b8338806f3e5c05181c9006e08d464181f91b0e0cc460f819583b6065211ac0a31b2900de01b80a31aed072619c80a39f2e028c61180370146004c6e08d7b190e07e46cc8d8b03920cc40cac79721d1061e551878514e5028e00980370146061c0ca823504b7001460e4235879a135c1f787b50e3a096c63f823521d1096e1e684d707de1ecc39387b50e3a00140fc8221107106560c3869309ae0f0435a8d73182e31ec00e831f151d061e26b8d7f184e3674645801d151e04de0ed8d8e8147004c12d80a31b820f3c6118db7003a08bc6c540a384b60f340518be7190a00741178c7c814700dc12d82d70d260f3426b8013065607e41f787bb0f661ffc3ee872720223a047e680010046028c0c38c20814704dc09084d706562c043108693001a2a3c0ed80a31ed6051466740a382ce2a8c4f089f5032a028c53e432b800a35d216bc0130639096e00982d6806f00dc03c825a863f07642f68f888637194c3558eef17c9096e18d831f0026313c629869304b50c6e18f8daf063e0cac6c3831b1b59096e047825b13c10c6e00e831a850719a41414339802636ca195cd95063f004c18f825b1846023c57a8c26863f004c12d831f1b1637041e78d99003a36dc117c4dd045d0c7e0478af5063b00146d4425b811e1ad43c286ab1dde45e42ec827f0c76096a18dc1070cd22a0a16bc31b22560fbc3da8f911b0636646cb82d718350c6e26b84dd1b6d095e12b831b0d921b04556431b84ae29f435e8a78851b1ac4355828d0bb23bda18ac3a522110b7616e8e1f09a63882188c3af22bd00e60ed80388497114c12541a9851606a217bc1dd05ed0c360858dcc80eb01d441341d5876e075202fc39700bd0c261e08682860f012c52e42fd8c4639e2178c1db149d0ba61ca90a885cf004c72c42e580263e8a16fc031054109b6025826c83cb079471083db194d02fe05f8164858b0b5408382c482f31114899817901550b1607f8bf88507041c743403d86b20b1401e828285bb137426b8e2885ab30cc67380fd1be90b3e04f8d4c82a730b40a98dd2859b0fdc05e42b799da03ec6f542af97062e8a073ce27189638340738e34817b02f4216429da1d2015407d8cf4805700ac14e82af1526356a159c0e1242e31ca158c2b1194235140918cf285630384637812518c100ae0158ff51ac10abe26d84d31ab10a7627185cf09ae358a14cce0f09a6384213fc9df13ba1b144e3425584fe0952149c01d1d0d0a1670b90e918a90a0e0cc922f033d0a0600e87f684ff09fc16e90fe84ff26fc17289c284e72c0c83b84c10371098e6c380d9a3fe036462642598d4613d4380425795462a7c35f8a72805700ac12b41ed8d4e07b212ac9b5136e0b544dc41c99af6076c6c540ad825a04040a04013815a004c6d040ad8392)))) (q (q (q (ReplayFast.packedGroup 6 0x30e28883910b4500be0bb802f01860c7a0e4c7ff01b5061e885871b217905de0618176822b001462390c50401030e061811502d5033e26c80ce82f307e41744115964e045464681150186061c0bc80eb164e00bc0e484d906ba144427b8a9c83933e4c6344115822a030c0c381791f2603ac1e692331a49045607581790186061c7c984f7079a14441ca90fb21c21ed43d980010f2a1c9c1b6806707f604540704101941a282c2518a1a818736c4075802f02f2040406141639d5218145dc816281872c9c1ae8511018603bc0ae82b3144d0406017810102f106f60e98ca6820314441ae8f93020207bc52a40cf819e449a0bcc17902d636c40bcc1cd02f200bc18f417983922c9c0e680eb02f200bc1e681bd190a48cc68e41c9839a03ac0e4809f079a2edc10cc0051b0907ee34589de839b00bc0e68d9483db0d7c0569250839b07346d641e38a2227544ef8fbd219d07360bc802f0392468c6c381dd06ba144452a80591422041468d41c982f200bc0dec089234505e60bc802f030e0c7a0d3c0051871061e0bc8af704b505e660f817723b636820bbc02f1b29030e90a91a2817b030c183402f817a00bc0b5c0051b4d02f681380bc827300146d140c38b3a12ac80840bd805e096c05e802f01d60f340ef8005013e136413d919f1fde1ed46d180030e7e47447d38cd2817b03ac017825b000a0f340a380bd07de3fbc3d980010e4e32047cd84171bfa334a05eccc3000a13446d140b583da4192017c02f1b6100c6083913102ed00be0178397016a022475690ad240247f42048031017a1e1c22584fd1b6902d620b802f01d637f41cb81471986040405a84fd01830bcc8868178816b31547138e43197605ac685402fa04e00ba04cc12d164100be20b839701d637cc1bb83a50756026404880b5039a42fc0208091001e00c40178047068602aa021cebf0272010a05ac50d19860e5c89e87fb139a216c42c89d9020236b422890191abe389405a8cb8813303ac016839706ee0eac1d280990432160c2d8850923be030204cc02d072e0ddc1d281870e8e011406a80a70582071c14d81af0132030a0c3cdf3227a04042868cc301e636b46d985511fee1fbc3fc8f8d188214a44c2918c82db1f3c7a6416b81fa01fa09bc015059904060ef8c1e80c7041c03140eb9b5e00146d240db8aa207e41ee8b7f148614ec2cd40b3a02202b6398826c81473d2c01c4081800a312201cc0391b5e036c04086b5006e02cc07584e3014602b2075c0db010200dc35a84ff01d5028e1e2855d03d6028c7e940b3807236bc01c8013016600140b5816d0202362c0c38136820300e404080b309c600dc35a80131c3a37a462d8337003a362c1ac810103b6271c8488bbf01221c8c39083c9005a086a0b6c03901660014009816d1b1636640c3cc45019b0404066416d89c6387462d8d1122061c743da8b9a82d700dc04086b509fe02cc075c4e30d6a02b2059c037010200e40098c111ad634bc6a28b45079e0802040c081037a00e46d78081006e02cc07580f3013646940428a4d1f6903ae01c80eb002602040598d8b026e138c199816b048e1ef43a98f5702fd05ae6c58c5b003a0404028816d0e4104de19984e3187a387412387bd0ea60722075c0b3010200e401b8013182235ac6a2808701e610a2059c039006e004c0598d8b026e05ac075810101ee2ffa075c0eb019b0074066416b800a38ca09bc33309c630f470e82470f7a1d4c04282b1163d02ce6088d6b1a8a32f46c580fb010f46f48484081a01600e46d780db010e00dc35a84ff005600e40098081079e362c1998187026e315c570866915423bcc0828a0d0d2a0ccc53986b5000a091c4e882250f7a0944120844f0ea628ec531830d047206040d38291055202cc21686ad153104de0808bbf003a3662075c0051889036e01b8039016f027c6ad4087806e1ad427f802b0072201408f8a0c8103387462d8e51003a414438e87b501d500e609b923d007200dc0438137010205ac05b86b5053e0d6434983c10026036a05bc013016e314a0b6c751039102de0098de1016e342419b84db02da076487487210ea2361c0e4cf57163d05b619b86b51b0e0d640ed8a48816f478c7699102810304dc0de8085002600e40438137016e00dc6c3816d0d260ccc26d86b5030e07240f483c1002617b47ab80808393004c6c3816d0d261ad40ac82b302ba07a41e085ed13f6123c8db416d8666136c629810121221c843a88b1f024204948d28d08816f021c01c86b5006e004c70a86931b0e0ccc0b68085193e04b405b416d8072021c35a84db002638543498d870666061a09bc08709b600dc35a84ff015a402c0b580870072361c19980370d6a13fc26d8013026e136c0098e4118a611440828669052505ae01c8d94826f1a4c0c34087806e346c01cc0370d6a004c01c821f010e0f140b5833702da1a4c1ac813682db00e40b58005010e135c009816d04f61ef43a98dfb170e2d8467f416d807205ac10f84d7006e1ad427f80ac82d700dc04f413794fa07ac2f640a3891e162a043c039043e00dc35a8013010e0f0404f8337063e028c349835901b70c6c53e40a384f61ed438e80050026312409b90e8810f00dc35a801309fe027c13d80a30f6a1a4c38e8d9d184e428c6dd4039810e00e406d923d0237001461640db810a) (ReplayFast.packedGroup 6 0x847048cad07a20452010c017029a00347558005008200847b084a102ce00cc02b90bd01f61c8c38e87ff0f6a0fbc27387e30e6e031c4f28119078e32a401180db1c59015e61c806f1885010623783c7001a001400b8eab029a008c0208d8d1bd630cc64c8ce71bf60d7c849845315f609b2011c1ab004501060028f61006600140208e090402311a020c0050cda08f45cf8c9d0c8a382a011c4f51d560f7c177813f00fe09bc57582148043318c6768bf923d233f2006c00d01123e3c006801700423e4c7218e4d01123aac08b8d0b1b0e1a2c85280ff13510086006801b802e13d4044839f15960d3475581ab022e074c0a783a507563d540cf90ab1e7639dc0d781ad03ae267c7e490850eba1be2006cd77002e003400d8f4b029a2fb4620801318a606c4807400d8036005c00680f30042116c6c384fb020100860068109002d003600d8017029a00346c381db0042330c0098e4f197607e4073402188b6046427d400d9b0e076c00d8f4b002e006c009814d00e600347bf8040801b01240a684a102ce0d7c00e800d00ae1c8c38d87210ffe1c9c3cf8e8d067201dc054845300421db42418373050211fc2a9855509d21f84786802303f2404417185390b3d02a670f833d196500860a68077003a015c38d879f0e4e1c8c796835f0092114c1ff83fd00421db203bc3dd07aa329a010c14d0942154c2aa8021004701dc65340218aaa154c0fc833d1d0240445dd8023004204cc0548def0e2904267558262820303ec7558d0a80e73aac0b240419c2a01cc701401b803604040208ddf185e37846ed8dd11986372486b8cb08083040400d8017029a01046288bed1882313462981f9198606c43d240418202006c6c381db002e05340848041196e388c71f833d1986384a020c017029a361c0ed810909e612840b380411966329c6618cb1193d01060ed804101e60154098c1c90e45010602080fb026220dc67b83991c3d04c60fc81db0e521cbc78a8f2d216a0bb411641099c9638947208cc323b23852080c01b002e04040798109185e37846ef90d71ba20d840a68c931d5633842298f8d04d9042600d8017029a361c0a58d87020203cc00d801703b605340a181db029a12840b38bdd1c962f7c7128cb91d5601540848d090e461c6c099813108a63cb439380311bee13a40f987e30e320cb40e08230830b0c9c5bf4041941a01044f241659a1233dc632833d19dd0426712822f1971040600b84f30942059c6c38109185e041c6178ddf21ae0402084cd870036005c279814d0942059c0a581091b0d050e0a18054829731445f68c4118a63c5c77e41438e361c9c39184cb1dfa32dc41b8e228213076c083810183de042200dc01b002e158c080801b002e05346c08e4d1c86389c62a8cbb03be330c1eb82d9050904062b183df029a1a8c4068add0372085c0808791034a446c0a14101901a1a8c2798e3f189a376c5e58e1f1966098c08081df17320484117414987ae0a8a0a1c14909e60bbc1ef82731e7618e412c410189e60bbc351826f069e47cc153401b88de006a02fc4f3072e3d2420b82f306f60eac080805f036e3bda09fc18f04dd042650189e300831f9c274401b802e06ac27982ef07be158c02083971e92105c17983a917c2006c08082a721ce42e40d985b082030b0c1648a8c8083005c1e3804081cf385c7138c55067632ea03fc56321da3e52020c24f0ac606ac27982ef07be05340f789c9035206d40d182bd0832441c13b82a721ce09d200bc02f1f2e00bc7a58017008201fc0028c4a80ff001453880e6802f00bc020807f05ae01fc0d380051bd6076c0028ba31c0e004c3fd801719da0adc02a8f5d0e360e34416919d193901fe92a807e817313f4084407f80fe046c006801d009201fc0e6835f09fa004c0b380051baa2dec6e98dd902a613442288b6b13e202e43cc407f80fe2cac1af84fd00261fec0b38005188a2b4c6218c4915a22b342688451002e0b144f8897120922bfc05cc0c70aa615541ff83fd1ed101fe00987fb003a001403f809d813a0b148e49090813b08dc6fa407f80261fec6fe801707f60abc8634041805e36d492a804080e7372441b8c9e808313f40808073008236ba03bc3910e123f0c14080b905f901ce56d8b1517562f3c5c090d91e0603f41fd838d1b0e076c1404041827e040427e80131b0e098c020807f0f0246740168d5500e606740a58f77221a10fc03b8b530d660b4c37f85cb04a901ce1a78185211a01ca03bc02d050e1e0427e819d02963ddc88686350c72071c0559107035e027428580770bde19dc18a404189fa004c5758199033e42ac1a487591cee01046aa838d16fa3cec0b281af0b020e941d881431c2a380c2948a148287307c0a181d91cf9050e14085a307f6143405782790b0904fe0808083002601fe6c38263027e372461d8e0319de327c0ed807e827f098c0de813f165630bc629900f188104fe848871b0e4e20b46708cf7106e3422080c4fd0216005c315862715b62f3c6c3810702022f4a00bc09b0216005c8558fb4802f2c4427e81431bfa026c9088013002e062409f8f77058610fc3ac82a1054d08be7d08054817f067c1a480be844b044c0b1421b865635da0e9c089022e2f320e6c393072a371a05fc0611f6a005405f402f839a00bc19541cd805e35da0bbc3cd2465)) (q (ReplayFast.packedGroup 6 0xbcc1d283a91be61b6c31c80410d4a2e6485c8183018a0352020c417072e0302010c021065635dc010c021001a01042e19255006d01060108f93002607bc2b18399223a06ec8fd4021804202247c7800d008200b401080891e5e170a020c02101123e3c020802180420c7c0248b2700260084039806f00ef0014621407380e62cac006803700922c9c009802109fa053491381bf1aaa309c60e8c230d6a134483287b50f761ecc3ca870d0f3e14a47e1807113de331c2a6407380922c9c009802100df05343d5800515620272024c02100920c7a031ce6f202101860028c8080a3076c8c94049809200840068037000a004c12d8221003a43a438e87b500c23aac1ca91eb00a101863d590fa80af3d846c681df18650126010845d0066080412d4021804201240068ac7022e452c74f4049804202247c780210083022400685c3006e0104006803709fa02242b180e9069a045c1cf81ab1eaa42ac0a790e71f6a39dc73182e6808313f408b839f215602fa01bc5c90026171a010cd95183e00dc009800d0b8e13f4010800d0176004c6d98dad21d21c8c796871b029a004c3fd804901060d7c8ce922715620e340df8d551e0a08ac133876d0b26273c4de84750afa276a010c0370026320c0108db2806f307c6ca8d87238643a439184cb1b5a041c01b916717223f6a01bc5111b61005e0ed8bae801b00341958d77001b005c7a58017001a00dc02083c12355010600b8f97008200140068017006e05346408041001a005c01b8eab04b600146d18d93003a0f4400284dd177e03f46694041802e003401b814d002606f46d98d95004336848f8900e802f008400b816a8043005c6d8401b82ea0c2c1d0914307d1005e006801b002e02247c986b50d162d241cb920119f61f7c0108f0904fd00861cb8cfb0d6a022490087df1e06112c0108aab0bce0672010c0891d3a3ab41cb9201082a10248fe9029216e0a5418b8094802f008400b832a804335dc00bc0170042096a01ec3d1079a2fba010c01b19860e5c0a38017001a077c0028da319020f4415d40178036330c00b8dac803700f4006801b00423e4c04486b5114207ea010c089004100f601e8d7d007a35cc01e8c17156e006c01e91e918f500f600d816b007a0c7c00d403d807a096c00d403d95ee006e6bb801b1f2600f471f800d0d6a361c3348f930d1602244ef403d803602240068f930d6a361c34591f48037006c01e8463196d00f600d803d0d6e2fb201ec00d1b0e0774198801b007a361c00686b5081a04641cc814d18ca03ec0f78a04807b00346c386b50d16010401e82628083199c53d8a1903262a84020814d193e030c653404185ba030c14c403d9d562ac465a8c9f160e32ca00dc01b1c26388c01e8eab18a2361c0ed833b067a07c472583df00fd006e01e8eab001a13cc35a8d870cce006c8d591fb163a0e9430986870c963dbc0a78ee5221a095a00dc00d1b0e0cc435a868b04c6006c0fd403d807a003435a840d1c7e003435a840d007a00346268e0f1c3e38f400e9119004a1c8c38d87830e4e3e6c80a8d03024248440a282711b0e0b2c17b403d801a005c6288e131c8a007422884d30506361a00bc017001a199423786b503f5005e237800d1b0e19a400b8d87066219a423786b50d16036400dc0f11431005e00686b50d1648446c3833100c20afc53d400d8036003400b84f30112045c1cf819f029e3b94052800f1dfe00f401f401b80360032011c5110aa21dba010d1a302d500360068021000a36aa010c0210ad2205c00b8041001a001401180210026005c6168dd91b8e07348da84ed0f6a1c740a990908047005c0108569102e008c020c397077a0de428a909509ea3c0c7ac86a10cee1be437f863908660d243ac84c703121d1a011c00d04b6005c755800d0042004c0a68023008201460028c9d195e318c2769069195242bc3da4041800a0f4486487b50e3a01040fc80b114de00040ec81db00a203cc12682d4808300147058cff0172424c7164023801a00141ca8d928043003400b80210046159402080051ba50106010800d0082008400b800d00ae008a02fc397082e0bcc77f820e80af35c4002805f185a30fc6ec4023804200340118041800a375a011c021002e0034002814d185a32448f48dc68043005c00680211b22008c2b28041000a38ba020c0051c7200140ee80630081008e010800d00de008c02b406f800a38e202bc00d004200146258021001a005c75584a11b22077414e871d0f6a00140b38d01006638bc07d83ef02322a5c4f24023801a00840028e3908de1a2c6c881dd0cda07bc52b4021801a00146d38023001a001400b80210aca310c011800d000a005c0108565029a017c20b8ca9030a38b2011c00d02d600340028021002e008c619800503ba0106336814d00be2b345f586451891008e0068005002e008403185651d56053402f82d5193200cc6fd824502ad00860118021002e13d42508167133a2a5c4e84023802e3aac0068023000a30cc2378d8d03be001416a8deb0066479c7ae4023802e00340118005188e00140a681db1c12089c6564023801a0084011866d08de00140f18c38804719b40ee9157020e3d044ef8721073a0e847468f5d09060e341fd8eff008e40c40554021801a00140108c331b1a001457b8dea804300340028017029a) (ReplayFast.packedGroup 6 0x3422051c00319a9027e0018d04813b000c68140978006342a04ac00319ed021e0018ce08103000c712407f8006368203cc003188101de0018e1e80cf000c6e8406180062ef202bc0031c4d01460018d948097000c68d403f800636b201ec003183d00ee0018db28063000c5af4029800630ea010c003185d006e0018ada800b320c001c02900360f3c0028085001a008403b8395040201445a282531b12006c0108077236a1ed438e909101e60f3c00e8395218e0fec8dc850d040207640288005010a000c06c82e517260d142bb809480430014042832a8037000c0028aef04b500160028c810052008412d803100360014001823b1b4500c6018802180ee008400d8005065607e406d8d84806300f412d4021804200a60028003002636a2010c02900ee006c00283d1004200741818da2805301dc010801b000a000c1e080bf1b5603346c240218006402c12d401b8042000c0098d23003600a400e83d1072a431c04383fb01e600c47a1810e8063000c0098d23010e08cc68a402980fe008600d802100ee00740028208804300c405a80208037006c014803b007e347c01e80031fa603cc0098d131a4634740fc81fd20fa0fec59c8cbc807f006c0148c02807b48f4001403b803600a4001900b180500a601880030042402c0098c270062000c010900b00520f4460e8c211846134405440298006004c03283e509f200c401080030782023c2ae81e904d211840ea8011007e00a40cd848721b100a6001826908c200c401081e903aa068c22f855d09f20f040478569102e0c2420880a321ba08fc921401b813e000c01880212016307400180310042402c0098c270036000c2b48817006200840e1900b011e0f440548c211586137461481e90b7e397412e803b22e5006e001806500f1000e0028da70036000c57b8076803701dc1ca800300ee00a404b801a8053000c1e88de500ed008e65e84590165006e0188319156e31ea001c01b00ee000c0148023156e02740bb80608053008c0258db7007a362c0148d7a80972adc011803d001a0c4c1e891bb21f600043d980ef0e4e05a201ec00d1a3d008e0868023072a02340458ab715ca017401e80b100ad00f668e817704c9008e1ca808d0116087c55b8ea100ba36dc11a80811a3d000e03b8ab70036000c10f800d0046308a001cc1700ee2adc00d8c230006008e5f381771805000e03b8395003601dc55b8ffb00ce308c01e8c2117ce1144832804b00461ed4613873f0f2a0dc41b6820700060fec6fe8bf5026a037475c8fe880cf305c03b8ffb156e02d41ca8c0300ce2f9a05ac08f145d01fe0188d1680af19b405a402989be039200dc01b00ae01dc5938139072a00340c5809f0a22001478d825b190200040408e711d81006e03b825b00fe023404f818b23e2043404280310cda041400d81d91d320204640830f07961ee40144081a47603c203fc057027101de00280311b25015e22d805707be038c12d406787a21d041f6800100ce1eca02bc1ff00ae00c40408005185a30e4593817917d5019e3938067208a0d9202bcae504b500ce7688ec3249900c602b8013000a369c0198031001a01fc04f4033a04e02ec66180770062001402b80130066034a05dc031023501fe0028cc3017601fc6d140bb800a00c46ba409d801a027a018c057002605ac00280851902027400280570176039c89b801307a2467c04f80cf099e00c46c240e7800a1d2204ed00104b5015e66180051b46015c18e407f83be039a02bc005079e0274042800d013e015c60e8221233d015e02b8aef0139015e04e8085079e003404f807f01a6467c02b90d71bad01fe04e807d1d3a0214006807f03b20f3c04f80e901da170c3a58d8c81d3003404f8d71064a375a069c00d013e30b46198bb7188d027609c8f4b0139033e04783970e8e3c0c8fe846523422f14101832117f9027618e816b019e027c006808f1cc2033c07484d1000a027c0069137013a1ed4834838d01f630fc6c2409d800a027406940fb83863112074c0cf013e03a4002800d013b02ec04e40e9a24e1ed4069cf151d2219b410c40cf81a600140678dd9195e38dc1e88bb71bf5033e00280d309be0f3c0748dd7195a449c06788250f6a1ecc7188cfd0e3a1c9c8088e81024200048289055188d03a607680e881e3001466940d381e200146578e3701a6400462440d3800a0f440698dfa81e3400407440ed879e137c1f787b51e2a3e4400283751b0903a61e7800504b6467c05d8da681cf456438e87b509be0fbc1cd839d22b2040c2b740bd8e4e02f2072c1dd176e041418540e387860a3a06dc32f0329018e881812300c5036600e906914b6464a028c01d00a1030e2ae91c68183170c017405d8222455402e83a901c902fe34085bf014502ee0f08d8481730eec20d87d48163041407f8cbc815333141c9903c8147157490c409d9d363072018c1e1006102560518d908113079c926900301c60a3a041c45124110166288835d010627dc02c89b081070d742888a1c80ff00b41a9803e80e73bf40fc87f907ce0e22037c02d02aa06441064049820a1354024405f88ce03b2024c12d0fa64942020c10703b60154391872109963a3402040319e820e840184041820e459c5a88300801b00340108037008213f402f40418042003401b839709fa3c0c0748f49082e))) (q (q (ReplayFast.packedGroup 6 0x10c167807700ce045404a809f03be048c27880d701260bcc16f8787008d010e02b802b19860e5c000801b009e006403280910026016c08480b3017632f40ef80fd00aa1c6c2b187271bee07c420b8df300860b9a02dc0570056330c00c801b0026000402d80df0162021c5da81df012e456427886a3034d016e07680fb013a017c0ef805a80af01fc0258013022e015c00d800100560e5c0198154803700ac1cb801b135e00aa00dc0610056006c237801900ca024408f82aa80c300f400083810055006e00f802a8033012c00c804f0056004c00d815502b20184237811f00d2045404a81e10246035c0498f4680d3006400d8155009e056403480618056004c03081e100aa1c6c01587271986084403b406981be028a030ccc301d9017e07980f5013a0eec20740578056014e661803e803700ac00081550032006c081846f009e004c89b8053022a01840f0809922b20eac391872101721e0c3a88057090a064411c405380560e5c00081550032006c081846f009e004c89b803302ae05a40a28099075602e4345810d066619a40298121024e105c04d805f1be602ac1658271018a0ab417c8a3113d21df415c8727019637dc2d387328067040c237804f03c219b48ac822f0e461c8409087831d1a017c16582fb02e2054200dc001007e05bc0154019805600041ef8019027201a4019401980020f7c00d803300360064237811f00560e5c20b80d51be602940534069877e0f7c044401b803211bc009802b226e00041cb841701363d244d78df301560eac7a38155029605340a9801b00f209c406280b901e619b41eb802502361a2c1998053024204ac0938b3505960ab417c89e914621df415c8727019601a43398732817302fc1bf4099872e09ac1bb824f0abd006600083df0032026401980f0813300041ef835b0055007e1cb8cc3135e03c200cc0010056105c59c80f109d602e2000c04b01d60324027802b1986007c00c80010332069200cc02b1986004c05880ed01be0452000c02b198604b41b4803f09aa0e8c073871b0e9a1f3400c817d02fe3a4c00082b50cd60262073c7272436068200fc02b1e920ea420b8df3072e032402780650136058c05580f3018a01140238011003e02447f187290e3a46bc02a40c98056105c756803c813310142574053858e4052015c05100fe004c015806500a6488c00640538056013c0738099003a004c02983c701920e448c881090516064a073c02b002606aa04cc02b002606ac01283d7003a014c1c880c923220262064c0c9020d014e009802b00a603261c89191043502fe21581ac814b0314815409f859e01dc5da805680a700740278109020e014c0c94099821e042406480ec80bb013c0bb81591fbd016603283d703c900ae015800d0056023401e402f8216023c182813b1c7637f2015c051002600ac017803d022e07fc02c84f10d46086c0aa803f0ac6463c3f7814900fd01660aa803700061a2c1ac80e914f500be01e802b07be00bc019c563040e079c019402f842600f2015c013005e00f4015805d00b2043c08480b1020e03b4125815480b3012c032805d02ba05dc04c809f017e039c07c805902a9026602e815519e2029404c911f16aa021a052ccf102aa01940ae817701f601660ee805880bb2ce41fd805d021e042408380ed025a13540aa810502da44d202ec04b0222026c052827100ba02fc073851102aa0cbc0ee81050cda102c8b3405d96720fec02e815482eb0b040c6405d80ba041404c9005026f0094033405d80ee06541c887290a22418a015c065011601740aa817702ba04dc2de84ff00561a2c51280e9033e03b209bc065011601740f382611da100be209802f007a047413e8f6d006e04dc27b84990dce111a017c065082605d40ae8177007a047413e802f0d6a06bc1c680a303120424288835d144d062601786b520ae0f0c08e807f015e09c40ec8b970e521cac3bf87a3093e14940c4849d0cba055400180f705fd06be08e8413015e0a9416090311ca6458c0c441ad8d4616f41ef85b30372082c1a38639178106ae032922282ef090c0bb40e98cce19b407441a98a2201420d3c56302921c6a0d2c0f50139014e8d281210296036c08a83d7004a014c0aa41a1a02a02520cfc6690219054656f8b5102a10676111833c833707442359037043a083205ec7d70179066607c81030265065603b8bd101cd064e08a8fe10161064609082cb00bd063e02687292089062e01290d48307114c0c140bd87ba02f20c4c3b7062106160d08fce81870f14061418387ba0c1a0bcc121234a03820bbc0e1016d05d623082248007000c10240a1800602820acc00302b105ae0018b0c82d3000c5ec41658006392a0abc00317b505560018d8682a7000c56a414f8006314a0a6c00315b1052e0018c50828f000c6af414580062f520a1c00316b104fe0018b5c8273000c606413380062fea08dc00318a9046600184e4822f000c6d841158006388a087c0031c8904360018e4c8213000c6ae41078006377a080c0031b9103fe0018de081f7000c6ed40f180063132076c0031c7d03a60018e4281cf000c71e40e58006313a071c003174903760018ba881b7000c70940d98006380a069c0031a81033e0018e14819b000c72040bf8006377205dc0031a5502ce0018d588163000c68340a98006) (ReplayFast.packedGroup 6 0x4016800b001e02140068003023e01bc0aa8011002a076c04d80ab04e200fc00480f3065e028439187211e5a1e0c3a882f505fe190c07582cb065e076c08f80d101e613540e58181024204bc0948b0b05a20ebc3bc807b0e6e07c406582b90451000e0008085001a012c00780030226028a001c03b001600440aa800f000a005c07980030e36424401e4003801600f400b800f000603cc84887230e423cb43a880eb0f3e39b4000800f02aa004419780f3005a3fac5c38093000e08c426780ab037e44340228447071a2c4c03f401780120142001c46f02aa003c0798011001600240008085001a00b42508297156e036c61880d301c60374067802905e20cbc00b800300aa07c40fa81f70cce1c8c38d872117663cb43cf87510242072c0bd8f3305720e3408c87e301b21c640138c9a802b002c01e400f80120144005803d003205540088001001e02bc053801500360cbc55b81db003a09c412f82cb027a07c400b401b80020214006804a80330004042800d0096000455b8085001a002c7a180a701260a5c00c80e50266006c736874d02aa0564092800b02820d1408d401b82b23faa00cc001156e02147a180a701260a5c004801d003644541a28019012d006e0008ab7052e03aa00cc0370071004600080850435003e0008085001a05ac0aa400b8002002c5778ab680170024000800b001e2bbc06d400f80020214006807d006a15a406c80cf06ba170c0d48533232d002e847800080133ab40008085001a014c0058df3072e143484a803d0436045c0ef8008801700f41cb8001010a086c009811700a601040aa40098096045c01d8103038900160ed803c80030004002400383be003a000c003002207fc00080ea8007002401f40018006409c004803f0006006c2508019000201947508f9301de022c07f8087020215441af81372049000e00d83db003200040048003029e03c40108551073202d46618133027200a422c835f14261fbc0aa81590512057c170800a80370024001801f0036087c00c80010012000c0a780f100520e640068133004a04e200dc21f00120034028801b025a05e4059401b8046006c1cc802a8037008c017811d003500be00c800100120334012809c80370194250821f001a057400c85690002055400d80a901ee170c4fc402380320d7c10f800d00020024059814716c2008a015c009000203340aa801b80320cbc00d402588b207b200dc1dd003237fc05e875a8033045c004803f000648f401e40098022006c0468155001204140254009809600248ca801a801714448f640098222002c051802f003601dc1ee806508a6002409182490032079c087815d09aa20b44d5817f0f9a00aa005c08b00350026012800907ba002c012402fa016006a015c2eb1d25006e03b821b03f20f7400d802b005e4154090806b0e523c54019402f8056086c03b81551dfa003403987ef017a02da015c01b16ee045a00dc21b00ee055400d8efd001a01cc3f781831979006e00c81550056086c00d810e8057086c03b802f0e523c540158031016200ce77e81548063000401584a100ee086c017872d0fb60f7409a8079018100be808800d01c100ae10d81550ad2006e7cb801a804b114c2a883dd031e09b400387432419006e03b804b00920064075400b80163c8200cc117002215740f5800100ca006c8058f4b0032066c61a85d90bca147c06140198032004403280251e9639ec805803705b500960d18f4b07f22b9c278815b1cf605cc061401b96ee004200cc011011a0032008c0030079003e02a8e692169000e03b8011001e000c0328019006200fc03f8051003a016c025802f2446028c92e81e901fa04d43d087a70e7e1cc4723819700d90066008800f072e3b1400d803f00fe045c025845106c200940568fe28023003c01f80eb00fe004402580df0146055400c8051072e3b1401981168033003c01f807f0022012c03090a2802303ac03f8361001e00fc0a1813f00620f740008003043e073c0328167003600bc27981c300a2028c1c68529228e007491187a103d215743ca804d030a0dbc03885550aa614cc1fd83fd0e2e1ccc06389ef08ea27cc61a8011220e20a413c400f800602d41cc800f009e0564848871b00be01fa007ccc300a1000e006800f000601fc1b4802b043600ec02380570031000e006804f00ca0244021800f003a11bc1cc84130782018c012839100b20f5c2758b9308b6444c07987fd00060d647ef91a71fb61e844e286011bda0e1202cc063004a007402c805c80c70da4015808100ce0b3c0318cd280af0da40158103033a01d2023c369005601a46914043808e003c84b805700ce010c0834057a1d21c6c393813100ad011e007804701060da401581df02c9020e0078369005603fa023c00f21d21c7c7528369005605946718080801f0194027800d012201443a38397082e003c0238175015501e622891b280ef000401d405ba0a2016c38d4069968a0cf202dc7af0e4e0f7402d40618e36017e3cf925c80b71354228812d010616548174057800205940fc8df71b4d010e0c58ce28033058441b40018026045c000802b0032003489b8e64803303ac06481550032061c051401b882e00340478397240237cc77f80c501550066000921f0055000600d804f003201940488013000200ac1cb8cc300ae)) (q (ReplayFast.packedGroup 1 0x1401e8aef156e105c02840058002021410d800307f6076c8ac871f1d4a105c02891f12165000e00480010006004c55b805080070004042800d0096) (ReplayFast.packedGroup 0 0x4001804a800300340428000800705540028413000500160018001007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29805 : (runProg 6 (evenMask 217) (s29805,get4 s29805 0) p29805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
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
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h18 h38 h52 h56 h68 h74 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u76 := (R u108 (R u74 (R u68 Z606 68) 74) 108)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1175 85),Z5085,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2138 u44 44),Z6930,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2954 57),(R Z7721 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z382,(R Z4120 u76 76),Z382,Z382⟩,⟨(R u27 Z1367 27),Z5751,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2353 u38 38),(R (R (R Z7086 u18 18) u82 82) u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3198⟩,⟨⟨Z685,Z4444,Z685,Z685⟩,⟨Z1553,(R Z6140 u104 104),Z1553,Z1553⟩,⟨(R u57 Z2490 57),(R Z7369 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3315⟩,⟨⟨(R Z803 u8 8),Z4688,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1775,(R Z6464 u104 104),Z1775,Z1775⟩,⟨Z2797,(R (R Z7511 u18 18) u82 82),Z2797,Z2797⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1202,Z5276,Z1202,Z1202⟩,⟨Z2181,(R (R Z6953 u18 18) u82 82),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7771 u99 99) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4188,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1390 91),(R Z5848 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z7132,Z2382,Z2382⟩,Z3240⟩,⟨⟨Z724,Z4508,Z724,Z724⟩,⟨(R u91 Z1591 91),(R (R Z6293 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2592 u82 82),(R (R Z7408 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3376⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4758 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1885 37),(R Z6534 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2834,(R (R (R (R Z7531 u18 18) u82 82) u99 99) u104 104),Z2834,Z2834⟩,Z3644⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u76 76),(R Z3988 u8 8),(R (R u68 (R Z189 u66 66) 68) u76 76),(R (R u68 (R Z189 u66 66) 68) u76 76)⟩,⟨Z1235,(R Z5412 u56 56),Z1235,Z1235⟩,⟨(R u108 Z2266 108),(R (R Z7001 u99 99) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3110 57),(R Z7806 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4276,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),(R (R Z6047 u18 18) u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,Z7297,Z2427,Z2427⟩,Z3274⟩,⟨⟨Z752,Z4572,Z752,Z752⟩,⟨Z1631,Z6345,Z1631,Z1631⟩,⟨(R u52 Z2657 52),(R Z7445 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3446⟩,⟨⟨(R u52 Z1007 52),(R Z4827 u8 8),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1939 101),(R Z6581 u99 99),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7559 u18 18) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4044 u8 8),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5550,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),Z7058,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3161⟩,⟨⟨Z650,Z4352,Z650,Z650⟩,⟨Z1509,Z6081,Z1509,Z1509⟩,⟨Z2451,(R Z7335 u104 104),Z2451,Z2451⟩,Z3298⟩,⟨⟨Z774,Z4628,Z774,Z774⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6377 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),(R Z7467 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3551⟩,⟨⟨Z1115,(R (R Z4900 u8 8) u56 56),Z1115,Z1115⟩,⟨(R u101 Z1999 101),(R Z6625 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2935 121),(R Z7665 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3839,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1180,Z5156,Z1180,Z1180⟩,⟨(R u108 Z2145 108),Z6936,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2974 121),(R Z7738 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z390 68),Z4140,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u27 Z1377 27),(R Z5770 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,(R (R Z7092 u18 18) u82 82),Z2367,Z2367⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z694 u10 10),Z4460,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1560 27),(R (R Z6238 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),(R Z7375 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3321⟩,⟨⟨Z811,Z4700,Z811,Z811⟩,⟨Z1789,Z6489,Z1789,Z1789⟩,⟨Z2802,(R (R (R Z7516 u18 18) u82 82) u94 94),Z2802,Z2802⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1222 u8 8),(R Z5309 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2197 108),(R (R Z6958 u18 18) u82 82),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7782 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u74 Z508 74) u76 76),Z4216,(R (R u74 Z508 74) u76 76),(R (R u74 Z508 74) u76 76)⟩,⟨Z1394,(R Z5863 u56 56),Z1394,Z1394⟩,⟨Z2394,(R Z7139 u99 99),Z2394,Z2394⟩,Z3257⟩,⟨⟨Z731,Z4524,Z731,Z731⟩,⟨(R u91 Z1598 91),Z6304,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2600 52),(R Z7425 u99 99),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3384⟩,⟨⟨(R u27 Z945 27),(R Z4766 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),(R Z6539 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2841,(R (R (R Z7537 u18 18) u82 82) u99 99),Z2841,Z2841⟩,Z3661⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4004 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1240,(R Z5460 u56 56),Z1240,Z1240⟩,⟨(R u108 (R Z2273 u76 76) 108),(R Z7007 u99 99),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨(R u57 Z3123 57),(R Z7811 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4292,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1429 91),(R Z6060 u94 94),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2432,Z7304,Z2432,Z2432⟩,Z3283⟩,⟨⟨Z757,Z4585,Z757,Z757⟩,⟨Z1642,(R (R (R Z6358 u18 18) u82 82) u94 94),Z1642,Z1642⟩,⟨(R u52 Z2667 52),Z7451,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3463⟩,⟨⟨(R u85 Z1070 85),(R Z4857 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1958,(R Z6605 u104 104),Z1958,Z1958⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7644 u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4060 u76 76),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5585,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z7068 u18 18) u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3174⟩,⟨⟨(R Z665 u69 69),Z4384,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1513,Z6098,Z1513,Z1513⟩,⟨(R Z2460 u44 44),(R Z7347 u94 94),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3302⟩,⟨⟨Z778,Z4644,Z778,Z778⟩,⟨Z1712,(R (R Z6390 u18 18) u82 82),Z1712,Z1712⟩,⟨Z2753,Z7478,Z2753,Z2753⟩,Z3570⟩,⟨⟨(R u85 Z1125 85),(R Z5010 u76 76),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6890 u94 94),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2941 121),Z7680,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1184,(R Z5179 u56 56),Z1184,Z1184⟩,⟨(R u108 Z2155 108),Z6941,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),(R Z7743 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z403 u104 104),Z4156,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u91 Z1381 91),Z5782,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2373,(R Z7109 u99 99),Z2373,Z2373⟩,Z3211⟩,⟨⟨(R u74 Z702 74),Z4476,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1570 27),(R Z6258 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2553 52),Z7390,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3337⟩,⟨⟨Z818,(R Z4716 u56 56),Z818,Z818⟩,⟨(R u52 Z1821 52),(R (R Z6498 u94 94) u99 99),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2806,(R (R (R Z7521 u18 18) u82 82) u94 94),Z2806,Z2806⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5371,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2251 108),(R Z6982 u94 94),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u52 Z3070 52),(R Z7788 u99 99),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z512,Z4232,Z512,Z512⟩,⟨(R u27 Z1398 27),Z5930,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,(R Z7144 u99 99),Z2406,Z2406⟩,Z3262⟩,⟨⟨Z735,(R Z4540 u56 56),Z735,Z735⟩,⟨Z1621,(R Z6313 u99 99),Z1621,Z1621⟩,⟨(R (R Z2644 u99 99) u116 116),Z7431,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3390⟩,⟨⟨(R u91 Z970 91),(R Z4778 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1896 101),Z6552,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2855,(R (R (R Z7543 u18 18) u82 82) u104 104),Z2855,Z2855⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4020 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1244,Z5488,Z1244,Z1244⟩,⟨(R u37 Z2278 37),(R Z7013 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3138 121),Z7835,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z618,Z4308,Z618,Z618⟩,⟨(R Z1473 u21 21),(R Z6067 u99 99),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2437,(R (R Z7310 u18 18) u82 82),Z2437,Z2437⟩,(R Z3290 u56 56)⟩,⟨⟨Z761,Z4596,Z761,Z761⟩,⟨Z1652,(R (R Z6364 u18 18) u82 82),Z1652,Z1652⟩,⟨(R u37 Z2703 37),(R Z7456 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3472⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4885 u8 8) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1962 37),(R Z6609 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2924 57),(R (R Z7652 u99 99) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3746⟩⟩,⟨⟨⟨Z334,(R Z4088 u76 76),Z334,Z334⟩,⟨Z1307,Z5716,Z1307,Z1307⟩,⟨Z2332,(R Z7073 u99 99),Z2332,Z2332⟩,Z3180⟩,⟨⟨(R Z670 u69 69),Z4404,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1519,(R (R Z6116 u18 18) u82 82),Z1519,Z1519⟩,⟨(R u108 Z2467 108),Z7356,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3307⟩,⟨⟨Z787,(R Z4657 u56 56),Z787,Z787⟩,⟨(R Z1735 u38 38),(R (R Z6396 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7501 u18 18) u82 82) u94 94),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3578⟩,⟨⟨Z1148,(R (R Z5038 u56 56) u76 76),Z1148,Z1148⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6899,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2946,(R Z7695 u94 94),Z2946,Z2946⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1190 85),(R Z5188 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R (R (R Z6948 u18 18) u82 82) u94 94),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2982 121),Z7754,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4172,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1385 91),(R Z5819 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2378,(R (R Z7119 u94 94) u99 99),Z2378,Z2378⟩,Z3232⟩,⟨⟨(R u74 Z710 74),Z4492,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1584 91),Z6270,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2588 u116 116),(R (R (R Z7402 u18 18) u82 82) u99 99),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3343⟩,⟨⟨(R Z825 u76 76),Z4732,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨(R u37 Z1878 37),(R Z6512 u94 94),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2827 u56 56),(R (R Z7526 u18 18) u82 82),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3891,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1231,Z5398,Z1231,Z1231⟩,⟨(R u108 Z2257 108),(R Z6992 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3097 108),(R Z7795 u99 99),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u27 Z532 27),Z4252,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u27 Z1402 27),Z6042,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2416,(R Z7150 u104 104),Z2416,Z2416⟩,Z3267⟩,⟨⟨Z747,Z4556,Z747,Z747⟩,⟨Z1627,Z6325,Z1627,Z1627⟩,⟨(R u52 Z2650 52),(R Z7438 u94 94),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3437⟩,⟨⟨(R u91 Z980 91),(R Z4802 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6570 u99 99) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2887,(R (R Z7554 u18 18) u82 82),Z2887,Z2887⟩,Z3692⟩⟩,⟨⟨⟨Z287,(R (R Z4033 u8 8) u56 56),Z287,Z287⟩,⟨Z1251,Z5506,Z1251,Z1251⟩,⟨(R u37 Z2291 37),Z7025,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z642,Z4328,Z642,Z642⟩,⟨Z1503,(R Z6071 u104 104),Z1503,Z1503⟩,⟨Z2444,(R (R Z7315 u18 18) u82 82),Z2444,Z2444⟩,Z3294⟩,⟨⟨Z770,Z4612,Z770,Z770⟩,⟨(R Z1656 u94 94),(R (R (R Z6369 u18 18) u82 82) u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u101 Z2729 101),(R Z7462 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3539⟩,⟨⟨Z1095,(R (R Z4894 u8 8) u56 56),Z1095,Z1095⟩,⟨(R u37 Z1972 37),(R Z6619 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),(R Z7658 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3752⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4104 u76 76),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1355 u82 82) u94 94),(R Z5747 u56 56),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2345,Z7080,Z2345,Z2345⟩,Z3187⟩,⟨⟨Z675,Z4420,Z675,Z675⟩,⟨Z1523,(R Z6134 u99 99),Z1523,Z1523⟩,⟨(R u108 Z2474 108),(R Z7364 u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3311⟩,⟨⟨Z796,Z4672,Z796,Z796⟩,⟨(R Z1761 u66 66),(R Z6458 u99 99),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2790,(R (R Z7506 u18 18) u82 82),Z2790,Z2790⟩,Z3593⟩,⟨⟨Z1158,(R Z5069 u56 56),Z1158,Z1158⟩,⟨Z2112,(R Z6923 u99 99),Z2112,Z2112⟩,⟨(R u57 Z2950 57),(R (R Z7702 u94 94) u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1176 85),Z5095,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6932 u18 18) u82 82),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2955 57),(R (R Z7733 u99 99) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z384 68),Z4124,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨(R u27 Z1368 27),Z5760,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2354 u38 38),(R (R (R Z7087 u18 18) u82 82) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3201⟩,⟨⟨Z686,Z4448,Z686,Z686⟩,⟨(R u27 Z1554 27),Z6145,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2493 57),(R Z7371 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3316⟩,⟨⟨Z805,Z4692,Z805,Z805⟩,⟨Z1786,Z6469,Z1786,Z1786⟩,⟨Z2799,(R (R (R Z7512 u18 18) u82 82) u94 94),Z2799,Z2799⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,(R Z5294 u56 56),Z1203,Z1203⟩,⟨(R Z2193 u44 44),(R (R Z6954 u18 18) u82 82),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7773 u99 99) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4192,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1391 91),(R Z5849 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,Z7134,Z2388,Z2388⟩,Z3245⟩,⟨⟨Z726,Z4512,Z726,Z726⟩,⟨(R u91 Z1592 91),(R (R Z6294 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7409 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3378⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4761 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6536 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2837,(R (R (R Z7533 u18 18) u82 82) u99 99),Z2837,Z2837⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),(R Z3992 u8 8),(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨Z1236,Z5415,Z1236,Z1236⟩,⟨(R u108 Z2270 108),(R Z7003 u99 99),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3112 57),(R Z7807 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4280,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),(R (R Z6048 u18 18) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,(R Z7298 u99 99),Z2429,Z2429⟩,Z3276⟩,⟨⟨Z753,(R Z4576 u56 56),Z753,Z753⟩,⟨Z1632,(R (R Z6353 u18 18) u82 82),Z1632,Z1632⟩,⟨(R u52 Z2661 52),Z7447,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3449⟩,⟨⟨(R u68 Z1021 68),(R Z4838 u8 8),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1940 101),(R Z6593 u99 99),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7564 u18 18) u82 82),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4048 u8 8),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5568 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R Z7059 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3170⟩,⟨⟨Z654,(R Z4356 u56 56),Z654,Z654⟩,⟨Z1510,Z6082,Z1510,Z1510⟩,⟨Z2455,Z7340,Z2455,Z2455⟩,Z3299⟩,⟨⟨Z775,Z4632,Z775,Z775⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6378 u18 18) u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7474,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3563⟩,⟨⟨(R (R Z1117 u18 18) u21 21),(R Z4906 u76 76),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z2000 101),(R Z6627 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2936 121),Z7673,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1181,(R Z5168 u56 56),Z1181,Z1181⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6937 u99 99),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2975 121),(R Z7739 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u68 Z391 68),Z4144,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u91 Z1378 91),Z5773,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,(R (R Z7093 u18 18) u82 82),Z2368,Z2368⟩,(R Z3208 u94 94)⟩,⟨⟨(R u74 Z698 74),Z4464,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1564 27),Z6245,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,(R Z7376 u104 104),Z2537,Z2537⟩,Z3322⟩,⟨⟨Z812,Z4704,Z812,Z812⟩,⟨Z1791,(R Z6494 u94 94),Z1791,Z1791⟩,⟨Z2803,(R (R (R Z7517 u18 18) u82 82) u94 94),Z2803,Z2803⟩,Z3615⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3880,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5320,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2203 108),Z6972,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7784 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u76 76),Z4220,(R (R u74 (R Z509 u66 66) 74) u76 76),(R (R u74 (R Z509 u66 66) 74) u76 76)⟩,⟨(R u27 Z1395 27),(R Z5869 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2398,(R Z7140 u99 99),Z2398,Z2398⟩,Z3258⟩,⟨⟨Z732,Z4528,Z732,Z732⟩,⟨Z1606,(R Z6305 u94 94),Z1606,Z1606⟩,⟨(R u52 Z2604 52),(R Z7426 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3385⟩,⟨⟨(R u27 Z954 27),(R Z4769 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1892 101),(R Z6540 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2842,(R (R (R Z7538 u18 18) u82 82) u99 99),Z2842,Z2842⟩,Z3663⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4008 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1241,Z5461,Z1241,Z1241⟩,⟨(R u108 (R Z2274 u76 76) 108),(R Z7008 u99 99),(R u108 (R Z2274 u76 76) 108),(R u108 (R Z2274 u76 76) 108)⟩,⟨(R u121 Z3132 121),(R Z7815 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R Z589 u4 4) u10 10) u44 44),Z4296,(R (R (R Z589 u4 4) u10 10) u44 44),(R (R (R Z589 u4 4) u10 10) u44 44)⟩,⟨Z1447,Z6062,Z1447,Z1447⟩,⟨Z2433,Z7306,Z2433,Z2433⟩,(R Z3285 u56 56)⟩,⟨⟨Z758,Z4587,Z758,Z758⟩,⟨Z1649,(R (R Z6361 u18 18) u82 82),Z1649,Z1649⟩,⟨(R (R u52 Z2670 52) u56 56),Z7452,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3465⟩,⟨⟨(R u85 Z1073 85),(R Z4863 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1959 37),(R Z6606 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2915 57),Z7647,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3724⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4068 u76 76),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5616,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),Z7070,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3175⟩,⟨⟨(R Z666 u69 69),Z4388,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1515,Z6110,Z1515,Z1515⟩,⟨(R u108 Z2462 108),(R Z7351 u94 94),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3303⟩,⟨⟨Z780,Z4648,Z780,Z780⟩,⟨Z1726,(R (R Z6392 u18 18) u82 82),Z1726,Z1726⟩,⟨Z2771,Z7481,Z2771,Z2771⟩,Z3572⟩,⟨⟨(R u85 Z1131 85),(R (R Z5017 u56 56) u76 76),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6892 u99 99),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z7688 u94 94) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1186 85),Z5180,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6944,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2979 121),(R Z7745 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,⟨(R u91 Z1382 91),(R Z5783 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,(R Z7110 u104 104),Z2374,Z2374⟩,Z3219⟩,⟨⟨(R u74 Z704 74),Z4480,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1571 27),(R Z6261 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2555 52),(R (R Z7399 u18 18) u82 82),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3339⟩,⟨⟨Z819,(R Z4720 u56 56),Z819,Z819⟩,⟨(R u52 Z1824 52),(R (R Z6500 u94 94) u99 99),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2819,(R (R (R Z7522 u18 18) u82 82) u99 99),Z2819,Z2819⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1228,Z5372,Z1228,Z1228⟩,⟨(R u108 Z2252 108),(R (R Z6983 u94 94) u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3075 u44 44),(R Z7789 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u27 Z518 27),Z4236,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),Z6030,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2407,(R Z7146 u104 104),Z2407,Z2407⟩,Z3263⟩,⟨⟨Z738,Z4544,Z738,Z738⟩,⟨Z1622,(R Z6314 u99 99),Z1622,Z1622⟩,⟨(R (R Z2645 u99 99) u116 116),Z7432,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3432⟩,⟨⟨(R u91 Z971 91),(R Z4782 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),Z6558,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2856,(R (R (R Z7544 u18 18) u82 82) u104 104),Z2856,Z2856⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4024 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1245,Z5489,Z1245,Z1245⟩,⟨(R u37 Z2285 37),(R Z7014 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),Z7836,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z621,Z4312,Z621,Z621⟩,⟨(R Z1496 u94 94),(R Z6068 u99 99),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2438,(R (R (R Z7311 u18 18) u82 82) u99 99),Z2438,Z2438⟩,Z3291⟩,⟨⟨Z764,Z4600,Z764,Z764⟩,⟨(R Z1653 u94 94),(R (R (R Z6365 u18 18) u82 82) u99 99),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u37 Z2712 37),(R Z7458 u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3475⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z4887 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R Z6612 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2925 57),(R Z7654 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3747⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4092 u76 76),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1330 u10 10),(R Z5734 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2336,(R Z7074 u104 104),Z2336,Z2336⟩,Z3181⟩,⟨⟨Z671,(R Z4408 u56 56),Z671,Z671⟩,⟨Z1520,Z6122,Z1520,Z1520⟩,⟨(R u108 Z2468 108),Z7357,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3308⟩,⟨⟨Z789,(R Z4660 u56 56),Z789,Z789⟩,⟨(R Z1737 u38 38),(R Z6449 u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z7502 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3579⟩,⟨⟨Z1154,(R Z5049 u76 76),Z1154,Z1154⟩,⟨(R u57 Z2067 57),Z6917,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),(R (R (R Z7697 u94 94) u99 99) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3864,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1193,(R Z5189 u56 56),Z1193,Z1193⟩,⟨(R u74 Z2161 74),(R (R Z6949 u18 18) u82 82),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2998,Z7757,Z2998,Z2998⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4176 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1387 91),Z5829,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2379,(R (R Z7120 u94 94) u104 104),Z2379,Z2379⟩,Z3233⟩,⟨⟨Z712,Z4496,Z712,Z712⟩,⟨(R u91 Z1585 91),Z6273,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R (R Z7403 u18 18) u82 82) u104 104),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3372⟩,⟨⟨(R Z826 u76 76),(R (R Z4744 u8 8) u76 76),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨(R u37 Z1879 37),(R Z6513 u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2829 u56 56),(R (R Z7528 u18 18) u82 82),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z177 68),(R (R Z3976 u8 8) u76 76),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1232,(R Z5399 u56 56),Z1232,Z1232⟩,⟨(R u108 Z2260 108),(R Z6993 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3100 u116 116),(R Z7796 u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u91 Z550 91),Z4256,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z6044,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R Z7151 u104 104),Z2418,Z2418⟩,Z3268⟩,⟨⟨Z749,Z4560,Z749,Z749⟩,⟨Z1628,Z6328,Z1628,Z1628⟩,⟨(R u52 Z2651 52),(R Z7439 u94 94),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3439⟩,⟨⟨(R u91 Z982 91),(R Z4803 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1936 101),(R (R Z6571 u99 99) u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2889,(R (R Z7555 u18 18) u82 82),Z2889,Z2889⟩,Z3694⟩⟩,⟨⟨⟨Z289,(R (R Z4035 u8 8) u56 56),Z289,Z289⟩,⟨Z1252,Z5507,Z1252,Z1252⟩,⟨(R u101 Z2304 101),Z7029,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3155⟩,⟨⟨Z643,Z4332,Z643,Z643⟩,⟨Z1504,(R Z6072 u104 104),Z1504,Z1504⟩,⟨Z2445,(R (R Z7317 u18 18) u82 82),Z2445,Z2445⟩,Z3295⟩,⟨⟨Z771,Z4616,Z771,Z771⟩,⟨Z1657,(R (R (R Z6370 u18 18) u82 82) u104 104),Z1657,Z1657⟩,⟨(R u101 Z2732 101),(R Z7463 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3545⟩,⟨⟨Z1109,(R Z4896 u8 8),Z1109,Z1109⟩,⟨(R u37 Z1973 37),(R Z6620 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),(R Z7661 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3754⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R Z4108 u56 56) u76 76),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1362 27),(R Z5748 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2348,(R (R Z7083 u18 18) u82 82),Z2348,Z2348⟩,Z3192⟩,⟨⟨Z679,Z4424,Z679,Z679⟩,⟨Z1524,(R Z6136 u99 99),Z1524,Z1524⟩,⟨Z2477,(R Z7365 u99 99),Z2477,Z2477⟩,Z3312⟩,⟨⟨(R Z798 u8 8),Z4676,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1762 u66 66),(R Z6459 u99 99),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2792,(R (R Z7507 u18 18) u82 82),Z2792,Z2792⟩,Z3595⟩,⟨⟨Z1168,Z5072,Z1168,Z1168⟩,⟨Z2117,(R Z6924 u104 104),Z2117,Z2117⟩,⟨(R u57 Z2951 57),(R (R Z7703 u94 94) u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3835,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1177 85),(R Z5098 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6934,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2956 57),(R Z7735 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z385 68),Z4128,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u27 Z1369 27),Z5767,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2355 u38 38),(R (R Z7089 u18 18) u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3205⟩,⟨⟨Z687,Z4452,Z687,Z687⟩,⟨(R u27 Z1558 27),Z6233,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),(R Z7372 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3317⟩,⟨⟨Z806,(R Z4693 u56 56),Z806,Z806⟩,⟨Z1787,Z6473,Z1787,Z1787⟩,⟨Z2800,(R (R (R (R Z7513 u18 18) u82 82) u94 94) u99 99),Z2800,Z2800⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1206,Z5296,Z1206,Z1206⟩,⟨(R Z2194 u44 44),(R (R Z6956 u18 18) u82 82),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7774 u99 99) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),Z4200,(R (R u74 (R Z506 u66 66) 74) u76 76),(R (R u74 (R Z506 u66 66) 74) u76 76)⟩,⟨(R u91 Z1392 91),Z5851,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,Z7135,Z2389,Z2389⟩,Z3247⟩,⟨⟨Z728,Z4516,Z728,Z728⟩,⟨(R u91 Z1596 91),(R (R Z6296 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,(R (R Z7410 u18 18) u82 82),Z2594,Z2594⟩,Z3380⟩,⟨⟨Z936,(R Z4762 u8 8),Z936,Z936⟩,⟨(R u101 Z1889 101),(R Z6537 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2839,(R (R (R Z7534 u18 18) u82 82) u99 99),Z2839,Z2839⟩,Z3649⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u76 76),(R Z3996 u8 8),(R (R u68 (R Z191 u66 66) 68) u76 76),(R (R u68 (R Z191 u66 66) 68) u76 76)⟩,⟨Z1237,Z5417,Z1237,Z1237⟩,⟨(R u108 (R Z2271 u76 76) 108),(R Z7004 u99 99),(R u108 (R Z2271 u76 76) 108),(R u108 (R Z2271 u76 76) 108)⟩,⟨(R u57 Z3117 57),(R Z7809 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z560 u76 76),Z4284,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u91 Z1425 91),(R Z6057 u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,(R Z7299 u104 104),Z2430,Z2430⟩,Z3277⟩,⟨⟨Z754,Z4580,Z754,Z754⟩,⟨Z1640,(R (R Z6354 u18 18) u82 82),Z1640,Z1640⟩,⟨(R u52 Z2662 52),Z7448,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3456⟩,⟨⟨(R u68 Z1032 68),(R Z4852 u8 8),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1941 101),(R Z6598 u99 99),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2909 u104 104),(R Z7633 u94 94),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3716⟩⟩,⟨⟨⟨Z300,(R Z4052 u76 76),Z300,Z300⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5569,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),(R Z7060 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3172⟩,⟨⟨Z656,Z4360,Z656,Z656⟩,⟨Z1511,Z6090,Z1511,Z1511⟩,⟨(R Z2456 u44 44),(R Z7343 u94 94),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3300⟩,⟨⟨Z776,(R Z4636 u56 56),Z776,Z776⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6380 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7476,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3564⟩,⟨⟨(R (R Z1120 u18 18) u21 21),(R (R Z4917 u56 56) u76 76),(R (R Z1120 u18 18) u21 21),(R (R Z1120 u18 18) u21 21)⟩,⟨(R (R Z2009 u99 99) u104 104),Z6654,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u121 Z2939 121),Z7675,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R Z5174 u56 56),Z1182,Z1182⟩,⟨(R u74 Z2150 74),(R Z6938 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2976 121),(R Z7740 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z393,Z4148,Z393,Z393⟩,⟨(R u91 Z1379 91),Z5778,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2370,(R (R Z7094 u18 18) u82 82),Z2370,Z2370⟩,(R Z3209 u94 94)⟩,⟨⟨Z699,Z4468,Z699,Z699⟩,⟨(R u27 Z1565 27),(R Z6249 u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z7383,Z2541,Z2541⟩,Z3326⟩,⟨⟨Z813,Z4708,Z813,Z813⟩,⟨Z1818,(R Z6496 u94 94),Z1818,Z1818⟩,⟨Z2804,(R (R (R Z7519 u18 18) u82 82) u94 94),Z2804,Z2804⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5366,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2222 u99 99),(R Z6973 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3052,(R Z7785 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4224,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1396 27),(R Z5870 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,(R Z7142 u99 99),Z2401,Z2401⟩,Z3259⟩,⟨⟨Z733,Z4532,Z733,Z733⟩,⟨Z1617,(R Z6308 u94 94),Z1617,Z1617⟩,⟨(R (R Z2641 u99 99) u116 116),Z7428,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3386⟩,⟨⟨(R u91 Z964 91),(R Z4771 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1894 101),Z6545,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2853,(R (R (R Z7540 u18 18) u82 82) u104 104),Z2853,Z2853⟩,Z3666⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4012 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1242,Z5462,Z1242,Z1242⟩,⟨(R u108 (R Z2275 u76 76) 108),(R Z7010 u104 104),(R u108 (R Z2275 u76 76) 108),(R u108 (R Z2275 u76 76) 108)⟩,⟨(R u121 Z3136 121),(R Z7816 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4300 u56 56),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1469 u21 21),(R Z6065 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2434,(R (R Z7308 u18 18) u82 82),Z2434,Z2434⟩,(R Z3288 u56 56)⟩,⟨⟨Z759,Z4588,Z759,Z759⟩,⟨Z1650,(R (R Z6362 u18 18) u82 82),Z1650,Z1650⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z7453 u99 99) u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3469⟩,⟨⟨(R u85 Z1079 85),(R (R Z4864 u8 8) u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1960 37),(R Z6607 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2917 57),Z7649,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3742⟩⟩,⟨⟨⟨Z326,(R Z4080 u76 76),Z326,Z326⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5671,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2325,(R Z7071 u94 94),Z2325,Z2325⟩,Z3178⟩,⟨⟨(R Z668 u69 69),Z4396,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1516,(R (R Z6113 u18 18) u82 82),Z1516,Z1516⟩,⟨Z2464,(R Z7353 u99 99),Z2464,Z2464⟩,Z3304⟩,⟨⟨Z783,Z4652,Z783,Z783⟩,⟨(R Z1733 u38 38),(R (R Z6393 u18 18) u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7482,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3574⟩,⟨⟨Z1137,(R Z5020 u76 76),Z1137,Z1137⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6893 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R Z7691 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1187 85),(R Z5183 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2157 108),Z6945,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2980 121),(R Z7746 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4164,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1383 91),(R Z5785 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,Z7116,Z2376,Z2376⟩,Z3220⟩,⟨⟨Z706,Z4484,Z706,Z706⟩,⟨(R u27 Z1572 27),(R Z6264 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2573,(R (R (R Z7400 u18 18) u82 82) u94 94),Z2573,Z2573⟩,Z3340⟩,⟨⟨Z823,Z4724,Z823,Z823⟩,⟨(R u52 Z1830 52),(R Z6509 u94 94),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2821,(R (R (R Z7523 u18 18) u82 82) u104 104),Z2821,Z2821⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,(R Z5378 u56 56),Z1229,Z1229⟩,⟨(R u108 Z2254 108),(R Z6986 u94 94),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3090 108),(R Z7790 u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4240 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),Z6038,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2411,(R Z7147 u104 104),Z2411,Z2411⟩,Z3264⟩,⟨⟨Z739,Z4548,Z739,Z739⟩,⟨Z1625,(R Z6317 u104 104),Z1625,Z1625⟩,⟨(R Z2646 u99 99),(R Z7434 u94 94),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3433⟩,⟨⟨(R u91 Z973 91),(R Z4800 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),Z6562,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2857,(R (R (R Z7545 u18 18) u82 82) u104 104),Z2857,Z2857⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4028 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1246,(R Z5495 u56 56),Z1246,Z1246⟩,⟨(R u37 Z2287 37),(R Z7015 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3143 121)⟩,⟨⟨Z639,Z4320,Z639,Z639⟩,⟨Z1501,(R Z6069 u104 104),Z1501,Z1501⟩,⟨Z2439,(R (R (R Z7312 u18 18) u82 82) u104 104),Z2439,Z2439⟩,Z3292⟩,⟨⟨Z765,Z4604,Z765,Z765⟩,⟨(R Z1654 u94 94),(R (R (R Z6366 u18 18) u82 82) u99 99),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 Z2714 37),(R Z7459 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3531⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4890 u8 8) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1970 37),(R Z6617 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),(R Z7655 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3749⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4096 u76 76),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5735,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2341,Z7076,Z2341,Z2341⟩,Z3183⟩,⟨⟨Z673,Z4412,Z673,Z673⟩,⟨Z1521,(R Z6125 u94 94),Z1521,Z1521⟩,⟨Z2471,Z7361,Z2471,Z2471⟩,Z3309⟩,⟨⟨Z790,Z4664,Z790,Z790⟩,⟨Z1759,Z6454,Z1759,Z1759⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7503 u18 18) u82 82) u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3589⟩,⟨⟨Z1155,(R (R Z5053 u56 56) u76 76),Z1155,Z1155⟩,⟨(R u121 Z2093 121),(R (R Z6918 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),(R (R Z7699 u94 94) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1199,Z5216,Z1199,Z1199⟩,⟨(R u74 Z2162 74),(R (R (R Z6950 u18 18) u82 82) u99 99),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7761,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4180,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1388 91),(R Z5839 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2380,(R Z7128 u99 99),Z2380,Z2380⟩,Z3234⟩,⟨⟨(R u74 Z715 74),(R Z4500 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1586 91),Z6285,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z7405 u18 18) u82 82),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3373⟩,⟨⟨(R Z828 u76 76),(R (R (R Z4747 u8 8) u56 56) u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u37 Z1880 37),(R Z6525 u94 94),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2830 u56 56),(R (R Z7529 u18 18) u82 82),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z186 68),(R Z3980 u8 8),(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1233,Z5401,Z1233,Z1233⟩,⟨(R u108 Z2261 108),Z6996,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3105,(R Z7803 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z554 91),Z4264,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),(R (R Z6045 u18 18) u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,(R (R Z7293 u18 18) u82 82),Z2420,Z2420⟩,Z3270⟩,⟨⟨Z750,Z4564,Z750,Z750⟩,⟨Z1629,Z6329,Z1629,Z1629⟩,⟨(R u52 Z2655 52),(R Z7442 u94 94),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3441⟩,⟨⟨Z985,(R Z4808 u8 8),Z985,Z985⟩,⟨(R u101 Z1937 101),(R (R Z6572 u99 99) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2894,(R (R Z7556 u18 18) u82 82),Z2894,Z2894⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4036 u8 8) u56 56),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1253,Z5508,Z1253,Z1253⟩,⟨(R u101 Z2307 101),(R (R Z7054 u18 18) u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3158⟩,⟨⟨Z644,Z4344,Z644,Z644⟩,⟨Z1505,Z6078,Z1505,Z1505⟩,⟨Z2449,(R (R Z7318 u18 18) u82 82),Z2449,Z2449⟩,Z3296⟩,⟨⟨Z772,Z4620,Z772,Z772⟩,⟨(R Z1658 u94 94),(R (R (R Z6371 u18 18) u82 82) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7465 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3546⟩,⟨⟨Z1110,(R (R Z4898 u8 8) u56 56),Z1110,Z1110⟩,⟨(R u37 Z1974 37),(R Z6621 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),(R Z7662 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z4112 u76 76),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u27 Z1363 27),(R Z5749 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2350 u38 38),(R (R (R Z7084 u18 18) u82 82) u94 94),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3195⟩,⟨⟨Z680,Z4428,Z680,Z680⟩,⟨Z1525,(R Z6137 u104 104),Z1525,Z1525⟩,⟨(R u108 Z2480 108),(R Z7367 u99 99),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3313⟩,⟨⟨(R Z799 u8 8),(R Z4680 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1763 u66 66),(R Z6461 u104 104),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2794,(R (R Z7509 u18 18) u82 82),Z2794,Z2794⟩,Z3598⟩,⟨⟨(R Z1170 u21 21),Z5082,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2122,Z6926,Z2122,Z2122⟩,⟨(R u57 Z2952 57),(R (R Z7704 u94 94) u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1178 85),Z5107,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6935 u94 94),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2973 121),(R Z7736 u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z387,Z4132,Z387,Z387⟩,⟨(R u27 Z1372 27),Z5769,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2361,(R (R Z7090 u18 18) u82 82),Z2361,Z2361⟩,(R Z3206 u94 94)⟩,⟨⟨Z691,(R Z4456 u56 56),Z691,Z691⟩,⟨(R u27 Z1559 27),(R (R Z6237 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),(R Z7374 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3319⟩,⟨⟨Z807,(R Z4696 u56 56),Z807,Z807⟩,⟨Z1788,Z6485,Z1788,Z1788⟩,⟨Z2801,(R (R (R (R Z7514 u18 18) u82 82) u94 94) u104 104),Z2801,Z2801⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1212,(R Z5299 u56 56),Z1212,Z1212⟩,⟨(R Z2195 u44 44),(R (R Z6957 u18 18) u82 82),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7775 u99 99) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u76 76),Z4212,(R (R u74 (R Z507 u66 66) 74) u76 76),(R (R u74 (R Z507 u66 66) 74) u76 76)⟩,⟨(R u91 Z1393 91),(R Z5853 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,(R (R Z7137 u99 99) u104 104),Z2392,Z2392⟩,Z3251⟩,⟨⟨Z729,Z4520,Z729,Z729⟩,⟨(R u91 Z1597 91),Z6301,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2597 52),Z7424,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3382⟩,⟨⟨(R u27 Z941 27),(R (R Z4764 u8 8) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1890 101),(R Z6538 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2840,(R (R (R Z7536 u18 18) u82 82) u99 99),Z2840,Z2840⟩,Z3651⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u76 76),(R Z4000 u8 8),(R (R u68 (R Z193 u66 66) 68) u76 76),(R (R u68 (R Z193 u66 66) 68) u76 76)⟩,⟨Z1238,Z5457,Z1238,Z1238⟩,⟨(R u108 (R Z2272 u76 76) 108),(R Z7006 u99 99),(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,⟨(R u57 Z3118 57),(R Z7810 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u10 10) u44 44),Z4288,(R (R (R Z587 u4 4) u10 10) u44 44),(R (R (R Z587 u4 4) u10 10) u44 44)⟩,⟨(R u91 Z1427 91),(R Z6058 u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2431,Z7301,Z2431,Z2431⟩,Z3280⟩,⟨⟨Z755,Z4584,Z755,Z755⟩,⟨Z1641,(R (R (R Z6357 u18 18) u82 82) u94 94),Z1641,Z1641⟩,⟨(R u52 Z2663 52),Z7450,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3460⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z4855 u8 8) u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1957 u104 104),(R Z6600 u99 99),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7643 u99 99),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4056 u76 76),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5584,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),Z7063,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3173⟩,⟨⟨Z660,Z4380,Z660,Z660⟩,⟨Z1512,Z6094,Z1512,Z1512⟩,⟨(R Z2458 u44 44),(R (R Z7344 u94 94) u99 99),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3301⟩,⟨⟨Z777,Z4640,Z777,Z777⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6384 u18 18) u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7477,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3569⟩,⟨⟨(R u85 Z1124 85),(R (R Z4948 u56 56) u76 76),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2016,(R (R Z6887 u18 18) u82 82),Z2016,Z2016⟩,⟨(R u121 Z2940 121),Z7676,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1183,Z5178,Z1183,Z1183⟩,⟨(R u108 Z2154 108),Z6940,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2977 121),(R Z7742 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z396 68),Z4152,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨(R u91 Z1380 91),(R Z5779 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,Z7108,Z2371,Z2371⟩,(R Z3210 u94 94)⟩,⟨⟨Z701,Z4472,Z701,Z701⟩,⟨(R u27 Z1566 27),Z6254,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2544 52),Z7385,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3331⟩,⟨⟨Z817,(R Z4712 u56 56),Z817,Z817⟩,⟨Z1819,(R (R Z6497 u94 94) u99 99),Z1819,Z1819⟩,⟨Z2805,(R (R (R Z7520 u18 18) u82 82) u94 94),Z2805,Z2805⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5370,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),(R Z6974 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u52 Z3063 52),(R Z7786 u99 99),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u76 76),Z4228,(R (R u74 (R Z511 u66 66) 74) u76 76),(R (R u74 (R Z511 u66 66) 74) u76 76)⟩,⟨(R u27 Z1397 27),(R Z5871 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,(R Z7143 u99 99),Z2404,Z2404⟩,Z3260⟩,⟨⟨Z734,Z4536,Z734,Z734⟩,⟨Z1620,Z6310,Z1620,Z1620⟩,⟨(R Z2642 u116 116),Z7429,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3388⟩,⟨⟨(R u91 Z967 91),(R Z4772 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1895 101),Z6550,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2854,(R (R (R Z7541 u18 18) u82 82) u104 104),Z2854,Z2854⟩,Z3668⟩⟩,⟨⟨⟨Z247,(R Z4016 u8 8),Z247,Z247⟩,⟨Z1243,Z5463,Z1243,Z1243⟩,⟨Z2276,(R Z7011 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3137 121),(R Z7817 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u10 10) u44 44),Z4304,(R (R (R Z591 u4 4) u10 10) u44 44),(R (R (R Z591 u4 4) u10 10) u44 44)⟩,⟨Z1470,(R Z6066 u99 99),Z1470,Z1470⟩,⟨Z2435,(R (R (R Z7309 u18 18) u82 82) u94 94),Z2435,Z2435⟩,(R Z3289 u56 56)⟩,⟨⟨Z760,Z4592,Z760,Z760⟩,⟨Z1651,(R (R Z6363 u18 18) u82 82),Z1651,Z1651⟩,⟨Z2700,(R Z7455 u99 99),Z2700,Z2700⟩,Z3470⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z4884 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1961 37),(R Z6608 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2918 57),Z7650,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3743⟩⟩,⟨⟨⟨Z332,(R Z4084 u76 76),Z332,Z332⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5713 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2329,Z7072,Z2329,Z2329⟩,Z3179⟩,⟨⟨(R Z669 u69 69),Z4400,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1518,(R (R Z6114 u18 18) u82 82),Z1518,Z1518⟩,⟨Z2465,(R Z7354 u104 104),Z2465,Z2465⟩,Z3305⟩,⟨⟨Z784,Z4656,Z784,Z784⟩,⟨(R Z1734 u38 38),(R (R Z6394 u18 18) u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7486,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3575⟩,⟨⟨(R (R Z1147 u82 82) u94 94),(R Z5037 u76 76),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6896,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),(R Z7694 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1189 85),Z5184,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R (R Z6947 u18 18) u82 82),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2981 121),(R Z7747 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4168,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1384 91),Z5788,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2377,(R Z7118 u94 94),Z2377,Z2377⟩,Z3231⟩,⟨⟨(R u74 Z708 74),Z4488,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1580 91),Z6269,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,(R (R Z7401 u18 18) u82 82),Z2584,Z2584⟩,Z3341⟩,⟨⟨(R Z824 u76 76),Z4728,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z6510 u94 94),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2824,(R (R Z7525 u18 18) u82 82),Z2824,Z2824⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3888,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1230,Z5381,Z1230,Z1230⟩,⟨(R u108 Z2255 108),(R Z6990 u94 94),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3094 108),(R Z7794 u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u27 Z531 27),Z4244,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z6040,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,(R Z7149 u104 104),Z2414,Z2414⟩,Z3265⟩,⟨⟨Z742,Z4552,Z742,Z742⟩,⟨Z1626,(R Z6318 u104 104),Z1626,Z1626⟩,⟨(R u52 Z2649 52),(R (R Z7435 u94 94) u99 99),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3434⟩,⟨⟨(R u91 Z977 91),(R Z4801 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R (R Z6569 u99 99) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2858,(R (R Z7552 u18 18) u82 82),Z2858,Z2858⟩,Z3691⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4032 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1247,(R Z5504 u56 56),Z1247,Z1247⟩,⟨(R u37 Z2290 37),Z7022,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3144 121)⟩,⟨⟨Z640,Z4324,Z640,Z640⟩,⟨Z1502,(R Z6070 u104 104),Z1502,Z1502⟩,⟨Z2443,(R (R Z7314 u18 18) u82 82),Z2443,Z2443⟩,Z3293⟩,⟨⟨Z768,(R Z4608 u56 56),Z768,Z768⟩,⟨(R Z1655 u94 94),(R (R (R Z6368 u18 18) u82 82) u99 99),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2722 u21 21),(R Z7460 u99 99),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3534⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z4892 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R Z6618 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2930 121),(R Z7657 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3750⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z4100 u76 76),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u74 Z1349 74),Z5740,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2342,Z7079,Z2342,Z2342⟩,Z3186⟩,⟨⟨Z674,Z4416,Z674,Z674⟩,⟨Z1522,Z6130,Z1522,Z1522⟩,⟨(R u108 Z2473 108),(R (R Z7362 u99 99) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3310⟩,⟨⟨Z793,Z4668,Z793,Z793⟩,⟨(R Z1760 u66 66),(R Z6457 u99 99),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2781,(R (R (R Z7504 u18 18) u82 82) u104 104),Z2781,Z2781⟩,Z3591⟩,⟨⟨Z1157,Z5067,Z1157,Z1157⟩,⟨(R u121 Z2106 121),(R Z6921 u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),(R (R Z7700 u94 94) u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1201,(R Z5264 u56 56),Z1201,Z1201⟩,⟨Z2170,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7770 u99 99) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4184,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),(R Z5847 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2381,(R Z7129 u104 104),Z2381,Z2381⟩,Z3239⟩,⟨⟨(R Z721 u94 94),Z4504,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1590 91),Z6289,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z7406 u18 18) u82 82),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3375⟩,⟨⟨(R Z829 u76 76),(R Z4757 u8 8),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨(R u37 Z1881 37),(R Z6533 u99 99),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2831 u56 56),(R (R Z7530 u18 18) u82 82),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u76 76),(R Z3984 u8 8),(R (R u68 (R Z188 u66 66) 68) u76 76),(R (R u68 (R Z188 u66 66) 68) u76 76)⟩,⟨Z1234,(R Z5408 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2263 108),Z6998,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3106 57),(R Z7805 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4272,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),(R (R Z6046 u18 18) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2424,(R Z7296 u94 94),Z2424,Z2424⟩,Z3271⟩,⟨⟨Z751,Z4568,Z751,Z751⟩,⟨Z1630,Z6332,Z1630,Z1630⟩,⟨(R u52 Z2656 52),(R Z7444 u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3443⟩,⟨⟨Z989,(R Z4826 u8 8),Z989,Z989⟩,⟨(R u101 Z1938 101),(R Z6577 u99 99),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2900,(R (R Z7558 u18 18) u82 82),Z2900,Z2900⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4040 u8 8),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1254,Z5529,Z1254,Z1254⟩,⟨(R u101 Z2310 101),(R Z7057 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3160⟩,⟨⟨Z647,Z4348,Z647,Z647⟩,⟨Z1507,Z6080,Z1507,Z1507⟩,⟨Z2450,(R (R Z7319 u18 18) u82 82),Z2450,Z2450⟩,Z3297⟩,⟨⟨Z773,Z4624,Z773,Z773⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),(R Z7466 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3550⟩,⟨⟨Z1111,(R (R Z4899 u8 8) u56 56),Z1111,Z1111⟩,⟨(R u101 Z1998 101),(R Z6623 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2934 121),(R Z7664 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3757⟩⟩,⟨⟨⟨Z381,(R Z4116 u76 76),Z381,Z381⟩,⟨(R u27 Z1365 27),Z5750,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2351 u38 38),(R (R Z7085 u18 18) u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3196⟩,⟨⟨Z681,Z4432,Z681,Z681⟩,⟨Z1526,(R Z6138 u104 104),Z1526,Z1526⟩,⟨(R Z2485 u104 104),(R Z7368 u99 99),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3314⟩,⟨⟨(R Z801 u8 8),Z4684,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1773,(R Z6462 u104 104),Z1773,Z1773⟩,⟨Z2795,(R (R Z7510 u18 18) u82 82),Z2795,Z2795⟩,Z3599⟩,⟨⟨(R Z1174 u21 21),Z5083,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2134,Z6927,Z2134,Z2134⟩,⟨(R u57 Z2953 57),(R (R Z7707 u94 94) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29805 ok29805)
