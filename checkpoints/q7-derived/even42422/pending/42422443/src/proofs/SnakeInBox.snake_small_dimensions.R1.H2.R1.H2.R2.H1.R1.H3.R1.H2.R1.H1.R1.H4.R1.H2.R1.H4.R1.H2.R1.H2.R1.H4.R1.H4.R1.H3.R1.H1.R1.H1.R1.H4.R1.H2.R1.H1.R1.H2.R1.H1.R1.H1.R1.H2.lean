import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 130304812916909) (lf 7084360466799689891884) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 9127378952) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 1048646) (lf 2007267) (lf 2007267))) (node (node (lf 1171471) (lf 131954482970668) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136882) (lf 9371954901322555981888) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1117015867253227720) (lf 130851279847436) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 68726792364093) (lf 8590590022) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10404368998033136959498) (lf 1135030264486920288) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557187741) (lf 98415686500364) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 882783596988366862) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162383)) (node (node (lf 1297089473536073752) (lf 1035926880811532340) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 869299194305052832) (lf 135802839941188) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8255299691) (lf 7231916398394055458848) (lf 8255299691) (lf 8255299691)) (lf 3227973))) (node (node (node (lf 1597603) (lf 1035935126880305176) (lf 1597603) (lf 1597603)) (node (lf 11879702671) (lf 9298167914032467279916) (lf 11879702671) (lf 11879702671)) (node (lf 1513262256791076936) (lf 882780298453483528) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389566517) (lf 8191237171017337569328) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879440521) (lf 1135014320561684532) (lf 11879440521) (lf 11879440521)) (node (lf 1564823) (lf 1117024662405972040) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 990868890010042380) (lf 16846135515) (lf 16846135515)) (node (lf 9335178535360133824700) (lf 1071978764487606352) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730843) (lf 1144052856904466556) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 16577151002) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101304993) (lf 8191345238716696985614) (lf 15101304993) (lf 15101304993)) (lf 3244315)) (node (node (lf 123708011454617) (lf 1144024266984898632) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 135805658841158) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639378441399517284) (lf 882793496485330976) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260753))) (node (node (node (lf 2617368583) (lf 125357413072996) (lf 2617368583) (lf 2617368583)) (node (lf 1369121227842879528) (lf 1080966177230372916) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832804051) (lf 8707854069482969071624) (lf 14832804051) (lf 14832804051)) (node (lf 974951) (lf 882808885755805756) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 1035935129564659776) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1117024664419237990) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 693632413309550606) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841345)) (node (node (lf 52231030448159) (lf 9371846792941266337816) (lf 52231030448159) (lf 52231030448159)) (node (lf 12953575599) (lf 98417028759584) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 792718202181648410) (lf 134706081079493) (lf 134706081079493)) (lf 3211569)) (node (node (lf 15503581351) (lf 139654084132990) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 8590909520) (lf 4899528713) (lf 4899528713)) (node (lf 9298226494919463764140) (lf 999887086797176864) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3277149))) (node (node (node (lf 11342651529) (lf 878307491728326696) (lf 11342651529) (lf 11342651529)) (node (lf 16174686381) (lf 1080973874214535226) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951382) (lf 693631313797922828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255266875) (lf 1071964470836248644) (lf 8255266875) (lf 8255266875))) (node (node (lf 2214797335) (lf 1026937276360065108) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 882803942382665736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 9530032142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163)) (node (node (lf 122606218043535) (lf 1035920283741765672) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567457) (lf 16577691740) (lf 70922862567457) (lf 70922862567457)) (node (lf 8121016421) (lf 1062934181703188506) (lf 8121016421) (lf 8121016421)) (lf 3440955)) (node (node (lf 128655344124076) (lf 9298023796645367906344) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794253) (lf 8781289765007005958152) (lf 1794253) (lf 1794253)) (node (lf 9372026984762366017742) (lf 122058407919676) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3260781)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 7379562415175108132908) (lf 1433647) (lf 1433647)) (node (lf 5436465167) (lf 129751499767816) (lf 5436465167) (lf 5436465167)) (node (lf 2023635) (lf 15972810832) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105864873598986) (lf 900827139535339566) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134152768102578) (lf 1117024661869101120) (lf 134152768102578) (lf 134152768102578)) (node (lf 1117015867253129368) (lf 792710505600253964) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792886373586534460) (lf 120954869743686) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120409073885339) (lf 1117018065000661092) (lf 120409073885339) (lf 120409073885339)) (node (lf 139100906021037) (lf 135799081926668) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051105) (lf 882783600880680974) (lf 53332690051105) (lf 53332690051105)) (lf 3293455)) (node (node (lf 106113677910169) (lf 900822190525055034) (lf 106113677910169) (lf 106113677910169)) (node (lf 581699) (lf 1112511166905303108) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 8191147090228696973344) (lf 16846266603) (lf 16846266603)) (lf 3162439))) (node (node (node (lf 73733) (lf 1144021517937393688) (lf 73733) (lf 73733)) (node (lf 12819226767) (lf 9372080991117006307372) (lf 12819226767) (lf 12819226767)) (node (lf 184724396580936) (lf 882780302345797640) (lf 184724396580936) (lf 184724396580936)) (node (lf 16712114405) (lf 990888681219342384) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879587981) (lf 954870335869190202) (lf 11879587981) (lf 11879587981)) (node (lf 9076653869361316282518) (lf 1080987070099095636) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 76974404452364) (lf 14967070875) (lf 14967070875)) (node (lf 69826438225983) (lf 130850474541136) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121508719730829) (lf 810733705034629144) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808193998979228) (lf 98416626106394) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7181492323) (lf 720660607472500762) (lf 7181492323) (lf 7181492323)) (lf 3440927)) (node (node (lf 1306097771362959395) (lf 131956428996704) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8412670172895966150788) (lf 120958292295760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1639378441399468076) (lf 1062937480237989920) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3375445))) (node (node (node (lf 9597689991) (lf 138548935098435) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 1080969475765305396) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443482325) (lf 8781650052977196253192) (lf 16443482325) (lf 16443482325)) (node (lf 2023655) (lf 882808889648119868) (lf 2023655) (lf 2023655))) (node (node (lf 1243022086067339268) (lf 1144021520621748288) (lf 1243022086067339268) (lf 1243022086067339268)) (node (lf 12416524441) (lf 1144052859924365436) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 6936696425724523053070) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889590881)) (node (node (lf 52228882882575) (lf 810734804814692382) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 12013928496) (lf 12819325087) (lf 12819325087)) (node (lf 134155788370116) (lf 846761397039104026) (lf 134155788370116) (lf 134155788370116)) (lf 3375413)) (node (node (lf 2751782921) (lf 8265006123018195828766) (lf 2751782921) (lf 2751782921)) (node (lf 5436416009) (lf 5682227753418909384712) (lf 5436416009) (lf 5436416009)) (node (lf 13503584176538450182222) (lf 107763951239216) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3211615))) (node (node (node (lf 106507) (lf 1008913530189774888) (lf 106507) (lf 106507)) (node (lf 16174817457) (lf 1080987068354265146) (lf 16174817457) (lf 16174817457)) (node (lf 16711950551) (lf 7231844329804901122060) (lf 16711950551) (lf 16711950551)) (node (lf 16980598971) (lf 1062957271447371844) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825410057) (lf 1135023667417153620) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311931) (lf 990890333439754248) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 129751902421006) (lf 140202833862871) (lf 140202833862871)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 864785696924631084) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96716463925156082222497824) (lf 16577839214) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121016361) (lf 8781641055673546145818) (lf 8121016361) (lf 8121016361)) (lf 3195197)) (node (node (lf 33538393350157) (lf 9371846801737359360040) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 693629114774667272) (lf 1925327) (lf 1925327)) (node (lf 9372026984762097385646) (lf 13153910852) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3309953) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 9298023798844391161900) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 792708306576998408) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 130856648556636) (lf 2056371) (lf 2056371))) (node (node (lf 11745353871) (lf 878304193998700596) (lf 11745353871) (lf 11745353871)) (node (lf 1564857) (lf 9372062987713613070400) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 846753701128798220) (lf 6241869851) (lf 6241869851)) (node (lf 139104664527069) (lf 1071986461069115462) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 981886983952629915) (lf 1117019164512288870) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139101174472885) (lf 806232303759261710) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 1062927584633339918) (lf 70925010313297) (lf 70925010313297)) (lf 3227925)) (node (node (lf 10805813401) (lf 1116994972639232058) (lf 10805813401) (lf 10805813401)) (node (lf 1613893) (lf 135802840416324) (lf 1613893) (lf 1613893)) (node (lf 1958123) (lf 846764695573987360) (lf 1958123) (lf 1958123)) (lf 3342663))) (node (node (node (lf 565253) (lf 95667980976139) (lf 565253) (lf 565253)) (node (lf 131404458745999) (lf 1080987067548958766) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 1062924286098456584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 999895880608383024) (lf 16980549845) (lf 16980549845))) (node (node (lf 96767761825932) (lf 131954483085370) (lf 96767761825932) (lf 96767761825932)) (node (lf 3825639449) (lf 1144046261109768278) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 1071933684510752780) (lf 1810525) (lf 1810525)) (lf 140203773386943)) (node (node (lf 990895282651873420) (lf 131951865561112) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 10737836064) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 107762474844186) (lf 15504007331) (lf 15504007331)) (lf 3277089)) (node (node (lf 3154452519) (lf 1035953269090599012) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 135804584968272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823917) (lf 999887084515360800) (lf 132507057823917) (lf 132507057823917)) (lf 3359063))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 1080987067951611956) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 78074720927756) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 1062952873400778812) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 1026930679290298440) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751533025091634) (lf 1112473779482869768) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298154428528259072156) (lf 8117288046444081840142) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 14167680482238421467232)) (node (node (lf 88521357615247) (lf 1008893188419354654) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 16577495108) (lf 17114325151) (lf 17114325151)) (node (lf 6913024071) (lf 882790197950447642) (lf 6913024071) (lf 6913024071)) (lf 3359031)) (node (node (lf 828759099802173576) (lf 9371954882630858309662) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745551) (lf 8781280757807751200776) (lf 745551) (lf 745551)) (node (lf 140203907735787) (lf 122057602613296) (lf 140203907735787) (lf 140203907735787)) (lf 3440993))) (node (node (node (lf 147335430619140) (lf 1116999921246863400) (lf 147335430619140) (lf 147335430619140)) (node (lf 417827) (lf 1080973874617188416) (lf 417827) (lf 417827)) (node (lf 15101239497) (lf 96766418878476) (lf 15101239497) (lf 15101239497)) (node (lf 16846119099) (lf 8707854102468317904964) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780617) (lf 1117010368419266646) (lf 10805780617) (lf 10805780617)) (node (lf 35738221977645) (lf 806229005090111500) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612319) (lf 792711605111881742) (lf 140202699612319) (lf 140202699612319)) (lf 3227913)) (node (node (lf 1318945) (lf 837765198671986734) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 135801497845808) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778593321) (lf 107762877497376) (lf 6778593321) (lf 6778593321)) (lf 3375425)) (node (node (lf 1351139265865973805) (lf 9371954888128416448552) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1053962173398220994) (lf 87970057289736) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507124990128) (lf 129755526299716) (lf 132507124990128) (lf 132507124990128)) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 900827138058944536) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 8412724198492798189612) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966972559) (lf 7231970428395444469768) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 130857722298476) (lf 2007157) (lf 2007157))) (node (node (lf 9597722761) (lf 1026927929504596020) (lf 9597722761) (lf 9597722761)) (node (lf 1564851) (lf 1080989268317077576) (lf 1564851) (lf 1564851)) (node (lf 6107586587) (lf 8191237151226128269324) (lf 6107586587) (lf 6107586587)) (node (lf 1139548161054703836) (lf 1062970465587003472) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 103914654638235) (lf 138554572824700) (lf 103914654638235) (lf 103914654638235)) (node (lf 103915996946589) (lf 98415820800014) (lf 103915996946589) (lf 103915996946589)) (node (lf 12986944728738600452128) (lf 999877188910710798) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424537)) (node (node (lf 15100813469) (lf 131954281513024) (lf 15100813469) (lf 15100813469)) (node (lf 97926681115941660810297348) (lf 16576544838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478821) (lf 8117450185926272122912) (lf 68726792478821) (lf 68726792478821)) (lf 3342667))) (node (node (node (lf 1105927) (lf 107215269888064) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 9372062977818008420398) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933445) (lf 1062924286098538504) (lf 5704933445) (lf 5704933445)) (node (lf 16443416757) (lf 8781641067768174051376) (lf 16443416757) (lf 16443416757))) (node (node (lf 221203) (lf 900827140743299136) (lf 221203) (lf 221203)) (node (lf 3825541145) (lf 1144046261780856928) (lf 3825541145) (lf 3825541145)) (node (lf 1567305453124927572) (lf 8781650055176219508748) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 1148553160883421374)) (node (node (lf 52229017165851) (lf 6862900447727854010392) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 882803943993278496) (lf 8523341883) (lf 8523341883)) (node (lf 7852630117) (lf 122056126218266) (lf 7852630117) (lf 7852630117)) (lf 3408175)) (node (node (lf 6912532487) (lf 1117019161895043174) (lf 6912532487) (lf 6912532487)) (node (lf 4899528773) (lf 130853897093200) (lf 4899528773) (lf 4899528773)) (node (lf 9298240007368016167116) (lf 8191345248612301635616) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539287))) (node (node (node (lf 9740205152082650513412) (lf 1144021518340046878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879686313) (lf 8265006138411358617658) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419007622332438) (lf 639588118269378572) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615723) (lf 107757508804676) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429659287) (lf 1135017070347386952) (lf 14429659287) (lf 14429659287)) (node (lf 16845873339) (lf 16577003528) (lf 16845873339) (lf 16845873339)) (node (lf 69825364451415) (lf 720654014295048206) (lf 69825364451415) (lf 69825364451415)) (lf 3162371)) (node (node (lf 105014166282383) (lf 810740302372831272) (lf 105014166282383) (lf 105014166282383)) (node (lf 70922862583841) (lf 1466448) (lf 70922862583841) (lf 70922862583841)) (node (lf 1108016365720846502) (lf 1071941381092065306) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506487)) (node (node (lf 101166882300040) (lf 7379562412976084877352) (lf 101166882300040) (lf 101166882300040)) (node (lf 876635) (lf 6936615357632695353352) (lf 876635) (lf 876635)) (node (lf 140203907735759) (lf 107764756545596) (lf 140203907735759) (lf 140203907735759)) (lf 3539307))) (node (node (node (lf 11611119757) (lf 878304193461829676) (lf 11611119757) (lf 11611119757)) (node (lf 1466531) (lf 1080981571198697536) (lf 1466531) (lf 1466531)) (node (lf 16711950537) (lf 9395896332) (lf 16711950537) (lf 16711950537)) (node (lf 68727732019293) (lf 120952453726278) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 131956428505099) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767532) (lf 9396215820) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8265145767599913156766) (lf 7231970431693979353102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244301)) (node (node (lf 53330676293657) (lf 131953073553454) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 882808893070671932) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925227) (lf 122056528871456) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 12684992653) (lf 9298275998224501112872) (lf 12684992653) (lf 12684992653)) (node (lf 15906611405) (lf 8707583853505326350344) (lf 15906611405) (lf 15906611405)) (node (lf 16175169712) (lf 14764703814) (lf 16175169712) (lf 16175169712)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 9297969755648862617644) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 9127460872) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 14764703824) (lf 2007251) (lf 2007251))) (node (node (lf 9961448981879698046982) (lf 1116999921515298860) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103366442524850) (lf 1080989267780206656) (lf 103366442524850) (lf 103366442524850)) (node (lf 1008923978503880856) (lf 9396289548) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 114852675792889672658288700) (lf 999920069864292422) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404369013426501148682) (lf 1144037463741677664) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 139101174472891) (lf 135799081844748) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 882783597659455502) (lf 1843297) (lf 1843297)) (lf 3211535)) (node (node (lf 88521357631641) (lf 131953476206644) (lf 88521357631641) (lf 88521357631641)) (node (lf 869299194036617376) (lf 107764152664132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13355992209000642732130) (lf 792721500045443104) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3260741))) (node (node (node (lf 873787397950718084) (lf 131954482806808) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16040468655) (lf 1144046258291195948) (lf 16040468655) (lf 16040468655)) (node (lf 1513262256791076936) (lf 882780299124572168) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852564565) (lf 8707746005082144538672) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879587983) (lf 1144021519816441908) (lf 11879587983) (lf 11879587983)) (node (lf 2023615) (lf 1135039060915486792) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 999876089399001100) (lf 14832853147) (lf 14832853147)) (node (lf 1139544861982818492) (lf 122054381387856) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 103914654638221) (lf 711654513232298008) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697948) (lf 846775146571595802) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709958095008) (lf 8781641049076476379150) (lf 123709958095008) (lf 123709958095008)) (lf 3277083)) (node (node (lf 15101075617) (lf 131955623690324) (lf 15101075617) (lf 15101075617)) (node (lf 7822338331541218279556) (lf 12013535302) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639370194860933164) (lf 87966299504672) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3293521))) (node (node (node (lf 4764852231) (lf 126456924700774) (lf 4764852231) (lf 4764852231)) (node (lf 1369129474381430828) (lf 9297996781644673400884) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916741) (lf 8781641045777941495816) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 8117450201319434911804) (lf 974935) (lf 974935))) (node (node (lf 3556974597) (lf 131954483134528) (lf 3556974597) (lf 3556974597)) (node (lf 12953526441) (lf 1144046262183510118) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 8707556835206096961550) (lf 123709890928797) (lf 123709890928797)) (lf 70927023808609)) (node (node (lf 17044242358287) (lf 1080987066072563736) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575583) (lf 135800424103968) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260036) (lf 8191147086930162090010) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244337)) (node (node (lf 15503515783) (lf 1135043456009207928) (lf 15503515783) (lf 15503515783)) (node (lf 5436416069) (lf 16576938064) (lf 5436416069) (lf 5436416069)) (node (lf 9298240007367613317292) (lf 8781713116566119088160) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293533))) (node (node (node (lf 13490135177) (lf 900827139132686376) (lf 13490135177) (lf 13490135177)) (node (lf 12953460905) (lf 9371846811632964010042) (lf 12953460905) (lf 12953460905)) (node (lf 15101255893) (lf 8191048000041778364428) (lf 15101255893) (lf 15101255893)) (node (lf 17114833147) (lf 107760730030148) (lf 17114833147) (lf 17114833147))) (node (node (lf 1677910025) (lf 1035944475614822484) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 98415418064904) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664121374) (lf 9530114062) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326211)) (node (node (lf 122608365592719) (lf 131952670900264) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862534705) (lf 16577708126) (lf 70922862534705) (lf 70922862534705)) (node (lf 6913040457) (lf 1071941381092147226) (lf 6913040457) (lf 6913040457)) (lf 3473723)) (node (node (lf 128655344107682) (lf 9371810772940340330536) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925325) (lf 84671522357256) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017710) (lf 129754989428796) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3309933)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 61026184060967) (lf 8265006130714777223212) (lf 61026184060967) (lf 61026184060967)) (node (lf 6375989319) (lf 130851011411976) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 1048656) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044522893318) (lf 131954482987054) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134153036538034) (lf 1135039060378615872) (lf 134153036538034) (lf 134153036538034)) (node (lf 1117015867118911640) (lf 8781442889593360089100) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139105067180253) (lf 1062971565098647622) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 120409073901723) (lf 1135032463510175844) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021021) (lf 999897532962947084) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329681) (lf 78070694854670) (lf 70925010329681) (lf 70925010329681)) (lf 3326223)) (node (node (lf 123705863954585) (lf 1008908581582143546) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 1062957276212330564) (lf 1614019) (lf 1614019)) (node (lf 1941739) (lf 8707655924293503942688) (lf 1941739) (lf 1941739)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 107212988186654) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 9150422825756193669166) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 74772159971336) (lf 5839167571) (lf 5839167571)) (node (lf 16712114389) (lf 1062946276331012144) (lf 16712114389) (lf 16712114389))) (node (node (lf 11879587977) (lf 1008913531397734458) (lf 11879587977) (lf 11879587977)) (node (lf 1515577) (lf 1144046260975550548) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 990868890010124300) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634747966) (lf 8781650099156684619868) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 846764701413228684) (lf 837755302798901272) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564735) (lf 135800021450778) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 720660608143589402) (lf 15504023779) (lf 15504023779)) (lf 3490079)) (node (node (lf 1368227) (lf 1117015863360159840) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 120954265763920) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091627) (lf 1071944679626948640) (lf 139104396091627) (lf 139104396091627)) (lf 3424597))) (node (node (node (lf 10134610055) (lf 138551552606332) (lf 10134610055) (lf 10134610055)) (node (lf 132503030849709) (lf 9298023803242437673012) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443416773) (lf 999873892657643528) (lf 16443416773) (lf 16443416773)) (node (lf 2023639) (lf 103359462293564) (lf 2023639) (lf 2023639))) (node (node (lf 1243039678253383684) (lf 954873085252239432) (lf 1243039678253383684) (lf 1243039678253383684)) (node (lf 16711622825) (lf 806221308240166920) (lf 16711622825) (lf 16711622825)) (node (lf 8265136760400524181660) (lf 7231844330904412749838) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889590849)) (node (node (lf 52231030431759) (lf 837756402578964510) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325179) (lf 16577331248) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260036) (lf 882790194058133530) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391797)) (node (node (lf 3825606697) (lf 1080969474288910366) (lf 3825606697) (lf 3825606697)) (node (lf 13490495625) (lf 76974940848136) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 11811733552) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3277151))) (node (node (node (lf 122891) (lf 1026927928699289640) (lf 122891) (lf 122891)) (node (lf 8855301943827497320616) (lf 9298167921729048674362) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255833) (lf 720652911562194956) (lf 15101255833) (lf 15101255833)) (node (lf 17114816747) (lf 1071964470836330564) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330428900450345598984) (lf 1144030866671910996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504365) (lf 1071955126732570632) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 130851414065166) (lf 140202833862863) (lf 140202833862863)) (lf 3383707)) (node (node (lf 8191210140627843104910) (lf 900814493943660588) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788228421268288241712) (lf 1112496871911751728) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6912811049) (lf 8781650062872800903194) (lf 6912811049) (lf 6912811049)) (lf 3277117)) (node (node (lf 59927477755949) (lf 1080987067146305576) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794243) (lf 8191047997842755108872) (lf 1794243) (lf 1794243)) (node (lf 9372022478413690945710) (lf 13153992772) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 107212853936152) (lf 1335429) (lf 1335429)) (node (lf 61027123585039) (lf 9371810775139363586092) (lf 61027123585039) (lf 61027123585039)) (node (lf 6375989263) (lf 8191147077034557440008) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 14764998748) (lf 1859795) (lf 1859795))) (node (node (lf 13892837519) (lf 878307492533633076) (lf 13892837519) (lf 13892837519)) (node (lf 1515687) (lf 9371900862525073948744) (lf 1515687) (lf 1515687)) (node (lf 6376087635) (lf 8781496932788888633356) (lf 6376087635) (lf 6376087635)) (node (lf 139104664527037) (lf 129750962896966) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 981886983818403986) (lf 1135033563021803622) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557073053) (lf 12013649934) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555735073) (lf 1071934784022298638) (lf 53332555735073) (lf 53332555735073)) (lf 3277077)) (node (node (lf 106113677893785) (lf 1135009371148746810) (lf 106113677893785) (lf 106113677893785)) (node (lf 55531042054213) (lf 5369282611) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925347) (lf 8781496943784004911136) (lf 1925347) (lf 1925347)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 95667981148206) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715618958) (lf 9150593962542034059310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 74775381196808) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 1062946276331094064) (lf 16980549813) (lf 16980549813))) (node (node (lf 96767761825928) (lf 1116999922454822970) (lf 96767761825928) (lf 96767761825928)) (node (lf 8120639541) (lf 1080990369439334496) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057755) (lf 76974404534284) (lf 68725987057755) (lf 68725987057755)) (lf 1148555360443678942)) (node (node (lf 990895282853224588) (lf 1134992878205894680) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523358271) (lf 12013797408) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 10335338522) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326241)) (node (node (lf 6912548903) (lf 131956697432164) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768159698950) (lf 129749620490291) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091565) (lf 1062937480238071840) (lf 139104396091565) (lf 139104396091565)) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 1026927928028200990) (lf 40134926082057) (lf 40134926082057)) (node (lf 132504104607919) (lf 9298167918430513791028) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 6936615359831718608908) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114361) (lf 1071960072789737532) (lf 16712114361) (lf 16712114361))) (node (node (lf 2080563219) (lf 1035937878545055816) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124558541550665754) (lf 9127223304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 8191075022739054264334) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 14167680482238421270592)) (node (node (lf 105014166282395) (lf 1035914786183626782) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 573491) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 84667764621338) (lf 7449927751) (lf 7449927751)) (lf 3408183)) (node (node (lf 101166882300070) (lf 1144046257351671838) (lf 101166882300070) (lf 101166882300070)) (node (lf 876623) (lf 5682236760618164142088) (lf 876623) (lf 876623)) (node (lf 140203907735783) (lf 129754184122416) (lf 140203907735783) (lf 140203907735783)) (lf 3514795))) (node (node (node (lf 1206988890263601156) (lf 1135014319756378152) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 417811) (lf 9371846814931498893376) (lf 417811) (lf 417811)) (node (lf 16711950549) (lf 103363488743436) (lf 16711950549) (lf 16711950549)) (node (lf 9372081034554964132026) (lf 8781641078763290329156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416458905) (lf 1144031966183538774) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311925) (lf 806232303625043980) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 8191147080333092323342) (lf 140202699579551) (lf 140202699579551)) (lf 3326217)) (node (node (lf 35736342749209) (lf 963865988238589998) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 999895880608145456) (lf 106115691323553) (lf 106115691323553)) (node (lf 8120770601) (lf 10737991712) (lf 8120770601) (lf 8120770601)) (lf 3408193)) (node (node (lf 12685025453) (lf 1117024660258488360) (lf 12685025453) (lf 12685025453)) (node (lf 14832738501) (lf 720650711867850760) (lf 14832738501) (lf 14832738501)) (node (lf 132507124990128) (lf 130855037943876) (lf 132507124990128) (lf 132507124990128)) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 954870333587488792) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594819598) (lf 8486511174787770613804) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 846751501434454024) (lf 16040714383) (lf 16040714383)) (node (lf 8121131061) (lf 15838740588) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805698701) (lf 1035935128759353396) (lf 10805698701) (lf 10805698701)) (node (lf 1466535) (lf 9371972920119112007752) (lf 1466535) (lf 1466535)) (node (lf 8255135771) (lf 8707745985290935238668) (lf 8255135771) (lf 8255135771)) (node (lf 1139548161054703804) (lf 1071977664975962192) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 121506840682651) (lf 139654084452478) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100905971869) (lf 135799216144398) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321437) (lf 1062927584633421838) (lf 15101321437) (lf 15101321437)) (lf 3490073)) (node (node (lf 123708011454621) (lf 1135012669683630144) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910645915652) (lf 120958292295750) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930565189677) (lf 8191237162221244547104) (lf 59930565189677) (lf 59930565189677)) (lf 3178833))) (node (node (node (lf 1006706695) (lf 109964250284104) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622121) (lf 7084387492795500675124) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820741) (lf 1071931485487497224) (lf 6241820741) (lf 6241820741)) (node (lf 9298276040562678857908) (lf 8707863098672456384560) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 679955) (lf 954870336271843392) (lf 679955) (lf 679955)) (node (lf 8120639513) (lf 9372063005305799114848) (lf 8120639513) (lf 8120639513)) (node (lf 1567320846489067610) (lf 84671925010446) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9408965512754617893054)) (node (node (lf 18144022421519) (lf 1080950782188306456) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 87965628260384) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 129752707727386) (lf 7315693637) (lf 7315693637)) (lf 3440943)) (node (node (lf 11745435815) (lf 1135033560404557926) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 135805658841168) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167084) (lf 8781641058972081029152) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178845))) (node (node (node (lf 9740205152083657170950) (lf 878296496611885096) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132503030833321) (lf 8486367067296275890234) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248573974) (lf 8781289767206029213708) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 990899676335620164) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546515) (lf 1144024269602144328) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393243) (lf 1112485874110955528) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909938719) (lf 96766553096206) (lf 52232909938719) (lf 52232909938719)) (lf 3195139)) (node (node (lf 122606352326799) (lf 837761900137103400) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222010417) (lf 974928) (lf 35738222010417) (lf 35738222010417)) (node (lf 135255434215590) (lf 84670985846810) (lf 135255434215590) (lf 135255434215590)) (lf 3522871)) (node (node (lf 12550791341) (lf 8265006128515753967656) (lf 12550791341) (lf 12550791341)) (node (lf 12175328519692063621130) (lf 639585918575034376) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735727) (lf 12617039932) (lf 140203907735727) (lf 140203907735727)) (lf 3178861))) (node (node (node (lf 13758603405) (lf 878307491996762156) (lf 13758603405) (lf 13758603405)) (node (lf 1466515) (lf 1080987068756918336) (lf 1466515) (lf 1466515)) (node (lf 15101141145) (lf 120955675049996) (lf 15101141145) (lf 15101141145)) (node (lf 70926889492573) (lf 122052099571782) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 32437673615379) (lf 131956428505155) (lf 32437673615379) (lf 32437673615379)) (node (lf 11658900736126696718380) (lf 16577036300) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 9371954918371161194654) (lf 846754799969337358) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260685)) (node (node (lf 1297071879269629976) (lf 1135002774078980142) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 7121298999747529801888) (lf 103366106071100) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449976939) (lf 129753110380576) (lf 7449976939) (lf 7449976939)) (lf 3547567)) (node (node (lf 15906349229) (lf 9372062974519473537064) (lf 15906349229) (lf 15906349229)) (node (lf 14832738445) (lf 96766150443016) (lf 14832738445) (lf 14832738445)) (node (lf 1007733) (lf 14898937926) (lf 1007733) (lf 1007733)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 130304812884109) (lf 7084387488397454164012) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376005711) (lf 120955406614536) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 14898937936) (lf 2007219) (lf 2007219))) (node (node (lf 9961593097067773902854) (lf 1135014320024813612) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1098981675520925874) (lf 9150611986836148224064) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1117015867253227672) (lf 7231916387398939181068) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 114852675792889672121417788) (lf 1062970465587003462) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10404369013426299748362) (lf 1035953271707844708) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 103916399665309) (lf 98415686582284) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690051153) (lf 8191237152325639897102) (lf 53332690051153) (lf 53332690051153)) (lf 3244303)) (node (node (lf 10805829789) (lf 1135006072613863476) (lf 10805829789) (lf 10805829789)) (node (lf 869298094524989600) (lf 135802840023108) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040960235) (lf 792721500716531744) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 1089541) (lf 1116999920173121560) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 9298276000423524368428) (lf 131403519221903) (lf 131403519221903)) (node (lf 184723389923400) (lf 8191237149027105013768) (lf 184723389923400) (lf 184723389923400)) (node (lf 7852433461) (lf 8781532981377116962864) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805682313) (lf 878307492936286266) (lf 10805682313) (lf 10805682313)) (node (lf 1368215) (lf 1144046260170244168) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 1062926485121712140) (lf 14967070931) (lf 14967070931)) (node (lf 2089087) (lf 1071986461069115472) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682637) (lf 756690509506084888) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808194401632412) (lf 882803943590625306) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040483) (lf 8781650056275731136526) (lf 6913040483) (lf 6913040483)) (lf 3326235)) (node (node (lf 8265006124671624773784) (lf 1035945572509204566) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8412634141899923931268) (lf 16576938054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399517228) (lf 990879885126320160) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3342673))) (node (node (node (lf 4764917767) (lf 16107724956) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381430824) (lf 8265006135112823734324) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510330785989) (lf 990866693402886152) (lf 121510330785989) (lf 121510330785989)) (node (lf 2040055) (lf 8707746011679214305340) (lf 2040055) (lf 2040055))) (node (node (lf 5704458245) (lf 1116999922857476160) (lf 5704458245) (lf 5704458245)) (node (lf 12953526425) (lf 1135043461646352504) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 87970459942926) (lf 139103322218653) (lf 139103322218653)) (lf 70927023808577)) (node (node (lf 34636696870927) (lf 1144046256949018648) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114341567) (lf 1112510064977739808) (lf 17114341567) (lf 17114341567)) (node (lf 134156258156770) (lf 8781442897289941483546) (lf 134156258156770) (lf 134156258156770)) (lf 3309873)) (node (node (lf 1384489) (lf 1144050655263965304) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 999920075568562268) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1071944680835235872) (lf 1957999) (lf 1957999)) (lf 3342685))) (node (node (node (lf 13490266249) (lf 954870334661230632) (lf 13490266249) (lf 13490266249)) (node (lf 132504104607913) (lf 8412670162993851039802) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150857) (lf 8781343810401557757964) (lf 14430150857) (lf 14430150857)) (node (lf 16980599019) (lf 990899676335702084) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214797321) (lf 131955624009812) (lf 2214797321) (lf 2214797321)) (node (lf 35738222026805) (lf 135798813409288) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424395685918) (lf 120955809267726) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3416479)) (node (node (lf 7010483411371519295630) (lf 1116985077034582056) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 70922862534689) (lf 15839158380) (lf 70922862534689) (lf 70922862534689)) (node (lf 6913040425) (lf 84670985928730) (lf 6913040425) (lf 6913040425)) (lf 3506491)) (node (node (lf 128655344124066) (lf 1080973873006575656) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695939) (lf 6936669400828223897608) (lf 1695939) (lf 1695939)) (node (lf 8855513644349823500462) (lf 130854501072956) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342701)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994319) (lf 1080969475228434476) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731143) (lf 9127854088) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 122060555403356) (lf 2056419) (lf 2056419))) (node (node (lf 10671480967) (lf 1116999921649516590) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123072213014) (lf 1144046259633373248) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 7231970430594467725324) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 1071978764487606342) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 837756402579759250) (lf 1144039662764933220) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557138605) (lf 98415686975500) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332689952801) (lf 990869989521670158) (lf 53332689952801) (lf 53332689952801)) (lf 3178773)) (node (node (lf 12953329823) (lf 1035930179346415674) (lf 12953329823) (lf 12953329823)) (node (lf 1728707) (lf 1071964475467087940) (lf 1728707) (lf 1728707)) (node (lf 16040943843) (lf 8781442900588476366880) (lf 16040943843) (lf 16040943843)) (lf 3227975))) (node (node (node (lf 106501) (lf 107213659275304) (lf 106501) (lf 106501)) (node (lf 16040452239) (lf 1080969475362652206) (lf 16040452239) (lf 16040452239)) (node (lf 102157552558725185994768402) (lf 990866690986786824) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114357) (lf 1071953475719970864) (lf 16712114357) (lf 16712114357))) (node (node (lf 87970460827784) (lf 1026927929907249210) (lf 87970460827784) (lf 87970460827784)) (node (lf 4362543157) (lf 1080987070233313366) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 999876089399083020) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634616894) (lf 999920072146010204) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990879889489084556) (lf 963856092365504536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592315) (lf 990890334647713818) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 96767358402586) (lf 15772459235) (lf 15772459235)) (lf 3178785)) (node (node (lf 1859747) (lf 1135030261869674592) (lf 1859747) (lf 1859747)) (node (lf 98531217821735768226848834) (lf 135804450734160) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091621) (lf 87969520730144) (lf 139104396091621) (lf 139104396091621)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 139651064234110) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783081) (lf 9371810779537410097204) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 1062924287440945160) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 990895278289109052) (lf 2039929) (lf 2039929))) (node (node (lf 1243039680132431876) (lf 963880284506996808) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 16711622809) (lf 1112466082901360648) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344028) (lf 720654010402734094) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889394241)) (node (node (lf 86441664369572614550798358) (lf 864778000343236638) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (node (lf 134156258156740) (lf 882790194729222170) (lf 134156258156740) (lf 134156258156740)) (lf 3506485)) (node (node (lf 3288670217) (lf 9371846796239801221150) (lf 3288670217) (lf 3288670217)) (node (lf 13490487432) (lf 630578719320277000) (lf 13490487432) (lf 13490487432)) (node (lf 13503584176538449985582) (lf 11811815472) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3318163))) (node (node (node (lf 221195) (lf 1035935127954047016) (lf 221195) (lf 221195)) (node (lf 434227) (lf 1135039059975962682) (lf 434227) (lf 434227)) (node (lf 16711868617) (lf 8191075021639542636556) (lf 16711868617) (lf 16711868617)) (node (lf 17114816731) (lf 107760730112068) (lf 17114816731) (lf 17114816731))) (node (node (lf 10805780631) (lf 1026938375871692886) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 98415418540040) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 9530507278) (lf 140202833862815) (lf 140202833862815)) (lf 3178761)) (node (node (lf 8191210140627843072142) (lf 131952939335724) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268288241696) (lf 96762392371248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121000009) (lf 96767761055776) (lf 8121000009) (lf 8121000009)) (lf 3309885)) (node (node (lf 59926672416781) (lf 9150593959243499175976) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925315) (lf 8707556831907562078216) (lf 1925315) (lf 1925315)) (node (lf 132507192107185) (lf 120959433146436) (lf 132507192107185) (lf 132507192107185)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 878294296514854936) (lf 1597573) (lf 1597573)) (node (lf 11142112670088899641358) (lf 1080973873275011116) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7449731087) (lf 8707655911099364409352) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 129757271130206) (lf 1859763) (lf 1859763))) (node (node (lf 13892968591) (lf 900827139937992756) (lf 13892968591) (lf 13892968591)) (node (lf 1515671) (lf 9371909869724328706120) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 882782497476739084) (lf 8255168603) (lf 8255168603)) (node (lf 139104664395965) (lf 130850474541126) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 981886983952621714) (lf 1144040762276560998) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139101174472877) (lf 882803942785318926) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313249) (lf 78073916080142) (lf 70925010313249) (lf 70925010313249)) (lf 3326229)) (node (node (lf 123705863938201) (lf 1008911880117026880) (lf 123705863938201) (lf 123705863938201)) (node (lf 11953868501719538221060) (lf 12013142086) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056427) (lf 882793492593016864) (lf 2056427) (lf 2056427)) (lf 3195211))) (node (node (node (lf 13221568645) (lf 107214464581684) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 1144046258425413678) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 990866690986868744) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547861) (lf 1071953475720052784) (lf 16443547861) (lf 16443547861))) (node (node (lf 96767761809544) (lf 1135014320964337722) (lf 96767761809544) (lf 96767761809544)) (node (lf 4362543145) (lf 1117024664016584800) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 8191345237617185357836) (lf 68725987057749) (lf 68725987057749)) (lf 1148555360443678910)) (node (node (lf 1302559) (lf 6346391613663047041048) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 10738393120) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 10335420442) (lf 1876069) (lf 1876069)) (lf 3457315)) (node (node (lf 6912532515) (lf 1117018062383415396) (lf 6912532515) (lf 6912532515)) (node (lf 1646665) (lf 129754385449040) (lf 1646665) (lf 1646665)) (node (lf 132507057627309) (lf 1071944679627030560) (lf 132507057627309) (lf 132507057627309)) (lf 3424599))) (node (node (node (lf 9740061028098481635332) (lf 131954482855966) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174686383) (lf 1135039059573309492) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 7231763265011608305676) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708437688) (lf 103362683519036) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5838725143) (lf 131954818703432) (lf 5838725143) (lf 5838725143)) (node (lf 12819341499) (lf 12013600776) (lf 12819341499) (lf 12819341499)) (node (lf 1826911) (lf 8707583856803861233678) (lf 1826911) (lf 1826911)) (lf 14167680482238152835136)) (node (node (lf 122606352326811) (lf 131951999811614) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738356260913) (lf 1466438) (lf 35738356260913) (lf 35738356260913)) (node (lf 6912794663) (lf 999883785980395546) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 96768366002312) (lf 8264916056523206393896) (lf 96768366002312) (lf 96768366002312)) (node (lf 647179) (lf 78074452492296) (lf 647179) (lf 647179)) (node (lf 132507192058063) (lf 130853695766576) (lf 132507192058063) (lf 132507192058063)) (lf 3309929))) (node (node (node (lf 147337511018506) (lf 1144021519011135528) (lf 147337511018506) (lf 147337511018506)) (node (lf 1482931) (lf 1080980471687053376) (lf 1482931) (lf 1482931)) (node (lf 16711852233) (lf 107761535320076) (lf 16711852233) (lf 16711852233)) (node (lf 2072701) (lf 990899678751719492) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 1026943873429831776) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311917) (lf 9395658764) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699514015) (lf 8707655914397899292686) (lf 140202699514015) (lf 140202699514015)) (lf 3178765)) (node (node (lf 53328528793625) (lf 1008901984512376878) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557171377) (lf 1112511165563125808) (lf 106115557171377) (lf 106115557171377)) (node (lf 1621361843396739112) (lf 10738073632) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3440961)) (node (node (lf 11879686285) (lf 1135039058768003112) (lf 11879686285) (lf 11879686285)) (node (lf 15906480325) (lf 720650712538939400) (lf 15906480325) (lf 15906480325)) (node (lf 132507124990128) (lf 13154385988) (lf 132507124990128) (lf 132507124990128)) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 1008913529116033048) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 1080987067414741036) (lf 11879702695) (lf 11879702695)) (node (lf 130856783569038) (lf 846751502105542664) (lf 130856783569038) (lf 130856783569038)) (node (lf 8389566565) (lf 7231970450385677025328) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879440525) (lf 131954483036212) (lf 11879440525) (lf 11879440525)) (node (lf 1466519) (lf 1080990367828721736) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 8781532961585907662860) (lf 14967087323) (lf 14967087323)) (node (lf 1139548161054572732) (lf 120954869743696) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386186381) (lf 1135043458626453624) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 1062927585371848718) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025212065) (lf 1071934784022380558) (lf 123710025212065) (lf 123710025212065)) (lf 3162395)) (node (node (lf 12953329817) (lf 1144019868938387520) (lf 12953329817) (lf 12953329817)) (node (lf 125907840344261) (lf 122057803939910) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792478765) (lf 8707745996286051516448) (lf 68726792478765) (lf 68726792478765)) (lf 3211601))) (node (node (node (lf 4764803079) (lf 116561320050772) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605737) (lf 8264979113515059462196) (lf 35737416605737) (lf 35737416605737)) (node (lf 7852499029) (lf 74775381278728) (lf 7852499029) (lf 7852499029)) (node (lf 991351) (lf 8781650074967428808752) (lf 991351) (lf 991351))) (node (node (lf 1812127763) (lf 1008913531800387648) (lf 1812127763) (lf 1812127763)) (node (lf 12953526453) (lf 1080990369707769956) (lf 12953526453) (lf 12953526453)) (node (lf 1567320846287716436) (lf 7231817309306648477710) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 70927023841401)) (node (node (lf 52229017165847) (lf 6862999526919656341528) (lf 52229017165847) (lf 52229017165847)) (node (lf 8523341871) (lf 98417028677664) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 130852219371546) (lf 7852564549) (lf 7852564549)) (lf 3457327)) (node (node (lf 15503532199) (lf 136355549249656) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 8590590003) (lf 5436416071) (lf 5436416071)) (node (lf 8855504637150434525356) (lf 990879887542419488) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195229))) (node (node (node (lf 9740205152083657170948) (lf 878300894658461736) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12953460909) (lf 1080969476167958586) (lf 12953460909) (lf 12953460909)) (node (lf 14967038163) (lf 84671790792716) (lf 14967038163) (lf 14967038163)) (node (lf 8523833435) (lf 999906875724578884) (lf 8523833435) (lf 8523833435))) (node (node (lf 14429708439) (lf 963886881576763476) (lf 14429708439) (lf 14429708439)) (node (lf 12819325083) (lf 846751500763291656) (lf 12819325083) (lf 12819325083)) (node (lf 69825364451359) (lf 103363622961166) (lf 69825364451359) (lf 69825364451359)) (lf 3227907)) (node (node (lf 105014032031887) (lf 900812294920405032) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221944865) (lf 2023504) (lf 35738221944865) (lf 35738221944865)) (node (lf 135255904018598) (lf 990876586591518746) (lf 135255904018598) (lf 135255904018598)) (lf 3359035)) (node (node (lf 102266259734690) (lf 1080969474959999016) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695949) (lf 8190993954647226564616) (lf 1695949) (lf 1695949)) (node (lf 132507191861423) (lf 12617121852) (lf 132507191861423) (lf 132507191861423)) (lf 3195245))) (node (node (node (lf 13758734477) (lf 900827139401121836) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 9150593972437638709312) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 122055186694156) (lf 16711950489) (lf 16711950489)) (node (lf 70926889492541) (lf 129749620490310) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 50031738740763) (lf 131956429316192) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557187765) (lf 846753699786547212) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 846754800640425998) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293453)) (node (node (lf 1297089471455674392) (lf 837768497206870068) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 869299194305118384) (lf 135802303070268) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315742819) (lf 130852622024736) (lf 7315742819) (lf 7315742819)) (lf 3178821)) (node (node (lf 15906218125) (lf 9372080988917983051816) (lf 15906218125) (lf 15906218125)) (node (lf 15906480269) (lf 103363220307976) (lf 15906480269) (lf 15906480269)) (node (lf 111830139851395718072385586) (lf 15838576710) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3506553))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 1062952877965025420) (lf 9297996777246626889772) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 122054918258696) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 15838576720) (lf 2056439) (lf 2056439))) (node (node (lf 9961593105863866925062) (lf 878307492130979886) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1098981675520925874) (lf 1080990367291850816) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1117010369560772760) (lf 792710504929165324) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852565098911132447113276) (lf 1071977664975962182) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85232590957989897410068490) (lf 131956697751652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399599773) (lf 76973800554508) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329693) (lf 8781532962685419290638) (lf 70925010329693) (lf 70925010329693)) (lf 3260687)) (node (node (lf 123705863954589) (lf 864793393506025530) (lf 123705863954589) (lf 123705863954589)) (node (lf 565315) (lf 999906881429028932) (lf 565315) (lf 565315)) (node (lf 15906726115) (lf 8117360113933724549152) (lf 15906726115) (lf 15906726115)) (lf 3342661))) (node (node (node (lf 872488965) (lf 1135014318682636312) (lf 872488965) (lf 872488965)) (node (lf 11745419407) (lf 9372062976718496792620) (lf 11745419407) (lf 11745419407)) (node (lf 184724396580942) (lf 8781532959386884407304) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980582645) (lf 96762392526896) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879424137) (lf 900827140340645946) (lf 11879424137) (lf 11879424137)) (node (lf 2023575) (lf 9372081006510169096264) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 1071933684510670860) (lf 16846151899) (lf 16846151899)) (node (lf 70927023726687) (lf 129750962896976) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121508719763613) (lf 783712107270357016) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298010295745849426076) (lf 98416626024474) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7181475939) (lf 87971265249306) (lf 7181475939) (lf 7181475939)) (lf 3359007)) (node (node (lf 1335331) (lf 1035951070067343456) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 120952453726259) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590572) (lf 999887084515278880) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342675))) (node (node (node (lf 4765048839) (lf 136352529350776) (lf 4765048839) (lf 4765048839)) (node (lf 1369129474381414440) (lf 8486367063997741006900) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832804037) (lf 8707863076682223829000) (lf 14832804037) (lf 14832804037)) (node (lf 2089207) (lf 8781532987974186729532) (lf 2089207) (lf 2089207))) (node (node (lf 5704687641) (lf 1135014321366990912) (lf 5704687641) (lf 5704687641)) (node (lf 16711688377) (lf 1144050660901109880) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 6493974567954688507918) (lf 139103053717661) (lf 139103053717661)) (lf 70927023611969)) (node (node (lf 52228882915343) (lf 783713207050420254) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 11811577904) (lf 12819325103) (lf 12819325103)) (node (lf 129757741859012) (lf 7231970438291049119770) (lf 129757741859012) (lf 129757741859012)) (lf 3326257)) (node (node (lf 26940786663433) (lf 1144052854287220860) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899512329) (lf 135804451029084) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324271) (lf 103365904662576) (lf 69826438324271) (lf 69826438324271)) (lf 3162463))) (node (node (node (lf 7379454317793297612932) (lf 963877533915988008) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686377) (lf 8486457139288823463994) (lf 16174686377) (lf 16174686377)) (node (lf 15101255881) (lf 87970325725196) (lf 15101255881) (lf 15101255881)) (node (lf 16980599003) (lf 999906875724660804) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825475609) (lf 1117009268907638868) (lf 3825475609) (lf 3825475609)) (node (lf 35738222026797) (lf 135798813491208) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862875) (lf 122055320911886) (lf 140202833862875) (lf 140202833862875)) (lf 3514795)) (node (node (lf 8191075032088930599054) (lf 1134999475544096808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862469153) (lf 15973376110) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121016393) (lf 8191345245313766752282) (lf 8121016393) (lf 8121016393)) (lf 3522875)) (node (node (lf 1417261) (lf 9298059825442386935848) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 693629114103578632) (lf 1794255) (lf 1794255)) (node (lf 9372026984762365821102) (lf 12617515068) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3211649) (lf 1106053) (lf 1106053)) (node (lf 61027123601455) (lf 9150449846254446313516) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302181903) (lf 7231916385199915925512) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 129757136912476) (lf 2056403) (lf 2056403))) (node (node (lf 11745222791) (lf 1135014320159031342) (lf 11745222791) (lf 11745222791)) (node (lf 1515699) (lf 9298276011418640646208) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 846753700457709580) (lf 6376104027) (lf 6376104027)) (node (lf 139105067049149) (lf 122054381387846) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 981871590655615122) (lf 131956831969382) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115557138589) (lf 693632411363393550) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329633) (lf 999877188910628878) (lf 70925010329633) (lf 70925010329633)) (lf 3195157)) (node (node (lf 15100813471) (lf 131953878859834) (lf 15100813471) (lf 15100813471)) (node (lf 1859779) (lf 1112519962998456388) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 7231970441589584003104) (lf 16846282987) (lf 16846282987)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 107213927710764) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 9371846805035894243374) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 999873890375745544) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 990888681219424304) (lf 16980549861) (lf 16980549861))) (node (node (lf 96766553849992) (lf 1035935129162006586) (lf 96766553849992) (lf 96766553849992)) (node (lf 3825639465) (lf 9150621006130030886998) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 1062926485121794060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140204578824415)) (node (node (lf 990895282853224602) (lf 1035913686403563544) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362592303) (lf 1062947928685772826) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 103364428267546) (lf 15369789603) (lf 15369789603)) (lf 3211553)) (node (node (lf 1368103) (lf 1144037461124431968) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 122057803939920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057823949) (lf 990879885126402080) (lf 132507057823949) (lf 132507057823949)) (lf 3539285))) (node (node (node (lf 747680011046158471) (lf 900827138461597726) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 132503030849705) (lf 9371846808334429126708) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269653364932) (lf 1071931486695702536) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8658034745) (lf 999902477678067772) (lf 8658034745) (lf 8658034745))) (node (node (lf 2080579607) (lf 1008916280780783688) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 806229004821676040) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 720654011073822734) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926620958785)) (node (node (lf 86441664369572614550765582) (lf 963857192145567774) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 13154803780) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8191237158922709663770) (lf 1892455) (lf 1892455)) (lf 3522869)) (node (node (lf 3825541129) (lf 1080987066475216926) (lf 3825541129) (lf 3825541129)) (node (lf 647235) (lf 630578719991365640) (lf 647235) (lf 647235)) (node (lf 13503584176538181550126) (lf 120958090969136) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342687))) (node (node (node (lf 1155085) (lf 131954482937896) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 1144046259230720058) (lf 483379) (lf 483379)) (node (lf 16711868569) (lf 8781370831999322030092) (lf 16711868569) (lf 16711868569)) (node (lf 17114816699) (lf 8191345268403510935620) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893321) (lf 131955758227542) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860077) (lf 806222408020246540) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 7231916388498450808846) (lf 140202699612375) (lf 140202699612375)) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 810743600907714606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 96765009854512) (lf 106115691421873) (lf 106115691421873)) (node (lf 8120999977) (lf 103364830920736) (lf 8120999977) (lf 8120999977)) (lf 3350935)) (node (node (lf 59927477723149) (lf 9298167911833444024360) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925339) (lf 8781343808202534502408) (lf 1925339) (lf 1925339)) (node (lf 16175186156) (lf 122058944790596) (lf 16175186156) (lf 16175186156)) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 878307490654584856) (lf 1204359) (lf 1204359)) (node (lf 11142328850567662002214) (lf 9371846803936382615596) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040845519) (lf 8781442887394336833544) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 130856782774366) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927837191354310790) (lf 1008913530995081268) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 2023609) (lf 9371954905720602493000) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 882782498147827724) (lf 6376087579) (lf 6376087579)) (node (lf 139104127525053) (lf 999920069864292432) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223397517) (lf 136355549569144) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472861) (lf 98415820718094) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 990869989521752078) (lf 70925010214945) (lf 70925010214945)) (lf 3375385)) (node (node (lf 12953329821) (lf 1035933477881299008) (lf 12953329821) (lf 12953329821)) (node (lf 11953940559313576148996) (lf 7986610246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 882793493264105504) (lf 1941613) (lf 1941613)) (lf 3260747))) (node (node (node (lf 13221601413) (lf 107214867234874) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365801) (lf 9298276001523035996206) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820755) (lf 999873890375827464) (lf 6241820755) (lf 6241820755)) (node (lf 16443547829) (lf 8191345257408394657840) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 1144021520219095098) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 1135039062526099552) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861204) (lf 8781641047976964751372) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1148555360443547838)) (node (node (lf 18144022454287) (lf 6641539518842936737816) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341791) (lf 16577200160) (lf 4228341791) (lf 4228341791)) (node (lf 6778806341) (lf 120956614574106) (lf 6778806341) (lf 6778806341)) (lf 3457325)) (node (node (lf 6912598055) (lf 131956831649894) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453701) (lf 129750358917200) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 87969520812064) (lf 139104127590573) (lf 139104127590573)) (lf 3490135))) (node (node (node (lf 9740205143286557491204) (lf 1116999920575774750) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 106114751766697) (lf 1144046258828066868) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104422856248672278) (lf 639588117598289932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 1062952873400860732) (lf 2056315) (lf 2056315))) (node (node (lf 10671562903) (lf 1117002671837872200) (lf 10671562903) (lf 10671562903)) (node (lf 12685107355) (lf 9127780360) (lf 12685107355) (lf 12685107355)) (node (lf 53332690001951) (lf 8781370833098833657870) (lf 53332690001951) (lf 53332690001951)) (lf 14167680481138641207360)) (node (node (lf 122606352326807) (lf 1144001177240715294) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356162593) (lf 2023494) (lf 35738356162593) (lf 35738356162593)) (node (lf 135255904018658) (lf 1062934181703106586) (lf 135255904018658) (lf 135255904018658)) (lf 3473719)) (node (node (lf 828759099802173576) (lf 9297933724652820332584) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 876611) (lf 6493893499862860808200) (lf 876611) (lf 876611)) (node (lf 132507192058031) (lf 11812208688) (lf 132507192058031) (lf 132507192058031)) (lf 3441003))) (node (node (node (lf 1206988890263601156) (lf 878300894926897196) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1532083) (lf 9371900858127027437632) (lf 1532083) (lf 1532083)) (node (lf 16711852185) (lf 9395814412) (lf 16711852185) (lf 16711852185)) (node (lf 70926889607277) (lf 8781650085962545086532) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 828750302635278472) (lf 1035951072684589152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570810925) (lf 12013633548) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194702) (lf 8781442890692871716878) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195149)) (node (node (lf 53330676293663) (lf 1035923582276649006) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171361) (lf 1112519961656279088) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621361843262521384) (lf 120957017227296) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3473729)) (node (node (lf 15906250925) (lf 1144046258022760488) (lf 15906250925) (lf 15906250925)) (node (lf 13758931085) (lf 8191075019440519381000) (lf 13758931085) (lf 13758931085)) (node (lf 16175186096) (lf 655430) (lf 16175186096) (lf 16175186096)) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 1026927927625547800) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 8781496930589865377800) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566549) (lf 882802289357127728) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805698697) (lf 1116999922052169780) (lf 10805698697) (lf 10805698697)) (node (lf 1564839) (lf 9371981927318366765128) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 76971183226892) (lf 14832853203) (lf 14832853203)) (node (lf 1139548160517701820) (lf 1062971565098647632) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 121506572230797) (lf 1144050657881211000) (lf 121506572230797) (lf 121506572230797)) (node (lf 7084401006900703232156) (lf 12013748250) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321377) (lf 78073916162062) (lf 15101321377) (lf 15101321377)) (lf 3195163)) (node (node (lf 15100813465) (lf 131954818383944) (lf 15100813465) (lf 15100813465)) (node (lf 125908377247941) (lf 135805524607046) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792429613) (lf 8781532972581023940640) (lf 68726792429613) (lf 68726792429613)) (lf 3244369))) (node (node (node (lf 1543626759) (lf 123158389817440) (lf 1543626759) (lf 1543626759)) (node (lf 11215908654132681343016) (lf 8486340042399976734772) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509879364) (lf 8191345235418162102280) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1040503) (lf 8781713125362212110384) (lf 1040503) (lf 1040503))) (node (node (lf 10403111059) (lf 1026927930309902400) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 1117024664285020260) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846489067604) (lf 693632412638461966) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 70927023841377)) (node (node (lf 52229017165839) (lf 1080969473886257176) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575611) (lf 135800424022048) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681093) (lf 7231916395095520575514) (lf 130307497681093) (lf 130307497681093)) (lf 3178801)) (node (node (lf 15503515811) (lf 138554572505212) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 12013535312) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368015970476) (lf 8781650066171335786528) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244381))) (node (node (node (lf 10268778631) (lf 878304193193394216) (lf 10268778631) (lf 10268778631)) (node (lf 132504104607917) (lf 9298023806540972556346) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038103) (lf 693631313126834188) (lf 14967038103) (lf 14967038103)) (node (lf 8523833403) (lf 1062957271447289924) (lf 8523833403) (lf 8523833403))) (node (node (lf 1253401) (lf 1008922877850550356) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 846775145363636232) (lf 16845856923) (lf 16845856923)) (node (lf 69825364418591) (lf 107761669537806) (lf 69825364418591) (lf 69825364418591)) (lf 3252619)) (node (node (lf 122606218076303) (lf 1026913084487008296) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862567473) (lf 14765416540) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108016365720846502) (lf 999883785980477466) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391803)) (node (node (lf 128654538801314) (lf 9150449844055423057960) (lf 128654538801314) (lf 128654538801314)) (node (lf 1679555) (lf 8707502788712033533960) (lf 1679555) (lf 1679555)) (node (lf 140203773452463) (lf 120958896275516) (lf 140203773452463) (lf 140203773452463)) (lf 3244397))) (node (node (node (lf 918828892453707908) (lf 1035935128222482476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094107701) (lf 9298167925027583557696) (lf 4094107701) (lf 4094107701)) (node (lf 16711753881) (lf 129751768203276) (lf 16711753881) (lf 16711753881)) (node (lf 70926889361469) (lf 130849266335814) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10404224882845061103626) (lf 1117015865977405536) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115557187757) (lf 882803942651101196) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918370892693662) (lf 8781496933888400261134) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326221)) (node (node (lf 1297089473536073758) (lf 1008905283047260212) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 869299194305118368) (lf 107764152582212) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255283307) (lf 10738466848) (lf 8255283307) (lf 8255283307)) (lf 3195205)) (node (node (lf 103915728511117) (lf 6862999537914772619308) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097415308) (lf 107761266884616) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056437) (lf 15972810822) (lf 2056437) (lf 2056437)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p30864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c3ee85a51f6d2f6e6ed81eb1bf91b5e1e98fad0b4a102411a8fa517e633ec1af86d717b63e9c0528ccc9f4f10242028d0f0fc21fa43e087dd1002203c20083d10a2e1b4c3528fa7097634327d3c49d1f4d1b5e20484051a1e101c68987e10fd21f043ee8801101e1e7420083d100a202cc28f8fc51a1a1a7c28884b708521b5c53f8433076a19340ce848a9f8b0fec092849d09fa132c26786af1f6b18c434d4bf39f4a0f4c7d685a50fc21fa43e082351f8a026460d809b07020f441af809917e6145c7da84bb18593ed65f98517080a30bc28d8fb49f8b3e9404d83d31f5a16943ee88010f3a3f146c885171f8f0f242144fc587a63eb42d287dd10021d041af8fc3839a091a7daca0b00f226527d2cfad08123ed47d28c569f6b0f4c7d685a50fba20043a084011f863ed404f8bcd1f4b00b47d24fb59f7e01247da80969f870f4c7d685a50fc21fa43b587dd10021d0420384011f82329c647835f1f7b090c104809700323ef27e0c0271f493efe11a80b49f6b0824121835f06ce36427d6c40708123a446888e5106be3efc04d84071d2210246888e5106be10047df8fb5080a3a2c11a83811b52145c02988bd14163a1403e849d1f593efe7288401194a3edc40087410486082404b8019009230c401380730dfa1f343b68fbd85f23eee1678fb98b2207927dbcca507aa1bdc03a4fb59ca20d7c2028e8b0a06014c28d8e849ddb12a408740539dda32942048d1107a212ec3e187c10f7a1f343f488010fc61d143d0872f048e10a404c809b18623ec402981809ddb0f541e88eec9f6701e45084faf87a63a2c7d78e4e9f630f4c6d48d911f5f07ac2d24fad89fa29ec2e885f49f57009c0394fa99f061e8a7d3c51b09f93e961e98f8e9f47192c32385009f43192c32384f69f3f058c1a780969f3b0a6c30a85589f273e4c03949e583aa27927cdc4031f3614447004f9b880637a420183f31bf13e6601380589f2f0b5c0884d2982b6057c69447299f263dea391c7e90e45034e081810501a61ca40a74f95806a019a7c9c6f51f231ffc38e8f569ea71f6c3f187ff0f9a1c7437e8f529f1f3e140394f8d880a37ea7c5c68103de3af62d28ebd00e93e267bb87c29f0f09ec13c80229f0b3af42d24ef9804e073477c417981be05e403381c5048d3e0e3e687449f031e943e2842307a212e27a8c02f1ea13dfe0088f7d87fa01fa772c3f91dc93dee034802d00e13de6289842880ef00b403b8ebd0b453dde3e687e289ff0fdc03f44fb89fe0f9c27d45d18bb217441f84f1f8c8e0d2c78f46b78c8e1ada7bac3090cd21a6a7b9c03507960e9a380c7010ffe1bb27b8c51d099d1e663cc83da9edf1dfc3ce4f6d88463dae37f876f0f493da61a2837c9ecf1fdc3784f6590021f727b1c62b0ca93d861a2838285a709bc16946558c8a0b2c32a4f5f892e051c0804f5d85420e0a7adc19b07013d660cb83809eaf02e40804f559e9e01ca7a9c071000604023bfc8010efd3c1e78383969ea301c41ca8f4f8dfe1dbc3c34f4d8f8e1ffc3cd475d90121d727a5c26701613d260de855a9e8f0a8407b4f4581aa10ac22c4f438c8a195278dc6451e353d0607881a49e7f110430b4f3d8c5e16b434c4f3b86860e0a79cc64505963c6a79bc34f0bc905ae317816a9e6b0b0c1a2826506f93bee31982888e9f0534394c28d1df61ca2374c6e90e9d0c4632386630d650a1e13a8311057a18cc1434f238c923c8a372c6e50ebe0b42799c62f0d390a2e13a828a9e63198c34d4f2f84ea0af4143416b8b5a1a6a0b3c167054205aa796c2610bf13cae37b8f2990021cba793c62f0b5a150c30686988ef31ba43bc47198ff61c62792c6450c523c8c14986548fdf191431682c10ca91bae37587ef0bf93c8e295855a9e431dcc3a5c8030e953c7e33786b68ea31bac3a8828c9e3b07042eb855c9e37189c32a4f198c220aa23b8c63705111c6e3b883688dcf1b9c38d4f1784ee191c3378616850b09d4142428984ea0a2278ac3351e27196c168c26f05a11ec640487b09e23198c35a4f0f872a032c786c7830e271fa438946a38946043a141c27505051a7e35185ff0d3d3c2e31786a10a9b18342a245478c621a821c2c5470c0215321c0c38505220e024efc9e313b61b0c4ef4f0995122b143608ac68fab0d1435b46e18dc21f52783c7df1e0b1fdc3c04f038586075c780c29f06f9116e321845a9d6300dc7584eff851a3bf639d8efb8ff61d5239ec7ed0e7907660de855c83ab075414981d89df301cc77bc2411deb1bdc40087409dab0f0476a4ef384461792778c3870a7600ac1cb46df80e61be436f8781072d3bbe29d85a29ddb01d4775c4bb1dd31bec773c7e90f813b962c583f09dc716141f84ee1835a185a76fc1fd0b793b7625286169db708440434ed98b1607f42df4ed789520fc2039c06900e53b5601e8058810f01ac0434ed3858a0e0a768c5fd0f663b3e40187f08f131ffc3c44ecd851a1d2440487509d9703940be4ec98086021a763c3510cc63ada762c6f51d871ffc3804ec18ffe1c7275fc71f10021c0a75ec7e30f9a1bf275dc32d04de0b9c1684eb98856115a75bc64709da1ada75ac34b0cde0b82759c41b012d3ac61fb83a48abf07042af4aa18ac62a8206cc46101b2122a757c079040d2abe3208643155d28ae196832f14550dae15682e506d5) (ReplayFast.packedGroup 6 0x1f8e02984030e8b0d7c6db444d817a014c205840307aa0f4c2268e97195a3e2c74f444d817a014c207840307aa0f4c2268c591a2e3e2c68d444d80a6100c20780bd089a0d74206823508021d140298403017a103c226840d07a607ac583813502be2c6c34085a50fb61f8c3ff87cd0e3a1bf472a4b1b97562e9c6558ff91ab92c1e0298403081a02f45838235080208b47d3472b8fa61caa583c3d507a63a6c7c58cb0889b0f541e98db31b5e3e2c63540bd80a6102c2018e050a36014c206840f0816100c11a840107a60e0405e844d1a32347468d8ccf1a3e07ac1ae867d0b4a1f6c3f087ff0fd21c743b58b7d026a102c201840f1a3212742068d1d16322c6c1fd840105f20b3c5f38b0719812df624e84fd05f20fec16785911f7e0fc42ed88c2889b102c201844d1c092c1e08f899b1072044c26583f1018218c47ef444d8806381c24e80bd046a0e041e981eb160e11342d287dd0fc220043f487410ed60d741fd82351fa63f642fa444d87f6103420184010cea19f426784c917863aa45df811f086611346b28e6d0172394404c8c3c960f07ac05e840307a636dc33e835f0b4a1f74400874101323f0c5fa40bd881e100c1e98b07017a316468d8ffb1a3d2c1e205840307a632b47518e9f03da19f47c28f0e817b10342078403046a100424e8ffd06ba02f43a2cbb3176e32bc0f48c310dfa1f343a2824304123e9c09a815f1ff2358205ec35d081a103c20183d303d62df409a815f1f9619f42d287db0fba1f843f187ff10021fa43e6871d0e821dac37e8c31048e090c5838c610362103420783d507a20be417d826f055e0cd408080bd1df93f2e6598bc1177a3fe46b24b7d83d60d7411a840d080610041e98fa709fa08245be867d0b4a1f744008fca96fb0e0475485db16f93ff61e98db31b6e31ac7fdc1eb0cfa16943f187cd0dfa30c27fcc35d07aa0f440f48c310dfa1bd437b87cd0ffe20043a2871d0e5e090c1238101020605ec0d88335017a0ae477ec28d1dfa086a7facfef0c2d3f661ae8243041210047e2cfc505f13f4e5068079133134ae09a815f17ce34aa787c40b080630c46564e5598622f9c6304e5180620f3c07283bb1e1d393e017853b0dbd393625c8e4b9f5a1e725bdc7dd10021e72029cfd91ca2014c5bd8e4d0cf639525edc20904852dee7ec8e4b081233ec2028e4f17b6014c33a8b7b0136146c6c883fb093a08d42678e5507020d9c28b807914152dee7ec8e4b080a393c28d8b7a96fb081c5064b7b9fb2392c64784051c9e12742038e5317b62dec5be8e5100a619d42008ff51fee3f4c7204ff787e611327e9c40919f6027c60d80271fa53fd672a8e4b046a36441c083670a2e17e453d4ff381963fc6377870f90021c3a02ec05d0002016a7f0c2470de21fdc3a14f079dde14ec783444d8716132422684451fc11c463fb87108f6b1fec3da4fef871e164c1f84fed8b2a164c30b4feb81ca2f9c0bd8fe98e3a1ffc3964fe7803207727f2c22d1f913dc624e8f709fc706043d287338ede1cca7f0c3f11fbf163c2c686169fbb0d740bf4fdb83ca006404b4fd387a63f4c0394fd99bfa014c33e8e009faf0e2c01a83cb07493f5600c81e49fa71bf43e687e31ddd3f467e78e7f082239ea7e7c407080a3a327e6c1551dd93ebe16781e29f2312a40884f8d835a07927abc38f0c2d1da640087689ea70b141bd4ebd8a0e12ea654c2c306f92fce00881128fbf0fbc0f24781886612f2029c0531bed1b5e2548114883f1dbc37f405387a610245ed86d700a6344467d85a50fb61ffc38e8409083e333420484051a1e055465f813517cd107e20487e10fd21f046548d0d0fc61f3437e8c3118ae0fec2028d0f093a0d743b587df0fee1e043ee88010e5e04d41e7817b02fe0bec281841f018e030c5f98395197e340408f8d49888e132a618c3d500e9014e36b8135080a0f541e8805302b605447d78d5501363d4c65140538dae04d45ed840500a6393c728815f1a920f4c5f985a497cf0f541e88f5680a73e340298be68e631fa43984be797b61b5c09a815f1f223af4618809917cd3f2e3a0824298630f4c5f985a5013230c25f9c3d507a22fca75ec6d7026a2f6c11a83d507a63f2c62f8ebd1aad3f2e1ea83d307a23f2c2d2872919493f2e1ea83d10fb63ec63ff871d020608b41678d298b22081c0f040539a52014c6b94fad90021ef2694c6d702be3eb45ed81351f220f541e983d11a5216947d88d5706ba3f0c3a088010e3e3d5a7e4c5910bcd34a61fd81350fb61f743ff88010e5e34a41ae80e502f534a638e849d026a10041ea83d11a5208b47e280b9020d3f161678fbf8b22079401083f09f5b01447df4f91880e0f541e983d11d2235642d28bf39f221f6a36bc40917b61b5c68a8bdb0dae2fcc72a4ca987a23f125f9cbdb0dae2fcc04f8c3317e62f6c36b809b19513a560e6805899533a4c7e08ca897e72f6c36b8bf3013230cc5ed84051f5a0d7474a8fc91f5d3a567d68e9500a70f4c5ed835d00a63f2c2d240539d0a144c0294fcb86ba3f263ee88010e823f0a7e2c5130975014e5ed80531d093a567d6835d080e2f6c36b8bf308020f4c1fd849d1d2a3a4c2d287dd10021d041218209012e006c7dbc59107e13eb65ed86d71b592fce11a84011b5a0d745f988010e82090c1048fa7812e3e9602480b497e7)) (q (ReplayFast.packedGroup 6 0x1eec25c4f9d80763b6a1d9c54f08a20eca406c491020514e629c87928ecf1d9c4064f938b4a3d7e1ec84ba885b10ec1cd40bb886e114c05d842c80173b04248810100161d527a8c4911e8b02e40824efd8aa60ec275cc76705a13a9e01380709d2b00ec0424e4f83da3eaa695c6f700e92c1e0398001010d2a861088ec89023051c3e98809800e0212401c57b04221732400c3f31ee51ffe3d6843e8ff7106c583458f8c0e163a3fbc0691ea11ca6036872880ef01a403b46df805e1b7a06cc64b01b11fd60168f928fe7100c77e47ed88063a9a3f3c4031d291f661c38e4e8faf190c7a247d380da3d7a1cac38707290e661c3839887370e1c1cd4397870e0e5a22bc64308ad1f363218eb88ca318f432844598c861162356c63f0d591aae31f86aa87670e241d9410780da041a07fc06d01fd04160368104820701b408143ad87120eb21d8c38907611f1e2b08aa0820301b4080408980d60222140c26d0501020e0358082811701ac045408580d602121d7c389075d0dae196836a80e301a4038407580d201d23bdc77b1a551eae20d8fe48ef7100c7e747678ef61d9a3c9c7fb0f251cd63fd87348edf1fec3d546e38ede1b8a392c76f0e491c563b787148e171dbc385475790021d5a006c80100191ede3e987b68f5b1f4c3d641a98fda06a239bc7ed0e6d02f640180bc8ebf200c3af472790121c9a3d3c7cd10211db63e6876c8dbb1fdc36e478d8fee1e323aac7ff0ea91b663ff86d88f2f1ffc3f347958ffe1f1a2fec7f50bf91e4e3f985fc8b071f642c147598fae160a216c7a708590f6e3cb83da8eaf1e541ed47558f260f6a146c75905191d4e3ab828c8e6b1d5414646db8ea60a320d4c7350351003636d800c8dc71b8c00646dd8dba003236cc6d900193b26207806b1d913dce01a83a49e930e2c7b94f1d8c923d22788c6471e213bc63248f1c8fab191c3ea41d98c920762758c3c71de11ace32386b28d77191c35d46b58c8e1ad2218c38d08610e8e1c583a28d73191c35c455b8c92156a2afc6490abd155e32485568ab319242ac455d8c921572299c38f0a650e861c583a087530e2c1d443a787160e9a1d2c38b0749118632584608c17182c7ce4aaf8c7a2aba3f4c38b1d611f2e3f487ca9f2701a47c94fd38efe1bba7e8c4a31f9714846a44e438942390a6a4c3f31a913f0e1ee83e709951fae3e687ea9f7b0e2c22383a89f671a9c2e64fb1806a0fcc1c5844707960e8a7d3c66903c53bf60348efc9f1b14d42d44f85851a1d543fd8f298e76085a787c417093a147427c4eb5876e00bc75a84249dfb009c77e46f38ede1bca77eceb51d293b3e08d86a29d6b1e7437b80709d4f0ef42124e95877e109272bc62f0d3539562c8822303bd394634084ba9c930a342fe8ecf0ea5390e24f86169a573f44205840d1d411d6e146877b0eb51c7e400871e9a3f164c7c64d198552013411380968f7b3ca43de4cfd839a0172648c6ef0def200437b4c318dee20043778bb2983b0e341f84bbf8cf62a2a5dbce430cf639225d9c0270de12eae13b8eb4974f22f446486c311891f063e087e90f052df62ed8fbe963719b435b49f98d0216923f8c027039a01cc3f1cef5048d1f864fc89ef0d8627f23eecef504851dae11482a885c309dc1a482e08e8f08b4759458f8c1a163c2ad85ea8e3b145425d46ff84ee0b821eac22d0b22077a1e7c73102f50bee38e80cb0ffe1c32069c35d0485016e2ca861680a7014c20180d300b6103c67e8e5705f6026c64842fb8806103c67e809f183a00f41ea81ed004e01d437b88010dde0f0474a40d380a6103c20180d319c5071e1af82f881a7016c04d805b00a6102c20182fb01a604d40ad81511abe071c656823507aa0f4403a8fb10de90d6e2c881e086ab1dbc3a340d380a6034c20182fb1c0e100c0e3840107a60d542d287dd0fc220043f487410ed63ef21aac4030cfa382a069c05b013e014c20182fb038e0f541e980d306aa2f3c61a8f8b18710d56029805b05f6100c0e3809f01a60d7c1aa8ea700a6100c7e08cb286ab100c1ea835b0d020d54657435b88060f546558355804e01d437b88010dde1bc2069c35f0806034c61e41c783d6381a069c35f0816100c751803d06aa0d6c1af8171081e102c201840107aa0f441e7851d093a3e8c7538cb317822ef45df8fc1004e01d433a82e90dfe1bd437b8ff70ede1ffc4008e6d0f0e1c7437783bb072a016421981c7099a034c08d8d6485f7100c2068e0880b7014c02d82fa8de3073476a42fb8806377205ec7f10bf9016e029840d081e102c201840107a60f4405e805b1d2e3a8474f8d191b621a040f5835d0b4a1f743f088010fd21cbc3b587c105f60be425e8b1b026a2df202dc05300b6100c703444d9f66266a02dc44d017a014c3f1805b026a07ac20183d307a21bc42d287dd0fc220043f4872f0ed61f0470184bd06ba0bec5bec0c702f51bc633e86811d39016e0f5840f08060f4c1e8805b1a2e1a042d287e10fd21f0425d85151a3d016e200835d03d6103420183d31c122df404c84030d0230d401e835d03d607341e082470e861fdc37880e500b52df62d287e10fd21dac5be47e383d602f4029840f08060f4c6d78ccf0d0216943ed87e10ffe1fa438e876b1a56014c201840d1b6a103c66784010fc62df617c8b1b859e2c1e11685911fb5) (ReplayFast.packedGroup 6 0x455458951a58a762d3a8d0c0b92341468e4df898305da263a8d0d06f0fa73afc3e9519f8af6101c3aa50158076405437a519d8852168c1da8535074d466e08c916ca33304d427c5197901204028cac6f70e19464e7bd91919dd212e28b7d16f076e463e3ce918d8efe40ea8c5c48f080a1d5a269c0430761133626683e109a5462677384bea30f1a9c271518580860eba8c1c4a902aa13e28c0cf51019a0bb425e517f8d0212f28bec4911fb145ee0fe91798b16078a8bbc7c109791c9639287c4a2eb0e548b9c7c1097145c67b58426a2df0edc890516d87c60f8416b916b822645a600e81e2a2cf00f41d750c99ede0e52386c02f00e1199e07280b901961c347618ec12191170e16b81128b7716ec1f185c28abf175c2af46658376074a0bec0cf02ea03aa09ec6650cce0fc2070c13d01c205f28b2c3b70845458e1fd8125099545863318698a2bf066c187837ea2bb0d3c2ed8f10a2b7174c35c51598ba21ad28abc79f084945562048425224a021a8a9c5850b7d454633186b69d7b123c75e479980d6051c24b87990109453e24e841707e145065fe91411bb54536890914b8f3e3d9c83f5149880e10928a0d1411b8d451e8928ec8a28337748a083b5015242046b751458a0a10828a0d1411bb9450e01e913f1df945063f98c72a27f1e243cd87e6a27b1444210513b8af219d42df51398eaa1f6c2d2513787de16f289ac11b2267128c265513184123b22897c3ef099541fe014907ea25b1104224906481e7447c21140ed81e603b4154512ba02a1bb2894c4910971418e2e185bd0cca418a893d0150f35449638587a4801b02e40065123826e0212890c5130845447e37987a4a217442c1d8511d8862436288dc03d2087009c82151198f1a1e7a88bcf6b00e1445620c84f8a2272dec3f65111804e1fb4887cf6b00e544362488756a05302e48145081805200f43f690810f3d442e2b28ed4a2133b0c39f4f07870e3c1a883cec321e9441600b8066a20712a40b647998e161e62880c637050943fe2c89056a1fb14d433a85c0a1f719a437f50f98de60162866c4a7219943de25384a521b143d6021840f010943ce3ae82d0a1e308440444edb882a3b6a877c43b20761f0481150ed84223b24382878d1df943ae33d8515097d43a63c187870e261bcc873d0e70195437e018803d0776437a873c00700ad439605c90a6a1c719bc1a586b4a1c300ec01890dfa0fe3f4c81dc031207543762ca9026a13b04fc284909ca1b712b425590d98a7e150430b50d7807a00a41e0907f21ab1bb4869c7891df943468119097219f1c2c3e250cd8b2a0fc2865c5cb0fd61c22864c03b17cd431e014803b20fe1bbc376871f1d862f9a862c1371d29430e08f901183ea01fa006c06d0712010c09b800d2021430628d84c8a17f0fe42de50bd8af6168a857c03507160fd47b983a30a7e4164857902681eb03d407782a8a1771bdc7bd4fcf8922429c2848ec11f9d42e609c8728a16f18bc2a24ee5893a3b9285ac4110ea942ce38a87c4a1630b3c07f476b844e1daa0b0c16102c60aa2811c509204542be25683f0a15b1bbc855c6f71d4d42a624b8728a14f04e424b810080ef15ec03b5043a08641fa3fbc3870fed012e025804d0551429683283f0a1473fa40be50a1892204dc8098100a13f04d4042509da12e05f484dc7310e0d425e209909697cf04dc5f38084a13302e40655097827e021284ac45d0861424e1dc9086a123010c207908f826e42360428ec500e1422e2c28ed6a11300ec02b5087805e14ec842d06700e1420e2c88ed6a1033d9c83fc0e500ad41f628384b6a0ef0ff483b507b806e07f427f507983be004c03f507783fa01fa83acf4f085914ce0d68532a0e7051c3fa503da07a3b22838c21d03bd41be2098147011141b63a8906b8e2e03aa834c40d0aa60eb2833cf4f072d40f681e8702a0cb1624831c5870c2d41461fc9050a0c307dc72a505f81721f4a82ec1ad0a91416e1d882090a9e179282cc5890b0e409a82bc22d03c9415629a8396a0a70e2c1fa83f0a0a317dc2de504f895a0b7c089504d83ee16f281fc413207d412e7d58c911f3141262c581f703bd411e0a88096a08b12ac30b4c1d8d221a2c7218c1d0c2d41068208bb2a0873244038504199223eaa3fbc43b0fed40fe0a380848f2710ec06547598f261d6281ec6f700e540ee21d8394a07334ac381503787520afc31c8284a06b061404b46bb869619bc35d4efd881a3bf2819c52b0ab140c62c285ed0b793e7620a8f9ca05f1c8c1ed502d8a6a16f2371c387007a0eec3718787072940ae0e683c700b23f4c1ca5029892e1e643928100a04f110c2258616a04b12440825023891e12e2810c787203f107c038501d8dea01c280dc3470dfd3b8608484ab095a3b840f1501987ea15042e086310751405e3c586f700e119c6318869c85c319c417050159d860212809c7230e0e0212808c7030109403e31a844ea01b19ec2d4500b8efe3ac22cec5990979166e21d80310b3a166c25e87c1085940260fa8e54a00f069c7dc4ed7882e3b5a802c08720071c247c18240a0030e8c7ffc6350a893ff61e583a29ff710cc1d44ff98cf616927d7c0b9092201ac3908209010e1c0c38f800d1ea2069c7d7472183be07840d382cf0dba1c840824ff79fa60e5a7f2c7030e3e3f6605c81009f9f))) (q (q (ReplayFast.packedGroup 6 0x1d28afc2bd22bd06a613881a8885b00c421652b983f64ae232fc3430cbd134e20784d2a12b129484a4f9f88323e7a906c0372419482e1fb920a8a67164c29952e987d216fa973cebf020d4b969708424a5030fe494052e387723bf2970cf6f072d4b7e251811b099d054e0a98f96a5bb0d0411952db8d2e4aea96cc40923a94b5e1e183971ede452296ac3f90d2e4b4e2c585bea5a30f0c8a452cf891e13827a6c2d722d204322e3c48f0a0a171c91f8f4d09c54b3636e8704a597088c918502584e609bc8124f379e6e1782964c209246141d601790751ef54b1e2888426a58b07b403a44ff806e13fa961c0e501914b068c79120a57f100c1df9222a57b127486052bb8946048426852b98b160b540f052b78a124ad62479192a1db010c87652b39e9e01d2958c1ed255f4a1c93352ad841239128ecd29f23b24392955c02103bd17a62f484e2a28b10148a250bf8b1642fa954c03b212d4a9e1f88f57871a3d5a3ecc1ed0fb143e61e381cd21f23ac2873c03b078e41fa7c0c3d108451c5628983c5005610ec0728f810de61c5487350dd87160fc47f790dca54b009c5d98c91243d4a8e1c4848f08161d52950c4a302363f2a94fc50d0851480e25c84051dce480a94ec58b03bd0b863c386f319f90b261fd82c88217042c170529b83ce077a8c2c3bb23094a6601b84472419494e09f84130a12123c92952978812448294ac41301094a4e08f8f7f0d4543e687c8786a16b123c85a4767877a3bf2355c3c11df9197e0c491fe8bd30ce432f82d10ece1aaa2f1c5e907d2178a22fc45f09f11a0e32d8682a523135c3e6465185ee0a0230dc61b0ca14a3e1a786b8a02b405475345cd882a1732946c53508660e6a856c027007642b402c528b857e1dc2944c3c1244d4a1e7b58074a50b00fc0208734a5070d0c1bf42c1858218b4142505b881e416a940c6970b7d3da61638f689a5734ac123527f838208ca93ec6290ca9494e92984e08f9f1c2c3e7527b86260e0293cc2ff175549de3f692270f3549d6044910904853ea67d48242a4e71a948a3c35f0cfe1b4a722d1470fd9090612082b50485326e72281e9193549c60fc8a04a4df047c03f526d83d201d27ccc409007607347cc45c38946170a934c6950c2d3e5e25181211f2d1dae154876b05aa0772801cf9d0422400a0bdc13706ba03940bd51ed882647b27f5c40924d105ee7f5817b21363a52935c1f900fd49a61e48424a4cf144c213526587da17aa931c3bf20fd492601e83bf24921f9a930c79f1ece039402e525f8b2217aa2e6c5cd010d49760218efc9c97392c25d525b87da008a895c03f0276021202bd12b00ad42ae855879ca4b30d1420c86b8a4af00ec83f45cd8e121fac2e652558a56155a929c7cf0e160212928c1dd003a044a927d0bb0f3949361e4924b881200ec2129249a23e01627ccc3c91f31491e3ce84269f33109488f8f98a48b045400e81dca1ab00f41e090d51da9020e09b817f0e5e1cb438f8ec30112020c1e880070201490e8b88f7aa483063c04b523f8a0a48f620284269f3710947cd8428a477101c2028e76a26f0f8489b5239806a0e9a91bc6810af63e3a89ec40720763dbc89e523584de0cdc3ad510b80561e743cd879f0efe1e247b3910b072d48ce2038426a4630b5c0f05227881e489a405c58507f2453c58d83f08d5b202c35651d5878646f48ea505b80863b0c3c4905b010d48be1ae8246a45b12440804ffd80660fdc7fe522b8a12123c728522980560f141ca52278f123b0c0219185010a11448cc522587f20fbc2d584d0a44700f41d852218cea168290fc1ed00e5487629f85411c86132290dc3950f8212da90cc4bb203e1f1290bc0c1086146468c88072a42b464403a47cd81aa1f32328c2b30ca148361fb83a2a26700b490642c9823e44ca0ebc0610592484c15281d6a427018416480f6a423204437a520f82be0452906c0710806475a8abc03b0812015c7b391569953098c654520b806e0ea2904c03b081203ce0798056a40f44942135205807a0eec02b52038f42108a900c25103bd3db67b680709c9303940c045258a4a39228ffc2c506fd47f61e284229e8f0b147a3837ea3f70fcc1d451f9881247c28fbc25d070103fe09b80fea3eb00d41d451f3881e46128f8c3c3084947be2048422a3db051c74a51eb87e60e828f4c4ed239b0d4435c4a0799be14ec6744a0587f604a403f4a038c7a0aec0678734940302e401691cd020927fe4ff8a1114060b9450349ff93fe28141768a0093ff0ba417989fea3cf03c405751e59756179a8f1cbab0bd547860178072a3bf10240434ae187860f2457051dd9626476e01d8ad490233b0476184131021476639187a0a3af1bdc3ce8424a3ab14ec1e18396a3a701940ea5085805e42128e8c279035a390a8e7c6e10ae9473639186fb00e5472e1f783e70c92191c2f551c98892390a8e3c409011147163ce87ec8117010c207808aa387470c8e28c23077230aa8e2c3c7078239628e1c3c3077a0f2461051c19cce051c68151bf881210928decf6f084946ee0188394a37325fc4c582ed135946de0e68c08936f15a44db4f55805e3d541ca51b5880610928d9c6490c8e17828d8c03b00b146be1f783e100fe46b600981e29a5734ac3a051ab879200ec8aa51a98fba01d2815c02b20551b7e1c386dea34f) (ReplayFast.packedGroup 6 0x41563bf9054a7a3035c07b533f87864cfa619c3c7077230ca9e7c27704f207929e6c50b08413d3e03a8f4f08593bee1928efb063d4f2e2098754a79319ec9bc53c7834e4f160f98e54a7874e7c84343db87b64f0677384bca77f183c34c5363a6c60e5a9dec9990d9626f29ddc5112719015e01d8056a7730e445039084a76f14849ba53b587b212da9d9c57b0cfa3e3a9cfc3c3273d4ec6204910ea75f055408c82d71f214b6601792d8a75b411408a50c9a192109297bc0dd25ed3cfe2248f3ea75704e49a6471d8cf61c7231fc63f0c82172275ac4a30242133a02dc1e51a3e016a24dc49b1fb1038675a80e11b994ea608d8110a74f10ec247917e9ddf15ec777532f8236128c99753a58cf63e3a9d1c31503494e860e690d4a73b4e740ef46df8a760ee436f539586ce0602070d39501c200bc90f86f91e0a3ad429d8397273f0ee46fb539d85ae081a2c0c7f51aa512562c084950ea94e6e2518114a72b381c75ac3c31d69152e317854a9def3bdc90f5375824e13328ebd1d700e93ad607093951d6a372c01793749d6b01a471584031d694e5607087d92729493e9279148a733145c214539784ee09e47dc539581c237f4201939380d23ad29adc061091525ae096896a81c3038404d935aa7231df4758538f81c61d6a9add35b18f11c969c4872522f93e267c485a8a71b40ec3e09388a7173eb49c4c491270f10ec25c53858efa40ea9adc0e101364d6a9c1c64b0c8e13ea9b4c1eb26d14e062a9890ea6e71444214536d83ce16929b0cf6526c1076e19481db06454d065bd85a885c30d041be41078c8a1222070d341020e03841708dcca6d31a042d44f078af63c1a9b2c67509993fa67f49356a017402c37752bb8e3e4392372c6e50db50b866ba8c0305c2381a8c4c57b081a1d5289cc57b081a1d5a874c02b01ca40ec21d90e89e1b40ec7868792a18307ac34091389f8b0d1435c40e1820e4d0407093729dff101c96047698f3a3de2070ceff0ed203849b884031b953bfe0708bfa95af40ec21d91890f052b4e29986168ed3374c070c0e10ed24db46b9476981c21da4170c0e505c23ac23b4c0e126d21f9c6fe421b83d648ba070c0e117e10506036936481c33024070842508063002070c0310f3a1e8c3d28f650e3e1da43bf8f830f4e1ccc1ca903b086630140708c0b0af605045fe81eb0b4a19f46064141a35e4aec60386750a1a3034073c3670d4e1b4a070c3fb08662b4c56b80810b8a106c116859120f22ff40f5835d245e034c0d88fc5180e14340a080e10302086c0738efe9f8b12748608fc4a5770fec8d792bb26ff301c8728be2a6fb00c4783537b83d61a049bcc57b0b49430624e867521813e4e0f586811f254dde0159375880647529b9c10701694dc601591d4a6df00ac20391d4a6db100c01e9366a6d7101c9a953698f3e3d9c0728cfca6cf442c3f3535f8836191c324925f845a497a083c09926bd02de00e80b7020d4d7e9af8c78a6cb12448cf53638f0a3ddc2d4502980da40a2141c2bf06320a0a9b0c53b0b514d7e04c935ba6b631fa1abc0490e8d05061ab814102fd4d7606b82a881a707ac069535ba6824d6c63b84030fda08b48ea879b19020004869535ba68231dc20187ed23aa1e6c000878907624b8c2a78c81083616449acc5f90bc94d5e09c8fdca6ab100c9a9c03123a94cf6018839695cb0f141db8ae48f2700ac07280b90f2527e60f589f89f770f0c99e41079f76041a9a8c3c316b11ef60c087bd097d44e62bd9138a00f0b3c803507987f604a40fc9078a69f0fec937534d86ce143c0bf534b80da1244933919f0f3546be28d83fb093a04a4265407b8952057c20c822d012e005c00d810f00f63eda05fc0bf022945b61fd811f0946134217dc0e521ca02e417d502f80da125c81790e497e707e416b811d22da46bc5f9807ea6931d7c36d53478d4e2a329a2c43b20454d0e08f8111894604429a0c3c3267e0f0c04c8c78a67f0ee41e38c2aa67b0ee464f533b8a1248ac3de8fdc9c87472426586951c85472626791c909994ce628a933786c205fa99ac3e707ba134423884cea6673ba4039533187c20fbc2df532f82a20442912c3f90b7648942e05173887645cc81d532d8922123c5f5532b880e101475553298a0a1444625532784021a5c2dd52b3a56640ea992c02f221f443c212504d8b164132991d03b1b494c8620384031b554c7e27684f30909370628285111b814c761009280a6370fe42dc83ef09914ba61ee92e8a5c34b8494f53198922123c6af4103892e04e408153178b1608840f053158b160884918531384ea09dc193531184f609dc0894ead8a1a145c756530f876e1092986c3b723694c2e2c585b8a08b12b4822501b83c6406c0ef523d8a1a48f27a6c58b1e994c2600e810ca60f0f841f785c0a60b1e7491f5303a5a24c068ca879ca5ff45c403852fd8832025a97dc3dd07d2170297cc5ff0c1a152297bc0db08614bd622084d0a5e7162c82e81e2a5e30fe434b81271ee13ece2088fb29587154c3538ac2a5df18bc2a452ed8a6a19d42dd45c787a6171a91bc1ef246d1e662098798801b103c00646e380561b8a770c3ef1dc1002e036800a960f10245835073892e41ca8a1c3c92285166e1ec859a81770e2405d4f8b80d23e2a8c2c40f2309194630e86508ccf00a433352eb83de)) (q (ReplayFast.packedGroup 6 0x7941048235165a023405a80b1011e504459c8aff1f524c3a59ccb2d235203da597c0f716660d7413c858b04ee07941048b2d011a46a45804b2d83ce261a593c51300624b0421d83d122e92c960fd898784f209dc8bc46d797b60792046cae9130e023407b8235164a2ce45c58b7f0806026458a894d0dae010c0fc808516f21c247c180d304f209dc10482111f722e32592c0f7046a038458980f716aa0edc021827904ee45541048b2384223ee45b34b1f880645ba4c3c0f7046a02cc57480f7046a02340708b4e811b03dc11a808d127207e45938049129b0a6c14c827904ee07740f18591046503f601481cd2491023657480f7166608d414c828f06f624e45928591169a02340248b6701fa2c8a046c0f70b220fbc2bc8235164e2d9c07b8235011a02ca07ec211162502361ae893916aa0e24203827704f6023403c811515aa2c7c3f3806d0f3a261c07e894c964f24e413c827703ba023c0594b2595d203dc5998b4d04f209dc0f28209164a2d9456a80d31f061e8c3f38b54964b082449c804916472d949ec8b0ba212034a574c27904ee45ea520c2f305d22902567cec315971e6c3f6498587b212f207bcb4915962ccc88180f692730e2c01b8f8681ef03dc58947df8a2648ca350c0270792443a07bcb55081203dc350806f0086424449c8003214202b45a78fb116bd1a8607b8b550fbe010c3508b1e92730edc8cd46a1881201d437a86f71d861e740429097026a1a849338bc48fbf03dc2048b6503de2c7c5a68f6d024250745af46a184ee09ec9cd40f795ee029c49c840901ee476c761827904ee09ec0428087026a08243ef811481ef03dc57b8b0b0d4224e4761840904f209dc567803b010e082409781ff03b91a867b68b2d159e1a8438a8b248d432cb459786110c0a09dc13a84ff03fe09743508b230d02264c4c282e5133524e658586ed0f362c9c49c8ae900760f2483f4b27814e2bda585caf701ee50d40538acf164e24ee1df908081ef03dc49d4adf961624d62048934927704dc20480b916be48b439187a124cd24e62049266926f3b0c49ac79b24cd03de14c829d01f2059457b9311026e0a3c14e80a701ee029c13b827527aa01e449d8ad501ca24e449a82eb126d24ee053827904ee2b7c0ee80e504aa24ea9eac92301ca2b52988c27904ee09d409481ff063e09440ee510784f209dc9ea4b0d8a2e2c32881caed16912c2e7618ec110112bc609a827704f62bbc578813f022a12a45854f6d85320a7413b827b021a440c9884b87a20e1bd236bc27704f604d409b813f164a1b5c5c34bc584ee09ec59686d717892bb613c827703ee45e2575c2091f712b2e5998b4928822b2c1e48aea95972d5484080a115962b8c2018f6d0a2e2bb2a20c09d169103f607e875695d72bac13c8277288151161e48f6c95d70284575942115c5510e112841b0b0a17b42f25441844a3ee2a1fc3c9077a2b8a7b6c02d1ed93f8e7f191fca86b047ca1a514d88060efc01e914ca4130f24904543d80925042a1dc1350dad1a0e3108682a87308147be543781724282a1ac4a326214c4e0948697040a4c4aa18c079026547ae1e18c24a33f0014004919ea10f0f148434c218a6a10cc1d34bcd8af650840508c2126de101ca188bcd1ef6507437e86f7185a3ddc3ce923d229230bc1da91eaa8634dbca109221a49e31da8f5c3f3088e4af491091eaa6df50846fb536b9d3a14247514c21a8420284a18936f26d63082a19c3c3210d4dbe9b7943128423254927c3c9249d4dbe9b79431814237ac6018c79285f0f1c843542d844249460f99250a85705043cd50d38cfe0d843694eef9e0e3bbc00090d30fb544762a08ee105be4472934d2690f1d50a61f384d0a84f10cc9065421813a5082a12c15f012d4ffe9ff86f8a22b12a40af9114a84719d425f4eb587f23ad2a10d4210142300c86b8d74a44314d49105421877a02848a1924f17951aae01e86aa9fcf10640af8fe68f9304e487284970f91507e2c590529dcb1064772541d8a26490a7f3c22103e60b5c7f38096a8370eec88d531584024c52a0cc4910e394fd633e93f4a82f07cc91854158d0212fa928c4a302424942a09c09d193950461c580351f0d4c5e0fb9316a81f3ec46fc540d8a2e109aa05cfb118f53bf68da91191df950261de9132a80f2dec85e540587860ee473e540384424122977c38f07be0fb42df92ef0b791f2638f87c909c550061ec84e2a7ff3c141cd53fd82be31729fdc521157149a63f585c89d6b1a5c75a468f8d1e49a2756c5131d594fe628a8e96a7ef07cc0ef4f198c0e3c628b8d17100e54fd61b082f8a7cf440c08953db8a9e3bca9dcd3db072d466e9dc802f00e21bdc3ce90872335202609b88092459466e8df8e06a037466c80d85bca653069c36c5225872e0e5429a8433244945962019164a0ab00bc82a525185ae494280dc58b27cd3e9e7d3901a988b4ca461f850b18894cce017933327e719fc75e53f1827233029f7c3ef09a14fb60d581e4a7d719fc25f53e98826015a9f3c2d70b7e1a4c97953e58a6a413282ad05520994f8e34b83f90b814f8610481c504d5461e20a8497028e461a9efc69724494f7609f90f4a7b7434c3be53d996263b245aa4ef38b223bca9ebc7f71c05170e09085c2a7ab088c7dc4fc984463f2282ad0550f394f4e72a80191d65) (ReplayFast.packedGroup 6 0x26be1a18168935b1b0c4e349ab935626b435e89ae843b08740d5925b03c939c636489be976f0f8c9f74a9d953a2edc6f14a9d8cfe19f473849b7937a26dc4b1410d868604324dcc9890ace26322d7c38b0b5a150a086c10d02c90e762d7839d07fd1f1e3e389b915394f9ea54891695831af44f84abf95322af42b38abe937315b45604965937215944b2410da7ce0432a55c02103c952a62b7886e8b4f07bc34085a69937326c0f581ed19191ce63af8738a84f0ed4a1354a7a44e1bb2a52c3bd0fda44648f954a3a0763c143cf930ea9432c34811549f8b2244423b3c0430ecd527633d8ebca9371024914c43b2451526624e81251f953ef601b83fb1f79525e33a9378a92b047c83b5493826a2e728ccc06b1d861d54042848d23314fa609f93e8a0bf010c1de905f0ecd524676290968e9f1d3c386510b807a442c8a250678056419c7d5526f87f6080c937948f8026402249ac409026e02147618934a91b04fc878548b88121df47828ec30f121e7c87a91f309ae108aa44cf1f0bc54ca699481e4a90f088c1ad54858cd61acaa41c43b232552060dd82329dc7106c7715229878a46f4914512f87c644baa3fc58b03c115362ff854c94a7294c1728a7e8c27184c30684aea8fb0e44a3c547b81ae13b40b454799af614ec6b85477807643e601590f8a14b0e2c87b90a4a26f43dc89b54758812202494b52a7a1ea44948b245ab8d1616ac34892a6a02f009c80b84d2a8e7161420b90529f8f144c7e354718b2213aaa37c043253d417e88c91be9d7f417c75f91eca8db1024a0e546b9fbe13aaa34d22707de416a88dc3c122354e4e2049392a1d30f1c874546788924af2a32c1e50d13007408a468584623aca2fdc6850bf61a22a31c3371e2528ee17b82ef14754a5607280ca80b70b7c02d4a4385ce0bd41788a429e134ad4784929515194a7e94f9125212d518601b9077024a02ca8e7d097224a48f23c7d1cf0f1d517e21984b6a8bb07345fe54498272512295ac6a525691a0e17686829ddf0ee4777545b82e25082977c38b25dd4f4e11693d285f700a417d4f4d83f63d326e0c5131b8102ee24780ba9007105440154538a3a514aa2cc2c71e854b2e2c892ca968302345a04bb595de2ed2390c06d0e41442e1e3910aa8af19ac1f8545581ca4272795cf2b0e1924de20189371541514e24e9162a8a304dc893544f826a3b3a893c4090076449c8fe544d89ae37829ffc03d27fd512e209806b1d861d540049096a893439428690a381ca428a8c4c3892311002e20a813700161bd40388001000642828ced2150dfa1bdc2198f770f3a4672a23c22d02be3e6a404c79d10121e6aa20c03320ed1da60fe85c08e9f1bdc3b440e386760ae40d880e30e9d4ffe01480e501e53fae37b879d1fd54dc6204937081e7100c1df80f2a7b30d9c6f353d587d216e2878c41521e10f3e1e7870699fb0f1c67e52cb83e64b2a9cdc40923aa00048aa5397887648529cac48f1dd73bac03a53758aa615ec20685caa6cf0c4c988c30103c54bf62ed834f0d694b061dc92b2868f0d1c0f152b59e124ad494ac6c525294ad635e8a8aa52b1b2c5644a7d8d7e29f2170c24d05860b8277dc29106e20d1c77d5287805e4ffc0395021805e40841cd4665849e19928fcc33f1951476e0a3917d1d7e43d28dad0bb0e05407e81190d10f8a000480f51a983f213fa3d0c505091e12e477387a1247d45ee29a920aa2f3482c27f85b709a144fe99884ce8b2700d47b983a30c6a164a888c41726b144261088242a20704cc7c85081840a281283fd2f90b7141b6008907690131c7c76188088b27164c2a2503982aa3b3a7e0c15f09f93e4e28992670f3a3eb47b28f929f5307b403a86fd0df63ddc7738ff91f4b0f6438e496780f2259a7cdc04925f914c60df85310ab53d7e09b90f48b4f01d437e86fb1eee3b9c7af85a69ef300f42018f6d878a4d9a275c38b07e6453a273c4eb09ce0fc25edc1e900e52f1628a9394973b00ec94a4b83811a2e0a5b2d13f257d2cf61de8b5496472c4c57793c304f209dc8df879d0dee2d3c5919155041207740f38074964700e4a0891dc82031c7c0804aef95de2c8c5a74b2d8d2e4dd2591cb3d16ca2b541e2802b15d22bdc596910f2762101c5918b1297370f148a491251f392e3603986f70f3a47e25c5c58507f2453a59ecb3d1626027c0464b7f856241b259ec08116ca2ba4571820915ee4f64762870c962302840704b0d88663ff2577cb6515de2b8c1048e4516a92bbe589943d16ca2bbc56a8b2d22222d52577cae915ed2b8e2c593ce81ef08249cb408f8a0a4ad2046c08f16ca03dc11a808f15de0384046943d169d023607b808d03da4a1c07b8235011a07b40478aef01c22c4421491b5084a3e6c2818405161a2cf45718b9d1ef23f045cd8675093a2de622384c896472bcc5b34b118fda0f245714b0d81ee08d40478aef01c22b848da8b7e811b023457b4af384f209dc87f4aef96262bbc10480f704f209dc5914aef95de2c447228b3c95e31e743cd86f71d862c1a577c0f7046a25340f38aef1626102481c8b0701121bf437b8f830f3a090c0bb842695df02345798aef08122bc40448ec30f362c342134af195de04dc578408f964a023a59ccfa51d652cce2ad85ea965f1dfc8dd408f969a2cbc20180f716660d7413c858b04ee)))) (q (q (q (ReplayFast.packedGroup 6 0x53242fb866d0bb6176403e8fbea99b174c2ac45b587e216d42fa4971a98225c279ac269068a3cd47ac8f6929961ad42d885d312bd532e13485f880fb01f42da8d28a99319bc78f8bab0d6a3bb4254801f298f1744a1fc5b50bf10c3615e830d06f92a8e32481c10551179e2f081c10bcd29865388aa305d22982a1dc3cb19293fd68668ff4a7d70fd41d150cb8a62156c1c78022a01b102440484269a5714549f54a279f3a084420a90ca941f0d74695464b941e289a244c4831ec61222083c64b020d2dee2888b7b2019509e33a92d2869b06ec1a6541183f616fa9f0c15b034945c62049170a7bf2ad455b86cb14f54f2e22393b6853b10cc14e537d9d8615ec3aa80091db549a635384112393154c93486aa9c87472472184410d1d4d762c581fb250128a601d915527c2492a512c5ed22a5284614a829102d9283e5128a110d7a283a512c6c50d822892513ca2914261b2c5134bb78d2e2eda9a8d0f728e54b9e1c58384a59f0fb41ef8205252f49342df5287a49a08144da528580564b92182c30503c5493634686931ead483e3c18ee70f0a3ddc34084bd24070f642d0507d891e19ec83e51e38356089c94e51dd83fa162c20d822d253a078400c8021012e042c78351bd82524f7a8c0c0b9092210ec81d877d0f063b043898ee72301469e08e81ff09fd3ed609e8fb48ecb0fec03f414d866e0b4c0a6872b8e561d928d2c1191e99149e30e86590a4e17f2816c409010a449494b4f818f063c14773879f1f0212da3dfc43b070e12e43dd87bf0eaa3c142bc902d085944ee7d68757227612ea079c48f15e1015e02b8ddf1bba027405380a919ba2ff46b7803b0a2600a407280f31bb534be29891e280af015c0548d6e80af027466e80a717fa07d48d28dd901ca00a48d38d2f023e4d3c0088ddd0d4604d402b51a7a18e0f146ee51a5806e02749a78cdd096634ba8abc0e50052455a8bdc505091e480a89fc1ed217a1f6c3f28ec3083e3b6c000921ea23f123c90c4efd877a3bf287dd11f2361401620483c52379400e7d385be959f2b3c87a4f078b160ff41f84ecd86260dfa75ec9a31306031c4984e4d828e47b424b92e6976b1f4c8f64b67839a49325afc4971fc90406080870296ab077c0f081ad05b2409a5a6c0e101652d261088e44967b35d4a048d7296473eb475e4b19839a400a58bc291046510867268420962707f494e4b0187861f62380c03b23621c0476d424184221f6c3f28f7704821e5c1aa87a31006090c363923295ff3ee49fb8baa95e301ac9e54aed84da0cc476682808c430d1458d405f80be02d21a6c34d26b90a0631082f305012bae261852283af0664a1841918322075a12bc25724f52b8618590fa95ab521418885be957b0f248a44939880e4b1a400c43322f5185610281290d2e44fa308c27904f62d3a305c5490b710a7629a928684f309e414e8b4884f32d645a48279013a4f0c57b4279a7862bdc3058b4904f209dc0fa81dd04122b541e291a68c172d24053861116922bb45da88010b8a028413d804f0c2a181429d85490c162af42a98b0126a2466a400c27b169202ac5c146119692441c5b3427b969209ec308429d95da2ed213dc29d014202ac13b827b011a2d0458c802d00e21bd47618801175e2e5484890f528762ca2400cec3167a425a333c27704f612a4907465d832e2a2a308cb490c220a7432e8b588c232d240518b12853b0a745ac44b3a18e509c333429d89662bda027c04f03ce261c14e804f03ce25342f9429d95da0a745ac84b38152023214ecbb5009e079c2598b59053a0232259caf703de2d3214ec3790965013e578829d009e09e4a018bb489671844302827704ea0c8418f81270d310a762cb8aeb0bdd013e5ac8b1715de12cc0278ae1169e00c4783404f8966197457b829b053a013c49c465da87e2c8a259cb170cba2bfc5778af700d22c8c1da80750dfa1bd437b8f770f3a42f49bc92330a6a20045af84b323122d5257fc65d162e2bbc2bd8b4f27862bfa32ecb1715de165c30a86050a8a477457791a5217a1f6c3c4865d0ece2d5258bcaeb16cd2aee4ef87e10d821b2c3668aba962b009c9d046ad8a124b3a32ecb151dde2c5a31fc211082a4012120c4070af61f6c3cb863f0fca0d54761821110063b6c044824304820ccc8cf84dd250a19743564b3d80725042578caeb16b22bbc2cb85f295d72bac56a8b5915e209e413b937c95d72bac0528b13811a2d62578caf316252bae5798b1316b22bdc5758b3d237d2bae13c827715d62bc29becaeb23552536579894c95ff2bfc1e1937ca98b159c48451dd87961fa28d3d1dd234d530e013910e96f72dec21353658dfa4a1c7bb843326ca16a206ec4f306a2037435b860f08c1530619d80cf0ea142962a090a4a97f0f148ab54bd8a2214546cb54bb8bca1ad2a5cc38d07160f7c267844e9ce326a473889bca96f19cc7ab4bb7976e4a02a5ac34104a20e0aa59c34104a60e0aa58c33505a152be02192e280af10241e28056a95b02d458880b0a95310249a9542981c2388a9f7c03314094c960198f7c80bf02c402f8096a4cb094c82449b587be0fb42e049b187ea0ea24b2c3c526492586420802292bf257c4b289b492bf26c44af856112c126c62b4856f1361496e1f29264938b1b2435f89c4957f128c26447c78f8e2afa4e3c3dd2851) (ReplayFast.packedGroup 6 0x3b245508d6504123aa40a38fbf03be3a8c28f84fd24f20692492c83112464e4c2fd47d980de248c04091e68bf7248c7408409174a2e8c6eb8831005e0f0c88792e50fb2079c2fd8535249a26d2491ce01106233b404f8e0b10bf3de4606425b84b63952419c3ed07be080494b4831871637d23ecc7d91d25201e0e687008f6f489c80e47b3806246023d6c3f521491de614a8f5c8b270f8c2c9475d8b160b5c0fd868903c51d4601081e282a304640a88f4c8e970b5c0fd916a87371c0c3bf839a8817102c021813f010a1d2684d8fdc8e4f2a8489291488e2f44ec3ce4621891e1882341c48f0a0e486a32fc405279919462f38f230bc118fe8bb842c8c43141c90c4619a1761e2a300cc250fe639722fdcde703d2375a2ecc6c3156516d631792f2874b4d441fa83a48a87070c2ad44fba41a1fa421985351f1212f222dc1ed0c7e08440008ef6845708ac2c881e503be0b5410343e7879600d49f583f5215e112c2218f7307ce436416f868900b50db6a488f7a869b3d947d685110cf64ed47fc43418cc6189c34d430f858609947b042bb868209440ce8f52855f18a42a1428d911e1b2c446426d895210647e04257819e0cc43a8424d868209341c141c1861e3cba0c9d459031318b45278189128218ac0638a92831318b4527862b1526189c553847d08de2a5c54a8189139a4a443dc8779032629cc156833105e6116c0bb836c832718ac549862d149e06244e68627154e11f454b846f152a17644d092910f661d7c3a587b709ae13ec321826d0c522a6c2da8193145e0cec0e08651051a285c0d8825713d1070613f82bb1bc106263298629153618b4527862b1526189c553834d0bf629cc1a181890706180415781c08c03194450b8ecd134117ee3158a93069a189c553862d149e0a061568280869b035c2378a950856189c553847d152e12d432986291536186430286450e921d34374875d0f5a201c21f89a10c0217ec5178aa3069a2a7c2b289e88c0318b45278627154e0d0c1a48a7314c6116c34145fb8c522a6c3168a4f0c4e2a9c3008a7305e6116c29d85fa8c03197c17182bb86020aea2ecc0cf01aa25042378a948b6b1fbc527864506820b1ca2c86050c0218ac3148a930b6a27a412681bb070603b406389408b6b2a6c2b28aa50abe2a7a22dc2cd08fa3c6c54b86cd154d0cd603c80b0861b131c2a342bb9e2a298a131c37d03ee3dd20e0c26313d106e693e85ba836b18a4a2c414d893a133a07dc4470999030e1e58f9480fb176402883450dce19b435a85d325fa188426a84ef0c36068c0b885b5038209bc13482b300fa0c5418982e3061a256c15d896f12ea249c4a3897b106620c44bb89730562033c19b865b029a05f407d80c30e2e1c9c3d88751029e116c0da81b9259a3b2215dc3450dce19b435a85d30c36068c2da81c104d20acc03e831506260b8c18682bb12a626044dd89a7125e0ac432d885f129d0aee0e0833500fa0c4c373862109de0d1433686b50ba6256c30d81a302e216d4137826905660c54171830d036e248c15d8933125a035449e8269068a0acc03e8313061a24a4373862109de186c0d182af12e2249215dc94912fe0aec15c895912e3474c24442bb8576253e38b817c9293033c15882bb20d5248e4a78923129203445bf45d980fa186c1bb86e70cda16d497e85d904d207e4057495b8c82190c4d2494b8c56516249ec6db0ebe518a495c643051a1edc22d48afa8ae45622ecc3450c8e013c02585d924b1012e02580968dcf09a41a2830d00fa0bfc18983150c361b9ca6382690bed217e19a90f28dcf068c134834505661b9c35a85ff2972210e40988350ffb031c41e46e787be0f945be461b80fa07e413485b500fa02c431e85db167116d62da818d068a09a41c182c3052a01f418982ff0c361adc27886e7287e174c2e888430ad220b2373c34504d201f417f8313031a0e0c14a85b50c361adc27882c70dce211c2e846e784d250fa30dc5db0cda1abc3fe45b5831a0d141348383058e0acc03e831506263f1435a91e90b6a13c427985ff297212120e0c34504d207040c683830526186c2ed80910465186e0e0818d068a09a41c1829500fa0c4c17f86e70cda186c7e287fd82d2044c3fcc01d1f71186e1348345038206341c182930c1a533430d82c300fa0bfc35785b510be15a445746e78d6e1ad42788837298d186e1a28269038206341c182c700fa0c4c17f89908b6b19ac33682691f8a13d42da41c180fa0c4c17f81c10c36264231ec1fb0be90aee32082ba8c37186c134834500fa0c4c17f830d0c7a5164315862912fa01f417f87f904d201f418982ff0dcd1fe60638a648dcf15942b1895b23a6262231ec34528b217fc31586b50ba628fc0638a668c3701f417f8269068a0acc189892a838309a41a282b300fa0c4c17f81c10d6a174c30d91d313710aee0db94c08567067476941c180fa0bfc1348345061a070415982bb12790706306807d06260bfc13483450382068c1c182930586533430dcf351319070603e82ff06260c541348345061a07044c5897d132624ac4a586c90c361ff4373817d00a207520e0c07d062a0c4c17f8269068a0c34a64898b0c1a18f44be8993125626344a5826d0d92533430d81af038225c43fc54c980fa0c4c17f8f358ad2256a03ec269068a3cd47ac91f7031a)) (q (ReplayFast.packedGroup 6 0x624447823b1b9106262fd86cd0d82240c48684790ae2062243fc8730d8221d23eac38b1bb101f63f786450bc2013c0dd838b113601f42d98627249a21fca2c897b118101f63f781bb113617ec489807d122a1afc3ea407d8376244c2f083ed07be25bc46081b500fa17024b7c7ef113617ec36687d591ee11f42398821018e238a2f0c5fb12fe06ec086838f121e3c742ad829b05260a7c3ea93e7134a230c1c1837d249a068c4a441bb8bc225bc4d389b90bc225bc4d385e70a9e0434483891711860b0c4c985fb07da0e2c1f289190d7a4be40e9891b053e06eca5d497f87da0f948d9897e8bcf179c48b49a78faa0b1c461496f8bc217ec4dd86450c0a1f544d3865312de2734483886f0b6e15ac48c88d50d9a11e447e49cd8aca21ba4ddc5e1134a26e62b08916934b269448b49a785961f524d2c3530bf619344a98907132716dc977498d8c8e198c7ab495b918a158445f48159216158c46c45e1821a20540ea85e112b601944c4c989298a23424c4c5631311256e08688150bc20b2c0e9829f0cca195431585ff1e721fbc0ea854f0bf60f7c2fb925b0d6e4af48e988e1131a262c1c580f108fa256c47a498d8716158c44a80c7103203c423e895b119d2386465856311c1262e44c89819302238240ac5e1102a15942b4856b121223443f784751132238423f8981818e207a40ac86b0ac61584431887108ea1fbc42e886508fe20524bdc2f11bb117862f089a1071e0e2c2a486370c6a25ec2b48981113e239c1e68063018e20924bdc54f071621c442e88650ace25ec1e68063102b031c40a49818ad215ac46b485b871601941e645e18bc20e2c6f445e1821a178493e85fb071616b42d883ed0042077c104822d0bb61994161885b1c3e3914677485b83aa0e2c42d80a500ca221c2b383bd118a0d9c6cb488791ae236435e88da90b7216c64b8e4518a9216ea048dea8bc304342fb428d851a221a086c021130226344c98981131616b42d8838f0bc2155c08685fb1342269c4ba885b134a15a44dc497592ea21ca4dcc91d05ea23124d3c02124c926961c58e410aa6391a4c9c981131616b41c785e10aae00844c9904893430e3c1c58990932717ec1c7838b04a625cc4c8c6290a912636127904893170fb41ef898b03ee17024c5c98107da00842d9897c9313158446b498183ee4bba4bfc38f0aae0e2c5c09381171d182e48b890f0bcf15a443745e18bce0f941f685ed23660f7c1c7838b0c0a1f5414986530ab63d5c2f086630c1525be1ef838f07160e342a490628fab0fb41ef8f1b1e8618a42dc4605851e18147a145e787ca17b49ed810d046a18441f283ed0bda46cc2fd838f0716243c78e855b27ce0a4c14f85e7120e25bc4a4895325f21f5428f837e92df0fb41ef838f07ca30743318f32821b17ec1f6838b07ca25bc0868b8f0bda46ca086c38b1702191c32282a70c920fac1f2801f0aa6244448a86bd0d8a1a9c48988c117120de418183171f465084086497392e6244a4b7c20112fe25ba42dc88310fe15a442d497f87da00844bec25503bd25ee431897791ae15a4469497590c21b2c438497392221b2c46049719172235c36588d892df08d4308883292b752f473285171b3125661f583df08ee11f426449539232245c36588c29293252447e494f833224024a4c9190d92245a4a3c8970d8e228a4a0c91b0d8224622fdce010bf6320c70583bd2266382a49ed389213205d48be49339e3a2182497c3c323ad24b62b788c48bf717ec70549278616078a491c0b9081e010c85048778aca234a42fc79f1ece495a3ecc137159d17ee2fd8dd7014e02741f6838b0042217c43b8e63185234241df803d0fb121de2fd8dd7014e30cc42f809d07da00840ef825504a233b4606802b1451217e2fd81f51bad20c6418887b05d6224a418c2e705ca21da3a8c3ed0ea11f660ef820922a917ee2fd8d7f10621f6411a85f910be3804201916f1c25217e70085fb046a217c1c08de706ba0fb4010892300f2047c7d3887b08064c3c3cd8789076e0fb41ef88c70b820bdc29a889325ca1fbc9458001118a21842b483b09247005483b485f8bf6023400a90812872217c9438535124e248c7448d15164e0264619492788060edc492c03125c9217e4938ba48fb317ec046838b002a24943ec885f21024b3c5d28b91124f2c7c5e347d98bf6249c66c87d911aa0e2c04c83cc924f17ec1c58da11b5a100c3ec83ed07ca4c3c3cd8ec320b62a846e249258bf635fc49288d5046a17ec1f6802110be20c407080b300ca21bc4228079110208f498888c2924b0e2c3ec885f124a398c1df8c29013234244938129023a39d46a889298a264032493c3df002a49aa492c7d9046a0f7c00a83b701c234549358923881204a408e8e8915be356a42fc2350bf6379c1c0835d11851f662fd838b1b5a0edc6d045fb906217ec0528e0b10be38022fdcc831c02382c1c585fb0156248c040883118660f348cd80431dfa1f6462785ed11a91f6602184091ed917ee4918831005e0fb41f583df00420f9400f8dd70bf6103c02189250fb206640c2870d211a1bd47618ec9154208247548fbf03be0c1c0f389271d9e4b0474e492787d60f946b28bab028e13f475147d9924a1f6449185fb0086103c6eb8831005e0fb41f583df00420f9400f870d211a1bd409a8ec3021e) (ReplayFast.packedGroup 6 0x96e2a5853504b6228430e8a170306067c36b84c311d225644b746d787d60f7c7b184c88c3b060c1f583df08ea11e4264425b8a960c640c1819f0bf60fac1ef825b0c3a1b5c4bf84c90aca15c4170847511a51b5e03e838b1be2152c2cf819f08f21b5c260887c8daf15c42a5461d8c3a1b34258889d11fa11a426188ef0502239421587ff0e99096e18c85fb0d9a060c0cf825b113a23f426188e50beb031c23e882284b7152c30e83190bf61b340c184b1033e096c42e8869098611a44328867085610fc3d786e90501096e03e80210bf2096c2f7454b8632060c0cf807d0bf6152c2fa82af1216226436688f5098611f44c045f587160e1448586cb1211152e1c7838b098a17d42a588f50d9e24222fac38f071a191415788f50d8e241c51f890c89830664260431980fa0e2c1c2810d071e22fc18c88c70bea218478e8f3912b623022fac10d117e0c64463838b1026013c0c1838f071a17d45a8868e8beb0434496838b021a0c64463819f0306131445e85f51bb2204c03e83ed0042189c34d8669114a20c40f2824b1d5d17d6086807d0bf618cc160869b118a198c36188c88633043403e838b102637c42fd867d0306067c3ea838b1be2167c43d83ed004204a41838c7500ea1bf47c182610dae37220c1c19f03060fb408687fd0bea231a182c3190609204e08688c28307060c3fec07d0bf60e2c6f8867b1bd9060e1f68183033e17d603e869f063a008449341838306067c2fd891d0d8a2484086895307da008413e81df07da008497e866f03c513061f68021098109f62fd810d12a601f41f6802104fa130603c8261040e02c42fa830720ad09f6499894e8307067c13e84c10306113e18c82c0830722841c58ded089e17ec1f5838b07ca11f4480846f0a0e14546f78d71030613e2227c38b071a1ff4315844e8ffb209c06388e8855f0e3c1c582ae8983067c03e838f07161ff415784c08ffb0fb401083050581130613e8885021a17ec1f6838b004222841788dd9064224640ef82d90abe4bf448989210d8e240423c881484fb067c03e83ed00421a7c31386990cd20c740f1419f821a01f42fd8839033e1304423827d0d9a1b1c425884d0c4e458213ec27d106a13043f7884684fb20fc2608847033e0e2c1c6882b102609f44258627089e1ff213ec27d0982211c0cf810d107201f42fd838f07160e3433a86c1153a21341918f170c561ff2415c4c108fa211a260c19f021a20e403e85fb0042005400d801f0d961b3c362884b107e213442291610cc63cf4318863312c220f441a80c7102611ec2b6883a833f043441c85fb07d60e3c1c5838d00360f9400f8a29145e211c36786c5107e213442284c10c8e45747638663009e20f404b810f10561a3c7ab8bab0c6620dc41a82e51a8e33e406381371026067c6c74a2f821a20e4514807d0bf60e3c1c68645145e20fc3638845109a28fe027868f068128be0868839145219141c7838b071a130423e883d102614845c1868f0582031c41a4a298bf60fac1ef84cf109613443658473108d273648b891b0d7a24624dcc6c3122d243e0108e5491030fb4955482d9096211c364883e8bcf13b478f425384be0fb4010825303bd0b861c7882c821b0e3c4dc888104ba21fc2ad807d1452243c1f680210bce0b840868ca88bcf27342f381b5120d28a612e85f8910301f4a6583ed004248044dc807d07be0e2c00a8f59110201fc64d8c851c4607bc70e49b987da00849b389b8942f21cc46c8571121527a69f38906937717ec1f6802103be078ca5a85db06060b1c4d349b9937209a442249b980fa17e442249a7934e26e448186bd120126e636186c91241269e48e891f0d7e23fa4d2c23303bd264e318844e8abf0e3c2af499192fe2484363890092ff1b34360890292671b34367891c837706ec48e86cf1201226e1f683df071e0e2c4c885b8911b11c44724821923e1b0448e466586a23c422f0c5fb03761b2c36091e9123d16b62d68e1d06ce363a2d6c35f06c236022abc86f0586230a0ddc6cb0d9a23fa0c4c8250d96205a086c33f03c901f6086838f0376178403e81890b66155c2d686650ade15b42ebc8d31e3a218a2abc38f0716244444185571e3a175c438888d046e3722332c5e1031206ec086838f0b5a15bc3328821105b174c2ab4821a3a621b2332c04f0bf620b43628821111e21b4332925b0bed19961618664911f0e3c324855b249a21fe1498f00905b0e3c48a8f1d10e920861c78933118116b62d6804f0bf60e3c48286490aae156c2e9924d05260a7c486837d0d8a22fa0c4c07d0bc206ec08685fb071e062441085570ab6174c416887f0ade242c35e890c90ff0a7c14985fb123a247c36086bf118a23fc420c1a3070520b61f68021071e04340dd85e100fa062441085570bae16c40ef48218bf624444b989130ae61af436488d3122a23dc1a2847b08e2208447181a30706031c15e889a831301f42f081bb021a17ec0c4891112e6244c43686bd0d920b0c48a88f703463d820c4c38f0aae0e3c78e85d310e221cc35e887480fb178408685fb07da0f7c1c787ef00fa155c78e855b0abe174c7928293053e3c6c7a185c10c56062443f837d06262104447882c92f723a423f896f818e209a447c571107611fc421487f918e218445f88c90ae21afc45c8479117906262fd838b10fe))) (q (q (ReplayFast.packedGroup 6 0x23140a785fb0d7a09a40c583810602211a0c5c5fb0d7a09a41c087510626211a0a7c19b108d04361f683eb05460cfca5b40eb80be231c2fd80cf0d4a27344d3810d01d6053a086c10d1226033c48e856910e5053e02f88c70bf6033c35289cd058609940e9410d819e017c46385fb0d4a27344d3838f0ab603ae14f829304d22102067c6a501d6033c13a814e819f17ec067810d08e623942fa889c8313031c411410d92321afc47e40cf821a033c23f8475104e1fbc47480c71141033e4d0810d019e2362086c9a1009e03ac35285fb0d7e043447a814f08fa268444c8473130104362fd86bf021a11fc23c8475103a1fbc46f80c7112d04362fd86bf01d604340c4818b1296237a0c5c473071e15c44328f1d0ac6238a0c4c8cf08e6232a086c5fb0d7e01f41c9810d119d053e32283ed07d618b47ab867305fa0b02086c07d072611f43f78819018e2252075c6a500be01f42fd830508e622ec4d08479117e0e4c45c405f80fa17ec1a9805f0d4a1b04182810d08f211cc4d088d911d20e4c485405f80be03ac48e85fb06a6053c4b881890ae625d20c4c91d0bf625c41c78f1d030f159c4b9414f80be03ac48e85fb06a6254c49082e112e615a442d897481d7268402f87ef1142033c46c847512f5033e485807d076a0e4c474862b0caa285a02fc5fb0d9a017c06780eb1322067c97e85ff0caa0622075c0cf00be01f423989a1029e11e42af818708d20d3c2ed92fd23d21ae42ff86570cde135423e8655031603ac19881af10ca238c40d88dd032a22a20d7c39310d6241440f88ed115a065615a81b301a20eac137892a8317218c46588d11032233445388d3056a06cc30f80d10c8610ac137832d0a49053e4d0807d0632053a09dc7ef1139033e02f807d019e04ec239818b032a11e44d08186832b01f48f484791342065446a886311a2174c43b41958632174c0ca839310d615ac482419591c2238a0c5c07d24fa11e40c384c10bfe19520c3c8db121a0e4c475413b8bf61b3403e813b0bf6067c0c48990819f017c2fd86cd019e26440cf8187031306244d088f4831321a4170856511ed061e2fd86cd00fa04ee93e87ef0caa23d444b862b11be0e4c467847f018e2072067c05f00fa0e3c0c384790276079c4d089b508e606243f78f1d08fa262c2cf94051112213c4698895103219040db82ad019e2bb20c4c18700be268423c807d002a006c23e87ef08e6019c4c5933f11b6218c1708876830f017c2fd838f071a2504445885508e611a419788e511de190c0c3890724fa18a4437847d1e2e0ad40d8823b104622c40b9826f05d2095c38d418780fa0e4c0a7c47911a904ee02f807d0042005400d801f08f204ec417883b030e25841c98473107904ee02f847900360f9404b81990276053c93e8f4b04ce01e44da85f8827704ec43e41878b620aba0a7c479002a006c1a0838b238503ae429839310a1037638c80ea81af0e3c2eb405f8bf61b2c1a9801b07ca211c4a981bb021a035c02f88b30cde4bf404b80dd1106066409dc261066903761f680212535017e06b85fb06a61b2c1f68021059e196c17480dd0312017c15a82ad12ea227c14181e280bf17ec0c581bb04de0b3c1a9810d030e215c198895300be4a3c27488f101aa04ec441824b05a21d8439a814f06ce18f46e3413b87da00840f381e280bf062c0dd819504de215c198835312a60e3c1f2828d00be220c11c94b10ec21d8c3af873d0ee60da409d81af036e15644b9413b8e6a04ec10a418b8376065442b8331021a0d4c4a983e50b8a174c2ed8973051a06dc02f8883047252c439c821680bf098403c805e81bb0ba432d826f06a617ec36581bb021a061c06b88570662254c15b8173019e037439a814f0ba6176c4b981b70519053e0d785fb12a60e3c2ac8973036e06cc1468975069e4a3c12784d5046602040a7872b05a1061e2fd8953071e1904321897311e2174c2ac84e9053e1ae206ec5fb0d96035c42b82e906621d8478940d78bf604340dd835312a61b2c1a881870bc2179c27680dd22b617142ed88b311e225cc557828d145609bc32d82e9036e130c2fd835312a606ec08684ed06a2456c4b981b70316035c07c816d05a602043b192130e7a25d411d82188987209415b80d10e6a1d8478a418b86a2062ca3d44c186a23ada1a0c47d00cd0c66483839311c90c164c888c9118e1afc45e427d8682230a12dc6051319067e48c86cd11f9060e30e8ba6821b208436586c5124101f612d87ef04b60c640c1819f00fa17ec13e810d098a18cc798861c84fb0fb40108304821b17ec03e838b021a254c18c81bb033e0fb40108199098225f42d6425b8632067c086807d0bf60e2c2a5825b0d1e254c0dd8df104fa24742cf84c1110509f612d854b0a6a1a3c0cf81830bf60c640dd84c30c7604341c7838d0d961b1445089211e2e22d417287d504fa0c82347c25b0632060c0cf85fb098a1a3c47e86cf122d1a3e2fd831904b6067c0c184c50c3a191c263854b071e0e34027868f0dae1b3c44f861d07be0e2c6ec836105ca35c4459913517551b5e47f86d70ade21a236bc38f1e3a158447b461d8c3a240c36288fe8c3b1b3c363891e8683246c36388fc84b7096c0cf8183098a0c6403e85fb07162d3c3138645071e0e2c1c6868f1eae0d0433489471bb20b9445586c7116d) (ReplayFast.packedGroup 6 0xf7c00a85fb03060c3c1348186803f044c06888450b6600541ef807f009e006c1738021076a19d42fd818304d2007c1c0825b249a0cc428b8b368227034442285b307be013c1da867507d60f9432283190b56493410c87ef0bf619a418f82b505fa377a00fc18304ca013c2fc83ed07be0e3c1f28c1d0d2e0a5c151837c80370b9c01080d10bf6006c0ce847f0305006e068838b079a0b9c06880210636007c0d285fb00ca02ac10c801b04ca0abc2fc888f12bd007e2fd83eb07160f9400f818d04fa060c0278f43063211b41e68295052219a427b809f022605ba18dc2e7004217ec1f583e50c4e060c0c684fd05ce00842fd862704ca060c1348631071a1214230829505420df434985f885cf0cb418d80d100420a1c23c82e70bf50c6e196863306360a2a0ebc4c5063a075a196c38b01a20cb41e6433195ae2d82196c0d1066213140cc847b004211e4238832d062e3d6c0538132865b0cb444988a3066a227a196c32d018e20a44128817066b1b142fd432d865a17ea198c0d108f611c4421431f856a0c7c6ee432d91d6239c36288ba863319143138f56861f0c548fb42b59062229415a8890860b09a47ac42fd887640ec2888f8084b74f5c63c402187da008412d915d04be077a14dcb110bf2029c8cd8c7f18ee4d5463c425f8b663cb212dc0d110b6096c00d825f13d1006e00a801b003e0a6c02790cb0c15096e313825a81a34e7c06842f1823a50e2173c84d108e1b1441c42b784220ace017903c84cb099448d425f8c5e2632068c8d5009e0acc06882b705ce097c02f42e781a20acc45c88cf11ae1b3c2fd42b79172233c46d86c70bf50ace06882f101ae0adc1a282b311aa013c4c686310c4e122a15bc2f101a2233c46d85fb0d86086446b418780fe52b206bc251030d034646a80d701a203ac46c82b711ae218c2b788d081a3218c027838f002a0e3400d864508fa11a4075881900ce233446c82b901a2190c313898d0c2e236c32b8669114e09bc19c82fd11720b9c12a8261111221f40d893491d750b9e07588d90c8a013c1c7838d0c4e185c33488a70bf216cc926887d047a0b9c6e342fd87be005413481a3070202d418b831500fd035e06b88d71e720bc607588d881af071406b864d01d623644c482b78c5e0aba15ac2f110f10abe1c785ae855b07ac6bd428d8c8a191c0c1427581c2325a132c9b911f9097e313898c84af0c4c1f683df0b7e4b9a129c0e11cd1017e02f80eb118d033e07580cf1241093e0149294849b162c3a5424b80564812124c205237908ce17a8a3a829f00b40a7421d858e3d8210cc62728b106ee883894c81d719d407541b384ee44720d7c49f25e9068601693a4833f0f2c857419b87e645e20c9c0292585062e203940c83130f0c77f415782e22f320a7c1ef276504ee2088494821b0e2489c40eb821a17ec09d814f129209a40ab85fb0276053c4a489a7021a03ac1f68021070226ec87181e282af04342fd813b029e2524075825f24f620b20a7c14f021a03ac067815704d20e040c483011099062606780eb021a055c0a782690ea249ec4264157829e0434075861b01d604340a781571101053e08680cf12360d140a7889d22be21120a7c14f031211ec4114189829e031c446418787da00840c4414f8276053c0c38916831309740ef4187829e23540c3857310dd061e08680eb019e246c1a2805f11aa06240c3837f07da008412693f683130434067891b068a03ac02f8383030f15cc2ab414f8276043407580cf0bf60e3c0a7830f1e3a247c44385671229053e09d814f05c2061c43888630ace21b20c3c2e112ee0b842b9856b1221055e1f6802125fa19bc30d81e2829f04ec06785fb123e221c2b98874827704344a5814f02762354075810d058e033c48d8f610c8a0d141bf807d046a09e441982af063201f209dc47f08ea053c09d814f031223920a7c10d01d6033c0a78157030e064c23f84751052031c4754187858e09a47b04157821a0b1c0ab80cf0fde228a0abc10d01d652cc1f68021068a3d849fb837e829f4e7c03e410d819e017c464810d1186268417088bf1182158c02f810d0316205c0a78893117211d40ab410d80be23142fd80cf1192053c44989530d9222f40c3810d12e106560a38d26830f11ec2388157102d053e3f7805f0bf6254c06788c9029e18dc170895b12e5053e32382751eae254c170897312b60e2c97c410d85c2061a075c0eb0fde017c075810d029e062e4d088bf00fa11dc45d839308fe22e20a7c893102e053c0abc0c71175053e4d088bf0c5611d432a88b90ae22182086c0eb021a066c23981a10fde210a086c0eb019e0fac1c683e5029e0a8414c834506860cfc0868371120622dc42c84fd0c5a118445188f305da51320a7c15701d60b1c1be818b029e055c0fd85f8829f033c1f6802103c60c040a7884c8317055c07582c706fa0fb4010818b03c60c04422418b82ae03ac163837d062621120abc18b019e094c48d837301d60b1c00a801b003e065435a86b902ae087478c415787d60f940ab845e832b0fb448782492956062e067825312360084871825d1ca903ae02f818b0bf603ac36488bd0332017c41c418b8bf603ac36481a3032e20fa075c05f01d623120a7c3ed004219bc17f92fd03bd03ae0cb8846819f017c2fd86a5019e269c4e680eb0d7a)) (q (ReplayFast.packedGroup 6 0x20441f682a4896f12442e28597096e0ef420187ed066f0e24248806d0f3a1e6c38f87570f123d448be84d3066e19842948eb90b0512de2018cd9077a1444586842088db16141fe8033066a02346d28b4519a20f946de83bd08da10a42858db907960e92236c79d0f361c7c7618f451d920b3c104835a88bf1fb4722879d04121c7c2368f4487d735cc19a8cc505fb010c17e43bf877e369218cc03328720474693806d040a0ff419a83190b0a0fac248845f1b2a33346d6840907261444923445f88be11fe1de8403084a1e743cd871f1d863b241048f5108db0b3c1ad445f999633641db93ba87d736946cc8cd108060edc018842525ca1e6c29a8ec30b823b24185820928fd0e4e21d83871f5a1dfc3ab84bd085a15e487e43419ada0d0419a80b308be0e4c1f58d7708da10246bd847f1b220ab425b83b50fd214d45bd8dac896f0054340840907ee10943ce8fad1eca420c2d489f91b4e14d41ec850528be482a23fc3bd08120fdc212879d1eca35bc15686810b5214d47eb446d866a33346688cc919aa0ab48e280150d020fdc7d68f6513f216a41ec85352106482c66984330a0a12da1f5cd7706e60fac6ca83df878610241ef842487d735bc6bd83bd0d020ab420484250f3a3d94a3c85a886e70cd46668ccb08060dca1c9c46d07262cec6d58d9107d636921c9c39308db0cd46668cd11992335c66a911326f50fae1f58da888bf0d0419a80b308be35cc1de801507fa422c2368d771af22c348bd446d802a0ff4845846d1b2a369c1e18da507be4512236c3bd1aee1fb43ce877f207635c222fcd7306fe0e4e3f6879b1d862a846be437f866a331218cc33507260dfc18c8dab1b2a0f0c8a483df8f3a1dfc9914319877a1fb43ce879b0efe3b0c550831886ff4c841bf8da487274c8419a8ccd19a2332c1b9c3b729450d0619a80b31a4e0dcc1ef83930682360c66383bd0b22010c7228acf00fe08240a3854f222236221a0c3931a4e0cd4236849108be36441a08da888bf349c23f83bd0806109422f8591080610943cd8ec30f123b2426984958412153c8888d7888af082422b447f892233241a08cd488db0e4c69383351b4a33440218acf077a391403f81470412153ca4f8db888bf20443cd43eda6a2369a1efcd27066a0f7c6c18cc71b0e371c6c08491076e0fb46eb44578a9e44421f6c67f0a22392c8f743df866a0f7c6bb83ed1b2a36446d48ccd03d61a04204845687db349c1f68d8f1b3a1a043f684910f3a3eb425d85111b410fb620183ed28fa35ec6b791f10d024d0222bc53b268247c21f6cd7b03d635ba1f2c015091a125c1f884171b710dce693833501660f7c1b983e51b06363482f8cc687cb4c8419a83e5167636ac6c88da51b5233341f5d37b03d609021f2cd2700da0e241df849107ca417c66490c119a90f962488d931b860d060f5834086e70dcc6c18d8d1b0e36046c5838928564c321b9d32100da0cd41b98dab1b2a36446d28da9070e1244860437380da0e241bf838d09220f948608d9d06e633521f2ccd71b3e0edc1c743df866a0e4c05943bf99a22d246dd4393806604bc83b438f8e4e35f21c6ccc91b260dcc6c7438ba02620321bfcd9919a236ec1b9caa1224a4c3a1a7c01507ee3b8c24f84a121b23ef21a0c681079613ea19cc48f0a0a12ea19ac099036f06dc5f843318b16400a196c1ff14090c7e20b849d0a36489a18dc4d722cd0c6681d8d9e861f14d4075d1ab159e0cec5b28555007a3bf43f3879f1ece1e8c3708641077e03ac10b81cf0e7601745018576856b073c07541b79ae606dc3f98c66836f2cd459882b5046a35cc18785c5063233148d58b65036e03ac0e7802924910c6604e82b4861f00f417ecefd1af90b9e3da845685c3127c2229216857f0d7c12342b59ae603f46b642af83fa0a96905843307fa508c2e04183802a0fd48188a25044a106ca218ee326a204f479190d9054a0a4c14f84ab03050a6e11687470b221fec00c939c84e7162c0f2427184e209cc36c41bd837a3c8a14ad0011ee50a36248872884fb1e747e34277886648e2134c3c326e509962bd8a268007010c20790a100064242131d1170315097e00a90e321063c7a12bc2bf2201070e43f92dc837f0b1c313833f04c5008e00a81bf0386008a10ec0151636515c35b407f880601fc3f641878c52112c91c418382d2012a075cacf294a391406a80ea82df0b5c08c930903c9044e2788b1a81d70cec7c240d7943628642b289d480fb41740ef4015802a01f2010c197004103465f98d26819f100c8b2807fa2320ec202fc02b297d007e8e791231a71005600a801f00bd00861899430803f007c00a80eb2996246200fc01f002a0fac03f8021019e1b9c44d8015003e0fac03f8021019e1b9c0d189490bf5033e0cb83df03460fb42e081b5105a17ea03fc3ed07be09a412e85be8043034442d801f043a005401082e101d621cc48e85691225008600f821d068a00541f683df0b720e3c305855b05260dec12b8844803f033c00ac67507d60f7c1c583e501a20ed401082e7002a17ec0c1827d051a007c02783cd0fde097c15a829b0b5649346ef82fd1bb9007e13b86690631005600a8317032e035c1c0401b97da31045fc947517bd0056422801f00420f9402780150c4e0c647a185ef0bf20a4c12a858e802b007c00d82e70042) (q (ReplayFast.packedGroup 6 0xf48a1802903ea37cc11185910e4114a600f81b7080614a469880a901a244843cd8789229a02a40688203013a165c57780a707fa2f4c5688043253e1d9c4108bef26a240c2294c01f04060ff4201838900da124405480d10a2644843ce871f227609547a882cf28fd115e014872a803f007c696801f08060e242948dd30fda0a543ce879b1baa1c7c2af878922fa3d442bc8135059e1fec66d804323b6455426984571ba114a6201801f0a52205c41480a501a120a628991210f3a17a67d685e8902f00dc2018bfb228600a46ea914d01a2209441591dd19b514a600f81b71b91007e0db84030fda1e6c7618789102e20a441680a501a2026465d804321da3914269801f0a5234f2416c403092220b47fe8433014a1084417c51301a120b61c484030fda1e742af85790f361e246f882951be6026466f91db1c8a134c22b8dee905303f45f180fd0fda1e6c3c4879d0e3e100c1c4855f22fa3d442bc8135059e302414a8c0b0ff62f548ed8e4509a6115c60348178fda1e6c761879d1f5a06dc201859715de20a4416882f164202940688513013232ec02190ed003e205c69e482f8fda1e747d680a501a2144c2f4482d9a6220a405280d128ea15ca414c0fd10522f8c2cb8aef07fa03f43f6879b1d861e7438f8fad08060e242af8f510af20b3c56c882d01a2144ca3a912921ca2f542198c072416106487b83be905b07f40f0809b04123b245ea482b8712010c395482981fa2ffa413c1232351209609194388e57162c0fe8fae836f06dc4128f79180a026467241b7904a06dc06884031a6e1cac8f84825836e2c7c06841b79ef206da411c0a718090c6602183189043029c5f541b7814a06dc602481f8086051c5af903e903b010c94f8efd1ba20d046ea4815822e3f323acc40322421e7438f88150f361e247b28fad0a260e2440d8bdf163a330c8a19167257e12442af91290aa212ec32c861f08561d6240dc5130fcd0c1650a83051411206624683be902f4d441574815a04a2c3a409c391079a0e14604853b0bf22a62406c3eb0d39202e5eb80e1181d200625383be8fff1064a1247f9807a00a407287f924c51ff61fb845e8ff33fc484c47e78fce2004a0a47f380564b823f3c681240639423eac41b08d91f4e20d875787e61d5a3d7c34116210936251824c8ee714d43b1c58b03f64f8a126c12104991d7e69f94491c411d5e24e846c8ea30fec8d78e5725791d361fd874b8b220fb22f0c5e126191cf60fc93ee8e730204a30472ba24a3d7a393c5af1bae0d846e3471b87f60a9e24e8419077d059628d868f07f61b5c25b81fd0b164af4164868b1f4e00740d690950c2e0a9c151816527051ba60198099269e339c8728cba8dcf44b426446d78d22519a35bc697040a4204094802524491a3e1fd869702520532344c1f305ae4912337d0f51d9204d410486618ff20452081cc5d020631f232ac403071232049a58c5c8c830b5c91881e301221a2202bc0571b8d18f622f8de08bd32c34894414188063e4c0218935163e34c45f98dd882070e242018513084e1e7424787a50e661e6c3ca871f1f26050409c8103269a17a231dcb1119cd18de5f98cdc8c6724dc70c80430a2640348e78d3b08be3852316cb1f1be118ae8d380b28c3b4f74867922a8c372fcc5fe460b8c82190c1d6460581ca4fa22fdcaa104222c2a2fac09d17bd179e00891048b07105c09e85828bc300f41db914a8baf14d42e845d3826a0d5a157c58b055d17461fe858b1dbd16be1ae93d88b5b08b40ef45aba1364ce22c1c41723663b741df4577886643422b9c09919bd15ae33a8ed88ac73144021929f20b6105c63e455f80da44321f5c41707d5156e50a82012862267a2acc2d903c5155e28892fe8a970b640f045298412153ca4f4525a0320e3a00ac0151fe913f600a88ae89f700547da44e7802a3c1a261c0151dc5130600a908a896f00547724495802a139a23fc015101511b600a8fb688bf005484143f1802a3e1a09ec01502790fb600a914e87d7005486643e5802a3b5a1efc0150ba10efe00a83f085ab0b5411481e0871f00540fd858508363b8c11692b906b64a7416c81ad0a62185c2f584a50439042e00a85850092106c771822d0e8e042c7dc85310bd60d44278821c871b14d4492437f9b8236f21b9c43b21910d0600a8b8a81a3034419acb3d18cd0c663e9903e852b50ac8a441b7a31e4c32068c0d1014e06da068cd6d01a20cd4059803324e20a5217ec21122a90a56068833501663ec46b98d71002a0cd4068829506fe0bf41fd8591229e0edc6bd8d79291614ec99e42fd816600cc6b88015171607f49a78d271af235fc0a3850b254d0ab6892930c852b0a541c783b71ae10a5619a8403071a335c6658295055a3bbc66a42958806332c1db81fd0b1600c4972853520a103466b68341066a02cc18c82fd06e603446b982950b222fcc6938043077a391403f91db09290a565f98d2707ee16440fc83e508bd034619a8ccd19a2034420183bd03f216441fb8033084a1e7438f8f51059e0f2c0f181ad05290dce1df8d951aee0f7c1b943bf97e635dc1b981f908fe349a17ec3191ae60efc17e8335199a335c66a80d10712050456543bf866a0efa18cc2e300660cd4046820528720474693831907d6161423684b7167e33346d684090a22109c3ce879b1f5a) (ReplayFast.packedGroup 6 0x3420b2c7ed0f3a3d9400d8057028203442898fad0fce24ec30d80990c6d050604d80a50152336c07e8bd480af006c0b280d10282015c17e8e0f07fa085217ec0431dfa0bf458f8df285fb100c890879d0efe010c94f801b0c5a0ff4260903b1bdd015e02b83f702820594068801b1c1e0bf470684c11c2243b486b88231b9d0bf60b2946f01a10856021929f1dfa38342608e1080af05040b2808d01a2010c00d8403205a448494f81350f461e6c3cf87a71d861e247b38ec923e611440218efd07ee498c10a8235234e015c17e80a718150bf628982fd014e130460342fd9c2a12a420b85010d4a434c70d421580863bf410482151c322da41f38c0a842b0fdc10a8dd30982374210ac20907ee18cc2608c0716c60f9a0a0c16501a2100c17e821502824d4c6f641418282100c9a98319814e2ffa0a0c40326a605046e4421587ee05940218efd042a38440b2804301a24a7c00d845f1c19085606887ed0f3a3d947d6881b00863bf400d82150fda1e747b28fad10360fdc021929f00360c3e5f9863c85fb05943f6879f1ece495c06841658152059215ad3531be5059615a8165052a100c9a980a517fd0ad60b2829500863bf405282e7056a302a173c0a518090ad61fb87ed0f3a3eb400d8bf308be2ff4603868106710a56021807f0aaa529432187ed0f3e3d9c77e80fd168e00a415a8ed4842b2fcc6f241658036045c0b2829501fa450c71f907b0036045c14a80fd042a05548368eec852b05940218295014a3bf460b4295a1da0294605416582ca0a5401b80fd1ba6006c08b9076852b014414a801b07fa130407e82158806373c6e4910b1ba105960b280a51812006c08b907a82cb0594052829482cb006c08b907700264ab4589410d9276034200dc10d003624ec05480d080370434053801b17c504360b28d2d0037006c49d82fc8037006c18780a7003f02745ea401b82ca0bf400f91d9061e01b400d84030fda1e743d1879b0fd61e2418c8bfb069e15ec77e810d26ea154c8348047008a12642e4833d042a0b9c39d434f813233da18cc3fb0b220fb4609809919e50c3e3ec82fd81a202a40b282fd01a2026c66d42fd803603440b2834f05fa207c1879499228638f2187c0d1069e209c0b2801f01a20d3c17e881f0036165c1568b73061e3ef217ec01b01a204941a784ff03ce010c0528165003e0fec1c48319182e15ec8a487990f3a304c7b282fc863302e4052859109d60c64609434f869e059400f93771b91126e2c68e42869f0344052816517f50ab609283fb05590bf6a4b8f70855b514c20b84fb1ee1007e15680a70036007c17e834f01720ab403684b108060e242fa803d24c61fe4a2480291ef21bbc376870f0e3e1e24138819322ce4afc31286430856154421f87a90f621bac3e6849a869f3d7c8638ec30f364e6462642fd855a007c00d80a7013a0bf41a78bd521ae33aa1a7c01b003e0ab417e809d014e0d041a7944919cd0d3e8ec8bdc85fb02e40538f5f218e0c643828ec30f1a1e6c3b39399189e0d0462542ad80360ab47d8816505fa0ab400f801b07f63ef460a87f92892435c2198e3b1c7e0fac3a842fd855a006c7d88165055a006c00f8aef05fa336c1a78bfb21ae37521a7c341069e2b6ca248b7485fb1ce400d42ad803e059417e8e230dd20ab47af42fd85fa059400d801f103a14a604c8cda85fb007c0b282fd1c463de460a42fd82ca006c5fd8f7921ae1d7c1a08e24803f059400d80d1003e02a46e9809b01520294a30401f81a202a40528165003e0bf47bc852885fb026c5eb401f82ca0bf46e380b9003e374a17ec57301720c6417e401f803649c400981f9024a02940b2801f0b164bc47108c0f03c60b3c726457382ca15cc374d42919e915ce00d812502ca007c294c09b19dd0bf617181651ba6006c092816507f6007c2c581fd20ee38840098fa71ee1059600d82fd0ae6034449d852902ca0bf42b9801b080610943ce8f650e3e0344872879b1d863d7c7d880d1127600dc7de85350dd249c45fe46e983d6168c6038bd50af21c6a10dc1cd043515ce17e80d112760bf420181650b2e034435b93531a62100c9a987d90ae51ade11a8b4d17fd059607e81648a533ec45f1416582ca2f8c69d82fd01a2006c2948099197514a602190ed253e34e41a08d3c82cb059417e80d100361f6429491d90d6e02641fd8c471f7a1c6c29690b71ffe4af235bcfb117bd14a617e80d1003647642948099096e301a294c01b046a3ec4a30416585fa006c29480d1080605948ec86b701320a5235bc099096e30948f8879d2576301a0b2c0d108062f546748cdf03fa02348f8803121921e74219871f02ca1ba2294c2fd0fb2034217ec0fd003602945f180a501362f5420184250f361e24761804305fa43d48f9903f026a11446058f0f180d0a566f88f791811007e00d930d1ede007a0dbc58b25020cc200fd077002600940fe858b244a1adc7d3401b803634dc0db8099003e03443ec801b19c906de00f80d1003624ec602401f814a02a400d8c0501fa373a00dc01f102e0344053801b229a2f8a00dc01f036e205c04e840301a244843ce871f1f5a144c0538529046a0e24a3a9129086648343ac801b22820a540ff914d1ea22f841679486803703448a6801a902f02a400f41b7836e34c400f81b7014e02e4248838917fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c1d6854f0ad2159436a86a50bd608c411780f5018631d41cb80010a520eba1d6c51d01a2502400d8c83077a45143cd8ec327ba31440508c7106ce10d43d287330f121e8c3d3879d0efe1c7c282810508060ec41d68001000e149c63a83970ade1b54294c4df2699149e20d8afb15ee067c8538c5c886b502400d83bd228a1e7c7b38527086a2f2a293d4090036320c1de91450f4a1ccc3cd8ec30f463e0c082851d01a24f7462880a1009231c41b3824504123acc09a934c8047008c865451da812006c1de91450f3a1dfc08284b1013e314428e8c710a52160a28ec01b2812010c1de91450f363b0c81f8c5d0f1247cc87a84df026a320c3d187a70a0a451c8d28c72886b00a476a4105a8120ef400d8403071232042a991431dfa45245e58001000e011c02280430f3a1e8c3cd8c510f4e1e24050906918e2114428e8c7d013e10640688513190610d40e5810518ba12a40af875d0a0249cc6394435814231c41b3841922921e8c3708f830f3a15d4122864f041204149fe8f9a820b144c38f8fad15ea2be457d8af70ab644a4248855f245a31d408284bb086a4b5c91a85268a3b006ca048c81077a45248a18bcb0f3a1dfc28e8583a07631d2107c20f0d52173a2b9d35f095a042a2adc3f51f5a157c89485790866414c87b91f48a4b162c2924529895614fc01a83cb27d60fd42f680430b2e2bbc1de8e4500fe08242a780ab0bc6156c32381e7204e198c512452583f648c228ec035077a0f2c9f5843322f513ee86c83a089b3127420b851d24ed12b61fa858503f61492255c3f51fad126620b850107de17aa211cbd10142316a1d9c7ed0f361e243d187eb077a100c2a9857b1dfa41a42e484d9233d0d3e1fc85850bda088c0fb904d253a28943178531035a0d3a1cccf5f1a6d0d3e11194870b0652221a6c5310bc90cf679185ea8203040487a4339882e51a218dcec30f120c6c87a42fd88664faa15ad18b26090a5628992fe84ef1a044c28f8a8337027c0684165882e010c7618789010e43d410481350bca0ecc787410f8922280405c82cf2651043616781a704e5021628884270f3a2dec1a680578a6a09da00fc67b08a241f426f84330da21934243401b810a029c02b801f1ef2006a02bc0570036021405380431dfa3de4605405780ae0fec0428295055d006e02b8085021a0a540b280d1077a006c0cd84a307f6029c15a82fd0e0a43d409a810f060b004480842fd9ece1e3492e9257184d0ad61fd82afa91e404214ac057023e0ef400d419b813a337a0b2c0a90109043602b8085006e0fec1de90c3003502161de808502ca14a414a81650336043404d80d117f63de486b8e24821b015c00d810d052a0ad2086c165010a04340cdc0570036047c251819b02ca374c02b8295055e026c7de853501a2006c08f84ff03ce059449d87ed280e305a14ac165010a14a40b2808500ae006c08f84a307f6100c14a82fd0982130c6798bd719de17846eb8cc70a16148421184cb0f3a10cc59742fd852a0594042810d9016043404281650dd2100c04d935319dd059602b801b023e0594019907702ca026417e80850671059617e81650bee0f3402b801b023e267a17ec0570036047c25182fd0337111c0cd42fd82ca015c17e801b0132075408f85f3060a46dc4b1430580ae006c17e809902ca3ef429a811f09fe079c25183fb0fda1e747b290bd0b4616a418285790cea279499a83be85fb0abc7d8805682cb0bf404280570036047c25183fb02ca00cc05280990eca03440f383390b0a130484083bf19ce47dc2d7850d08521e8c7c1824719be00c49708565133217544cb433999d2100c19c416585fa015c00d84a307f6059404d84c301a224ec35b416585fa02140b24339a6a6337a17ec0571f620a5602b801b09460fec14a87d501650a5602b82fd0035021602b801b023e0a54a2080570036020414a808505690c160e68c0a856b02cc08f84a303fa139c7bf90390839021602b801b023e0a54a2082b5052a006c02b80430806020404280b2856b0a5400d8057023e41ea042c11f09460fec2c283bf098207f483b8f7f004a004c351929d026a063c2ee8085099642fc3818ec3086614d43bf879b073237d432f8dee852b0a5405280d1056a374c02190ed253e386402b874d1c290ad6182805700360a5405280d100864a7c77e83fb08064d4c15a845f1bdd0c1602b8fb105290abe02b801b023e128c15742958102015c00d80b3052a204c5ff82fd823e3f42157cfcb016506ce59380d08183030408a4057877a015a0a0c48f0a0a392c91f405780ae0504672809b01a224ec04c8c048283050402b81b30fda1e743bf80992076337a0d9c165013603448a68b1f17fd059666f8f7917a9050602b814101a20594053809d229a2f520b2c05702ca06cc04c801b0282034420191210f3a3eb40d982af0e1e144c01b8ce919b633ac77e8001000e18dc171835d20ee07f47fe83cb08660c1417bc4bf05ee0332157c09907ee33a426094a119cd06ce201801b02820344890879b0f121e747d6851315de00dc17e914d18122f5456c8c0b20d2114483b81fd0b160abc80c8ee109ce106404a8c07162651fc811801d086606ca17ec4030036050406891210f3a3eb4577803707ee0bf46048bd515b213042618c07095612b481190d91ff50bf60a08215a29a) (ReplayFast.packedGroup 6 0x3b241df87090e0a3e0c3c684d3077a37747ac822f08a609142b483b30c8a18a47708336877b00cc1788337a5f20cda1d9c64b047a2a3c53e8a9080fb16c405283df0a464c9479380630b0a00141d98ddd1eb2114c1de843500fa2aec31a806526b5114e74e8db71d4614242054435886a08dc32543b38066029417883b2886b3b24382878d09a615a45198a390d7e28da1efc3fd014a13041d9c043081e00141d9408396562eb45a18bc3239614541b382090105018e2ed806307bd100e1af8e0a87bf3c7c0fe835a80c7018c1fe86b10982176c0fe83fd0b0a4c942e08ae106b50ebe70182151bd5018e1fe85db0b6202940318f1f06b5018e2c283af07be16c42ed84a509de018c1de900f0901018e031900f090a0ef6314807c8767380c1d8cd75286e34d21d7c4950a450eb618e93a2866f184c25786030a910a6e82d9384838f0fd4a39935107d612945694105829604140e34231a8ba371a117cddd0e4e1d146c24105820a083a10bc1cb180504168ee82050209085621d83b922ee40ea107c00518f1072e0e68dcc8307510c05186490305071e0028e06837737742d680130959052e0028ce2820b0ff42618585083608b40dd91dd26be16b41c79231003214c430185ff095e1d1c27885ea82070a7c7918f3681fb00ac7fb86f081d70fcc22f40cf8cfa071a05bc3f925b501fe357858e808f489c37686f0808b08e43694023837a150c061401fa31a1e2a00dc5891001001600d9409000a2f2c01e87ed0f3e3d9c931801e800b007c00d9409000a31fc3f6879b0f123b0c3d187a70f3a3d947d683bd008a011c63e8417004631440218acf22aa3d7ca5284d3026a082462e84510a9e126425484f90d4a140c641807f0a3631ea03fc67b0da215847d285a08047011400d9409008e31f420b8005162231d4011875718f5008ea04801b0142011c63e8045000a1fb43ce8403004631740af829a80472c4463a80350092028438f83890922157c2bc8357045a04d488880b70045011e00f801b281200143f6879b1d864f746288b1118ea502ca04801b000a31fc3f6879b1d86007c9ee8c51014231c4022841b0a1a13543ca879d1f5a100c915848f020616441ab822d18e604d416b84e31a3e4fb43528b32808b007c00d9409000a31fc3f6879b0f121e8c3f583bd080632041d993751dfa497463e8209000231447cd91d502be31d432a940a803f006ca04800518fe1fb43cd87890f461e9c1de840301a2007c5e5803d22862d948b38c810a9e11440228c7d046231445679155026a0824787849918f61a9464185110cf61b442b480292495011600d9409000a31fc00f8bcb16ca153c8a18c810fda1e6c3c483bd0806459c1c48453008a3144567814b09b62bc42bf80fd003650240028c7f007a0ef48aa8b650aaa15448a18af515f2085c07585390e75011620d8591014608b49ac401f803650240028c7f0fda1e6c3c487a30f4e1e747b28af515f20ef40228c81003e31f404f8c5100862b3c8aa94a509a604d419d80d5041211442a7855509323c3c3528c7b1906144433d86d10da6158432785a90e6a08e4794401f803650240028c7f0806007c9a98c74803f006ca04800518fe1fb43d187a70f3a3eb404f8c51159e529426b80f11f620f2c63d801f1905011600d94090fda1e6c3c483bd24ba027c6284005820a034400d9409008a32040238c7d0a1a4ffc0024045800a041486b80d0800b502400d8005008e011463e4047a812006c03f834118f50116002940900360414068807f18f60fe41de850d08521e6c76193dd18a2130c25191d918b90016a04801b179601fc63d8c81000a31f477e8043096e3142002c01b281232042a9810501a201fc63d8af515f20ef420183890a1a51bc2148c511f621e743d1879b284231d43bf8f830fd61e2463880cf041e41a40008005008e011422992e1072a04ec2c585350c4614dc05e876320a21b6c63981e7039648ba082d40900360414640807f18f608541a08c7c842b006ca04822f17963de463a821518a201fc63d83bd2542320c62e865f224a47b2117c01b281208546288105190201fc63d83bd045e136463e422f8036502410a8c51008601fc63d83f9077a14847d88c75261a522c3cd8ec3207e317489a843323750856a04801b013e2f2c0828c8100fe31ec1a08c7d07f2130c24f84a115f62bdc1de8f7918ea111c86c8c831362197c012879f01463d9c3788c70820b502400d810520be3142082d4090036027c8a18bca80ff006ca04807f020a08c410a410580fe0144082801b281208bc63e84170b0a0ef46288c8326e61e6c82d85ed015d08c605180fd18e101fe1de84032812006c5e5807f01a244843ce8513020a08bc63e841715f62bdc1c48b1f18ea0fd42ad84c118b901fe082801b281208bc63e84170b0a17142cb83bd0806027c628804319064dcc2888e4500fe1e8c3cd82090a9e1e9c82d85eb0bda1a94638914718e64ebc19b8c5c845f04142c2801b28122bd457c83bd0806451428287a30f361e9c7618789190610d41178bcb2446459c0e481cf039a153c2b4845518e2510c2f68c510ac643d40a584df0e6a1b5436887750cfe0da2117c51d01a2502400d8c83077a45143cd8ec327ba31440508c7106ce041420d8049086a07143d287330f121e8c3d3879d0efe14142c28afb15ee)) (q (ReplayFast.packedGroup 6 0x3ec2db8fbc83770fe42c283ed000a38140028083037603f487a87070e6235d49a68e0a8397020405841bb814a31e20dbc12502910656102928082930fe40fe9077002606da082c125179e3afc63040fd827e0652041c0fd037605240828083009e00147d88deb0296010c00281cf03d2377412691950e06072a0e7d1e10dea3b0c078852107f243d409a81cf0946046c89a866f1d9e3d0421982dd0022005c7aa83b51d6a32a403341cf80861bd47618005039734d481f8e0483930fe42dc829d099106ee041809f0293020c0278149000a3ec46f5414981060524027419d80860db20a4c3f9000a16146ba819d19c6010c1f68148833b00141fc84c30f5e12342518e05217234d20a4c36d1c0904361fc8697016e0a742dc40fd8682013a041c0050106373207bcef5057d020e0028c0300de02d40418c310e19020e013804f000a14840418447165a37745d98c9117b502f610480bb9626004c83b40638a0e32ca027c04f000a380a027c19d01fa03dc0278063021a3dec37a80bd082e02ea05ecec31d9208242f68585037502ee0e58f7b083e02ec37a806b254600b42078043211a05242478ec31d920cec37c8f67071209c40028c0316b60f0476a90170636073c0e485512432464c36d861f0cb202f20e5c0051c09043607b804f01fa067403180ab01fa010c2078005076203dc02780fd033a09ec021840f000a00b47bd908d0dea04d47618ec9041204341b68b4307cd04367618ec904120fd4260800517620f9a031c04300d600141c4802d1ef61bd437c8ec31d9204346a0806318220f040e590ac821b082476080b91ea2043436e406387ea1304718848f00c6141c6eb419d81ee03f4002819d03ca08dc0548c78846f010c207800507620fd42608237000a35d211bc043000a300ca2a8e0483cb001405381e5015631aa0f2c005014e00d41fa8043081e50dc63084c1195a0f2c2bb93ea83771794298906081ef03dc0ce80fd0376470c002823703ca0a6c0548c9685370014054825a83cb17b40218585000a07941fe820320622894317880d0536308c6cb94551ccd08de11b80a90bda16140028deb0537001414d84171aea43848778c36846f08042f68585000a325c018843b0536105c9748cad0cea1a0c65941e5992e2f3c8708c6a837717b42c28005014e325c1dc8031207610ec14d877d082e3b0c3c48cad21ea47cc24784d722e9060e09b838a81fb052c07e819d009e09ec0fb8182833b013c082c0051b99018e01a91930866018a07ec597020a03de0028deb00c30ee43fb404f800a380c03080f7006e41dc0278043081e020411a8005071203f405981171806115c69a40fd80c203dc02784ab014a00dc5748043081e00145ae8d7526a20ec470282f10a12102c6ee40f7809e083c0308585000a03f46ee81e92082300c0f480750dea3b0c87a8135000a3b2407b8209008601ac2c28389005a043c5ae83e71a6903f67bd800516ba07ec59286f50df23b0c7b38ec9176608246018b55006a018e1e593ea80c30014701800500c6018410780050fee37aa030c061000a06748e185d10a6a37ac07e8c02833b00cc03083fd033a07f42e8915325f23cca0cec3fd0b0a0814a1c85bd22a60c2c2da4061800a380c0278043010208d40028061079a470c0ea8217016606ec6ee8deb1c16300c33f835f2056279c4ec8433033a068c10c848a8377020411a80050166209401280131626082476487051ece1bc46014061809e08d4002806300c1035e1b3851514f5018e1dc8dea809f0014671806301ae013c1fa84c30b0a106c0028235042e07543d5822d0cda179429885ad03ca07ec1a586ff0212258a06bc04f000a00d41e584ab27d6110c67183f50b0a106c261943d2366194433690f721b612ba031c04f0b2e04140028ce301ae410460180050b2e0414671809f00c5035e20d858503ce08b41a6929c80fb00d41fa8572809f01f42cb8105000a338c1e083b5009e001406b81bb1806106c2c29053091a013c01a809f27d610cc11b8bad1b5e067c1d28d5d1d2e04e43fa42379c1608dc6ba40d78772020e0028dea80fb165c082800500fa035c6718005009e06ec0028082837716140f381e916ba06ea11bc5152325035e03e800501ae036604f8ce281af165c082800519c612ac2a083f5009e001406c81e901ae377206cc41b095616c41e5804f01b24d7c0cf40d980de25aa06bcb5d071d01f62cb807d0209020e8208c0280fb01bc002825b1bd5018e6718e0b1c0637ac6ba870d0a2a0d9c37d87310ba605fa030c06300fa020c1ad81fd075e00146ee83fd0b0a4c942e080a51eb208bc291845328fe4a743348531066e1a7433886030c4e035c4ef806501b2018206bc1c5046e380c6ba8e050a12035a1d7c0051bba0ff42c282090bba3b2419b83bf0e1204f47c183b3260d0d6e01983fd0b0a0814a1c85c10cea0c2c1ad80050bba0efc24683ae80c301940308488810701f4031803307fa161420b83eb01060cdc10485eb0a622c4a19bc0051bba3b2438487051f061e3426983370767079c2018242866f0ff499285c1014a3d6434e822f0c4e09142b485651509020e1fe8585082e0efc25283eb0982013c0028205104a50e42e086930616020c30b835b1de214ca03ec063009e0ff42c280050b623c9c99280a507be148c03e82090bba) (ReplayFast.packedGroup 6 0x20a155c02f0aae383212dd1ed0f9e461a041c2350c22020c15580230a92096c1e184290f3a1e8c3cf86f70f4e3d9c3868c5118e62f2c6408c7d18f600ac8d892d70d4e19fc2b786d0855737741558c031c0a31e4701802b0cfe1882155ce65192e12fc733867f091e15d490c425b8a9248ec213879d1f5a07c66ec8def27e637b2041c023064a0c441bc81f1057a066404141f1864a1fbc78d82cd06660c941a0802304020de478d82ab046a0c4417181710b2e07c425f939f04b50d06011820106f23c6c16682ab0fde08d418882e302e2165c2a481f1066711cc0cc8ebc83e329ec50e8ab906660da43bb873703e10c96192820525d24cc42734325804614b47e28325095a02bc1a0818728b1152628585111c1914b619284ad098202bc32283f5057e061c83294108983008c78494850d6619b420e9052895b0fd410092d2864b008c19281fb0b764be43598f090683065c0d18340864b0c940fd80230b7618a42a48f430a5e14b4149829113490c96011820106f216ec29a92f90d663c243f7927d065202ac13581990232082425684c1005a01c419286f4895b12b4257457794d20bac52842bd857a15dc36786c7158d15de15e8a8d0d862a222bac027005e308a2b9d21907a2155a260c4c1195915b64de86c3138112b6288932b095a311494285698a22142c7374083937a020c4cc4327864e26622b1c6b90d660a442ff8f428ac30f749ea455b868a4542067c1eb019d01fe20b807e8ab30f143f9440d881a472202dc60f00b508de2ca82368aab0fe436b41878796061a0dfc2ff037d1546018893c8a8701ac9be453fa79e2d5229cc1e9141d14a61e1939a80b7181c02d45278046444212cc02320a1064612c819085bb0b7473d84131a151476262852289af03446d144c386be0bb203ec07d0986135c9fc8db089df03f49f88cce89d313a46828d9b026e353a274c0fd199604e465e44a5956a129455b44db94f6287411e89ea89b31f8435f86c913f501f603e936b1b6d135e28785071b5d130e28b8dc10a1636e2260cc612342316225fce650a0e399a257cab9156e1b0453d4325864a340c73388111a9912b61e4850b23d5129635e8ab889330f1c83342ed94ba29241768a8a85eb00bc90c423b9332258c11d897885df0bbc17a8a58892b288450f86cb14150ef63f08ac113d90dfe1a8821c868326ac4e289ad138505760ae868485e715b454142e985d2294c53542e985d20bcc1768a5885d328f41748a44864f290452a82e514d90c968429075078e30d2031ccab00c632b215ecab9156a1b1453d4233857a27fc1198a4b05d6297a15ec353148627fa03ecead06fd008e011807c854b0c9c19282bd0ee106ee7bf8ece809f51246a54023809e0ef415283411bf6008c60083c9092a372c0e681bb19c23804014850b21f610a224ac0a9013a49bc0688ce1218e34ca22bd449197d0ebe6e883af1b9106ee1de81bb054b0ef4011804f08ae37e46008e010a222d5c102859715de16141e493730f3a3eb438f877f207637a401b82a5104a0bc49a880d11a6643946fd4457809e008c60083bd0792477467084570912372a22bcdf907fa080c22b8a251bf619d424785051c964512244c02916cd1216072803b213911fe0728db888af0ff42c28417077e0fac2f6820308ad102e20589da88af16f4799933088ab13fc08b80b2877b013c1de8df688a70d448a844359a9a340c70f8e6724222f6a205c9ef0d8227c21dec04f0046300463b8027077a0d047008dfb0a16101497f44039ba207a46f043df827e060a1dec023009e30041de804f1bf10ef60278c77009e3a9c37b879d1c020f249b943b3814603420cdc4e90a45042e00983a28047008c03ec04f1bed008e0118099009e008c63b807d1bd20f0c0cd810b1bf1066e3a7819a80fb165c577807c876313cc2f543af880a4b921d2c72f0e5a1c7c7619196871f04dc09f8d3887172844941435b8a2e14347474023809e37dc1ad802301a2013c01981fd071637a41e18b271bf20d049a78dfb23b234ca1c5cb570066165c5778ffd1f620f2c1d284331bf21e846fd435b86b6008c058435b8bda088c0fb9487209214c477985e3082e3c7a0e7c43b039e41d21a7c03305e1008e0528022869b10b43e09386869707a4999433d9e9e345a19dc43b0c7d0cde247948286374844386430b83d224ba0e3ccdd03d2336a083c02f1719023e6e581e91bb5008e0278df7011e013c055802318ee37a401785211b9633849cf8409276243240f48433165a376a047c04f004631dc6f48df9273e1fda011cfb1009e37dc0278df90b2e2bbc04780f1079612ac28f85410a7e008c08381c6811f013c01a830b07964fac219808e8617013c63b408f811e37ea16ec4050812343a15fc0350796110c9f5429d8a0e123c8b9429b9f76325a145c3f5051618e42a091f4846f07ec2ac420f89224642041c6c51381013e04182350c220d3c02741cfa5da12fa0c1c50f266d041620780430305020e0278083020a083c0028ce303771614116907923b9042e20d83f90b0a042c11681fb0ec64ae48f1847f067904160028dcd0102020c00281050376083c059811f042e075495082368377083c0199494820b0fe42c283ed0376020405980051c0a06ec2908005042e07540418105041e073c11bd1c303cb0f344ae41cf89fe))) (q (q (ReplayFast.packedGroup 6 0x1e747d688fb11f232dc62d828512520ad409f91c7040231942bc92c8838f142c04681c70d4e2ae432386b90d761acc94783510bfe18344e784e900b74eb400e805a8657026438a8c16850b32dc9f98c9284df0d3c3928d44847310141e291fd0ab21e6c29a8ec30b764aa433a8ad71a45084e5e88c4317c20ff40358340838f10142858d07193a367c712813f014e309c74a87070e623b2a020c4050a16109c3cd87951d86001435391cf027e44ac02089d3238e138c2728a112506084c249864308b22a343dc83650eb506de993928d176d054679583de81ab1a9c05dcab91f8a0c44041c56327bd018e0318e050106035405d8023265e438c08d83f91382148489a89a908921b1c2b69459133102ee06a8063017606dc63e40bb80c6020c01181511bc202ec0f480051bde478437b879d25a23a3205dc1c7017606ec11c80a11ba108e60518c1283770f14855914882a34d7406ac0631c0a020c06a809b00c6008c0dd8151196a32e489e809b076e328a0a8c0230106018c06a81bb02a2378411c80051d0508e601785110cfe15ca0a8c08302a203520ddc09b193210a46f082391c4249b47b581ba8473026c64c80a10c01035603180d51c09071e0518e20837748ec9638e6e81ab018c04180230136035465a8c991972026c631851112724e2c3ce40d580c637bc98180231d5635ac2888491290502ee0518e3c80c706ec05d80d50046018c6ee82851bba0d7c3538a8d032e2702031d35d0176035403181c70376020c3538239013632aa11ccddd0a0e0caa031c1c701aa06ec041809b00c61a9c11c41c7837602ec06a808304de071c19b8ddc850b1ae435d8fc50d660c4414885ff050a130a0e3ce030d4e008c28381c686c706644e0426f837602ec06a86a71cca12fc1378ddd0657451c9f98fad101d09be0dd86a7010608e601181c78b1607ec16a86b91382066455c40bb81aa02ec6e64159879a470c55286bb1f8a0c4453040d583761a9c04180230a16071c13782390d721aec359928f05420cac0ac860f0cae118429080d484df07c40e381bb0106008c11c86b90d765214188928f013e0564201850b0d4e00149198c2d0f461e9c8a392b9183503561bc8a691462273c556835f06c609bc105864301aa1b92201c41100560f1497285350ac23f6a11cc1f103761a9c0418239013e0b9e0028c00847301441e283cd154907c60028de8838f071c04180bb013631c20e3c1bb0a16104404194450146027c5fd41bb804606ec70441c3a90632c20ddc0230106142c202809b095902ee0518083837638140dd808300460b9c0e386a703e2070c092935d1bba0d7c05d8125251e07f40a48a8d1efe063435141c38d4e070c1048b130806004c41241c3804608e46ee835f085a4a3c0e18a8c885b28d47e28a2c8473008c11c831b8a0e380a173c1bb038e07c4173831b19c608449ae8ddd06be31e41d7c1e90aad0d2e35c928f25710c6e17381f10376338c18d8ddd18f20cde1a58e02863731e4214831b1a690b9e0dd8dea83e3020c0dd8dcc838f0ccc0ddc0830046071c0dd80a51c2e37446738def1736301a0ddc1c70046142c21686a703e24d7417381bb19ba0d7c290837883774d740528125080a142c1088337084e1e8c3cd8f831d8643c48378135075e0d7c1218be303ce06ea1d7c0a5024a2f940fe81ba866f481c7ce42e78106336c04181c705ce02945fd802b078a175c1d742e78106071c0f880a5024a10b4353850b07fa008c607825b1a7e07f419b8f7f047b063c76741f1885a1a9c28581c70106008c0f882e704721a9c202850b07fa001421387a30f4e33ec1af856b0da508e61fe8205047a2b5455c8a23034608e454642e78d4e10142858211047a109c3d1879b0f4e3b0c7ce856f228e0b9a2b7c0a517f908f61fe820502462b5455c8a23146a068c77d8a8d290208f44fb41f1810607c40e34569878a44f20f8cdcf1b9248fc3ce877f03e21742216c1c7004602942028df3181600ac1e285d725c9100e1fe81fd0b1617442df947f0cd23cca0f8c5350859071e0e38c7d010607c40e380231c2e374467382111bde4d746f0840306be155e3ee91e086f32ae47e28a7a866f2ae418892de838f008c04181f1066e0de40e3852d800a31da0e3c4050a16109c3ce86f70a5a337c8f0858b03ce4a040e3452d880a142c213879b1d861e8c3f5879d0dee00141088b071f66079c2bc9281011d0de619b86a70a160fe46e48c7119b600bc1bc9170866f142c6ea8c811be633ac01791710557079c0f492d51bc907c601181f1066e385c20382ab18f90cde0f884050a160cdc628802f25fd0cde04181f10a5a1a9c202850b066e084421387a30f361e9c761906f0a9231ec62e9147085231ca2a4c4050a16490a19bcdcf066e31c2296c023080a142c256d243190107c66f780232476020c2b48df3084e1e6c3ca8ec303e21e72214c1fb0b16406a0f8cfad1b9207c466f90f1230e04d48d28d30810702a40414341891e1efa041c34118f20d040418c7d0a16008c64086a707f20da49fd43418046020c1fc8369068238140118e091bee2b0c92a904c86f3079c56a93fa8683008c04183f906820de40178e1727ca4b5a1bcc3f90786415432f434181560d021b4d4850d660c4483f43419bde1014285944517fd0cce0118e08864b0c4455c40838156) (ReplayFast.packedGroup 6 0x38d45dc8bbb19620d9c0ac8d630946070c0d781e723c2043437d83810e6205fc0c08135038e072435d9485251e51920e4c99d03ae2bac7848a770582031c52641c79502521418881c8835f0fe40118ad5035e37741c081e91425070e0118e3502b2358c1b38bbb1772143c0e181e723c21bec398810d070205fc26f8285133229e40eb84692569043605b912d0219070e1b381af1bba0e040f48a0c835f0fe434b80b702424a042dd81af0c6a41920accf2b275505460ca80410a1e0094031802326ba37741b08151014e070c353809d07f2008c1018ad502b2047c7bf86a314224a0c4ce4159804613bc0b3826b038d05460ca8063004a01040ac82ab00464d746ee936f02a10aae0118025008206540ac806326ba37740a886a706c207dc1fc802315aa0d0409f8ce284d70fe456a8957098a4b4a0e3c4ef02ce071c7e289c8838f13bc0b389d082a30d842878cb102a234740508c3b0e1a1bec3988e4882b3010401280630a1e06540118e6b0d4e071c6ee836104d60564681813f06a109ae01280410a1e06540118e6b0d4e071c6ee836106f1071e0118e6b08222e1411a8611263a16242c387c91a9a3cfc05b41958082143c0318523032a0a140208025032a018c291826b004637741b0850f038e029c01181c39876070c04e8d1c84d708e40208025032a37741b080630a46143c01181c70a1e008c74d8cb1091e19fc17a4239804a37aa0e1c13f2552426c0c14195804a01040318523032a008c11c81c30d4e143c1a58ab88387143c0118e9b091e070c24785d7069908e62878e1f1cd60d9c0e3c6a706f1065603185230082143c0128023040206e43538e9b1cd6071c65880a70329071e247850f290506e61bc8ab906a60c4494793df037209aa0cac0231d3630ec87783bb1cfd01060318d75004b018c011808d004a08d402083fd05560d9c19586a70472148c0e38195076e521414b82a307062a320e3c381038d0cae01282ab000a0d9c02082350a16018c046802306562e841db8381247a1e943998e5326ae0b4c6ac42b5856a0a12195c02505560d9c02083fd046a142c03180230a4623e447d828514f608143bc832b247a1e747d68bf3135e273c09c93451ad10cae202850b1ce6123c38b92c685a7047c4cc42ab80c60342109d4850d6619b41df41c7951a07f456a40d5898a16fa020c025046a018c011804107f203441b381f101aa1a9c9ae8381036f0da454640d5a47a1e7437b80050046329c15591e08083018c011852301a248f411c879d0d4e1bdc7d680411ef64d1465b40419ef63272012c063011a008c2a480d507f2071c012804101a2084c35381b716960eda109c21301a21014285808d00462ddc1db8336842703441fc802306560e2c35381b79b8e0e043938a8d0d721aeca428311052216e488082ec808300146434025804a0274031854901aa071c01280d10142020402082d32842323c01186a702b302840ac4041880a142c0468023263a4c9c2c485870a6a15642118acd0d4e1f2479f80b7179100960e380d507f21014031808d0046084c053820315aa06dc35380d1004a01041b08341151a04e409f8f47128a270408f80e517a5010628586a7157201045ec83c501ca2a9423d89448083142c09f8041224e2b72012c0a7065a4c9c1db80250a6a2b94972426f9da211620dbc0a7080a142c6be84270f3a1e6c3d2877f1d861ccc0db826f06c20f7c7248be084df33fc9548c1e836f080c1968129004a06da109c1c701aa1524031802304264d7406881f704dd0bb61b082ec8473142c11c426f87f21a9c285802315aa101421387a30f4e09bc6298361284e1b4a137c6a7027e01041a0836115f9084e202850b18de316c21391cf027e1e743d280010efe1ccc10981831925084e1c38201263a06dc2bc812104dd071e06a85490a16018c046802304261a9c1ac8c851b022dac1d281c7076e0e043938a8d0d7647a44e59343027234fa1dbc195025208148968bb6874b36040118cef027e0e2c1c08727050a272c8f48340871704a41028365a64a02ca1acc02300c6152410983592842027464a43598046018c2a480d504261a9c1fc808d06b2029c1018ad501a20d941c58361068204d494984e8871733e460c813f01ca274c4a28a1127a10d96101819502522edc2c48587000a2e0479f43598d4e142c62a8c69027e4d74646836106f20d461a08fc523d2272a1a0c9d307162a3219bc7270132305c0728fe286573634202850b19ee04fc8938c1703fa00cc8408dc7027e4d3c6a28183092e0e92169c08107f2008c21193e50ab10ad61fc861484df40bc6324213800a398206ac5490a16018c011852301aa071c13780d1050a0b8c15a86a715720de435c86bb1f8a1acc1888212856b38e41958c8a850b0e043938a7a84df142c068826f013a03440408cb70e2a108a0e3c50b038e32146c08e2507fa1a9c55c837915aa081439341c78a16071ca09826f8d4e08e655c83790d721aec7e286b306220d84109c35906a229a432b93df0472273a0e3cd9f18d21a9c1fe820315aa2ae206ac50b038e03541094239827205cc169800512861d8423784770f6a2ab43eb8aa88427101428582131c72322c67b8d8d239e04fc01d8427182e1e9413787332672371a109cd7d0a160a140538203080a08e41094285880a142c213879b1d86)) (q (ReplayFast.packedGroup 6 0xd2c72c404b80961bf2087c0432262043a1a9c59123ca34a21a8c005194d0d3668e8d6310223a821a5ce1f1542340a1a0ccf1028e350219ecb8700e904e609c90a321c90cde6e6832d800a372a195c3c122cd0c9e7c68f48864b4d948f0404b8fd6012a18dc8110dea4baa17ac2110a510bb6078852102363b3c9d48f4123f2179a0a5c14b1a150ad67ce912524650aae73480051cbd0a167c98dda84d710149a940898e060222134c00519290806100854284c714ec19e42519c1608e60028dfc8463382c0028e00843300146fc42038fd2482c21983b50841080640184dd21e1075e09f933a83a7010c86841cf891e142490a41c9804e48620e3c1ed18f1070e21d920f20750706203941c83731fd46aa418b839a49847e3411d8106381206ac4092485020e0028dfa809715ec1088415227e116c2b285ca8083010401280230316012c04186a701aa0c447d881d5042e27da06ac023017600941fa80d50d6619b45bc40838096008c0c58041004a2ee45dd8e350106143c6da8fb1088e30ec596811d039a07546ee831113ee0d7c0d7c6c313ba08644f94083804638d401280830d2e37741af8a7b1f6230ec78181cd13d5062e02083330d4e062c2878d75009602ac0518041004a338c60192a11d7e34d20c5c0230175035656486cd0d922a3406a8ac68097012c353804100460c6c05d411d87ea487498d404b8666010608e80250316010402585b709fe066428e404b806e26c423887e88083062c0208025035e062c011811d062206e40c5811d0cea1484202850b0046490c02541b98d4e0d8a0c5c0230a16001405d86a71bfd050615f90d909550476011850b02b21a9c05d8041004a0fd40c5811d02820e04291844702923c2456a821300f2271a0a0c025004605241fa81410d721aeca428fc515aa0a7c14885b900f244040e980a5064e08c44ee89f30d9627d208ec025035e00941fa8023261604740a086b91f8a0a7c14884c1013e07448198199136d062e011850b02b21a9c05d8025031600dc41290810a45062e011850b02b21a9c05d8041004a062c0d7c5231f6202d20c5c0230a16056435380bb023a0d2c0a0414988e611e49064083956e02ec04186bd01aa2ad205bc0231bfd010605b80410a16008c0ac86a70176148c0a48311098a27020a4c0250a463ec41fa802302921ae435d94851f8a2b5414885b904064404056942101a20bb46ed4149804a0fd4011811d02923c220acc02302a300146ff414984ba4b4a06ac94b28b2150498d40b781aa1a9c2858023016e052418883628293008c05b802507ea04740a080a3083a084a0a0c1a31e1104762b187ef08fa11cc52b8945018e2aaa05bc1b9064a0974041c083095d012e0a08cb68083142c2cb8aef004a0fd41c8802305c6080456a814900821a9c0dc852309621a5c98e9327088e4cc45648541176e0544555861f1e1207041808a5714de196c34388050ede031c21f8945085611ac5584041829200941fa802304022b54285859715de00140208697263a4c9c08e933125d215047d88447176e02dc09481511e120dbc1ba8251015a2e84832804b25ee26ba0a8c64508d211e4832843100224faa020c149004a0fd4011820115aa148c285820100820dd41288151094a0c0ca3f4151a8b23c6c2a085ba8083142c55c8a7b0d8201020a4c025004603541fa820115aa1a9c285836303710356202850b004602a4256404182823842012c0251c0a056402080630292070c0318159008205240a8851701aa0ad20a4c1510a2e0564020802500c6008c291828517e6052428b83fd050a081447c840703160d9c53d858b0b7e0c5c18191ad2871062e6a18e21031638da0a4c5171cee3aac14281c701320d3c69289291ad503561fe858b03fa03540a4418b89221efa020c0251c0a0564020802500460544053935d1bc20d840d78517000a062c3d28733030203946174159804a05647024195882a43120c4c02b0311056601281590046072470b819518f9072664c8e77005a098a0acc02500c6008c0ac41af800a3a320c4c3c525c9047634b84a50c8a04720accc6d1b7e4c0c6cd411d87f21a5c100931d26621b9a020c02500c6008c03e85230082029c0ac81891cce3a5c61b81af087603944d4811d1bc20d8433f87bc835f029c61b93191abe4e1c85987928313080c05383fd031206bc6f0836114f63d1c4a181c9156e19fc23f8c3e8393287414385770cd23ccc82641af823a26a20c4c203014e0ff40d781c711f206246b38c3f28a202746904189880e0e1c0c487152659071e7558715189106be91d8e771cde353c036849111f6062689d879d031505660318025004636fc6d88db91b3615a45fb404180c601f401281510082399c74b8cad0e1a1bec77381591bc210ec695415984021c3477481ce8083008c01281510082101c0ac81af031232d20d7c02502a2008c020840702b20656017826282b33264a0e8e6e82a3018c012810d81a236c2020ce7719723aac01780710dee1e74134402580c60094020819502a204340ac8381035e070e0fe81b7823e128c9928f7f01661a8c04984e6835f1c9c6ee81fd07f2008c56a93470a1e38d46b18fe921c9056634b9313076e191414b82a30c8e0e0c784410d804a018c020819502a208e4086935d0e4e0e0435383f9004606da086c50f0046) (q (ReplayFast.packedGroup 6 0x37fa06dcf970b86087c06d816c81930324196426383f6507c2fb913684a70fd42c4905909f5032606482e682ab3b0c0aa4215905e490a0b2c3f70211055609f815502c9083609b828c82ab171c8e340c982aa03220e3c1ad03bd05560aa81c7014650820e3c09d244105569278155018a06fe06883c922ad069642f8abc82ab00140548c76819303240aa8005013a31da0aac0c90146055406841a187ee04f4186817d9e16482a064c1f1018a05bc064852c82df3fac7bd40c9815205bc06480d1096606848a6817c819303240b741a1800a344a064c0d101ca144c05c802909223f1c3ce87a51f5a1c3c38f8733283212ec0648f5103020a04790836a82df05bc01480d1105e453407292091a2605f60118d1082df05f40b78d2682fb05f4068410983ea521c157810908d905f68d383f7229a05f40728cfb1ca600ec84e830e82fb144c7e3879d1f5a3d943f3416f800a144c01480e5241232fa0b2c48f2895055675386f704f9054e2548640829f4dec10887e506aa034a0a3c509028d052e0f481eb195d051e09f87492919046e2d485a50a6a0f643c083a6823308242a7852682231fbc1944063810a018a087c1e900ea1bf437d8f771dce4da461082768097012c9624107a60246fa078c0a50a59036608d82df22d2413a06ac2391c0d033e0028e5a818f3b1487840858bf2008c2fb406380c60cb46e68063813e018c04280c5800a3382031c23100c6021405280051f62031a042c0d9010a029463c83331bee46d45504063810a008c1188063019e031405292f1013e001406a8c571a02344c67d84070615035697880d5000a029463b8211000a023c01680730dfa3e0c121835f1bb5035600280a525e2329c7298e6103d2041a067c0a5018a001404f8ce1018a001411880c798ee00140638df8818b021404f8023029638246f58df7273e43b2042c0c51f62029411880cf010a027c0028ca51a22031c74240cf810a381a063c51101a9021605280c7010a0cb2063cdcd010b031c29680c51f620f2c04f80c7046207b40028df919c2102404240c7818a3ec47018231018a19ec0e38c7900ea031c0d0802d0dfa0f647bb83272431031605280cf1ba6033c6e480cf18e22c4406280cf25b2336a067c0c50472033c0f880c4819f033c58880c501bb00141b140cf960203160628dcc818f19ec03a81a10df60f649e040c5814a031406382531a35031e06280cf018e037404f81ed1a06049c290815281bb031406781ed013e098c68140cf84ea3162063cddd03d60314063809f1a05031e58886df1a15031603580c5018e32bc7348e7d070e00bc2078043019e4ebc6b080b90e1a1bd47618ec10db22a8476481a71d4a08247dc859102ca0b3c7a88e98819f32bc734840f1bba033c0f4870d056e1bd4752845f0b2205941ff40cf995e37740f482b3056e0824752841706a5031e0e380cf018a031c64f840f046201ac64b80dd0062147c0788675276e10cc093851f029a0f8c1ee81bf192d03c609380f10222069409a90f526c21c0a06ec387195619ec21d80dd275e3184248859b07b50376655851f01e203746308491042903760aa811902220692067c0c70462031428f80f100a2033c093814f03da4b1401681110dea3e3c0d28ec307b204d40aa90f50b01033e0638231018a4ebc067867b1cca424c73c40cf83da01ac962802d0dfa1bd47c78f771d860f5c2bc85a90a7639946a6810f1cb1031e11880c501e201446ee835f03d619f40a3816f192e00c4067817d18c212c428f84d506d203740cb84c7127e283453a848b018e113c52440dd82e2266449889a9031a0a1c28c895513061f440a1827f01b905f60aa82ec819f0ed4067416f846203146ee835f03d619f428f808100ea1bf437a8f771f063b0c2d482470a7615c472c83390695051e34f8368818b03147034111937e0c544b640cf8a764d8a062c0c501e208c4028816f0a42044406786750cfa377409393b70866053c6308c97195a327c1c38031028e010c3cc90f50b320e6a0a7c6770cfa07b496286fd126226a44b68f830d9a26641218247031a0bfc10682b912aa263c0be82d0819f1484067812718f207b44d489bf12da0c541d6899908a61b1c4e040cf810237740a7802d019e10d20a7cc61195a207c64f40cf9bba0d7c04092c5029e0ebc37e86f5069a08243b68d29059e033a0dfcc9f05360e54876877d20b632c2088c231018a05bc290811082a714ec1924111823626a40a989bf0d9a1afc4cc89c1031a3c7c0884153823606fc6ee815322a227043638999031a0c0c08841bf82360d7c0f5899912da06342ad8111037e15b20b7c0811956399473c8e9703da00bc90f907306b20acc37a8d5d1d360824761859121ea04d40b78ddd0d3e0d7c33e8368818b12c404080f104620a7433d8371263203140cc8185067612fc6a691c1139d0dc61b8811904620dd414e40c5896224c44df8377134610ec06284bf1cce447c64b4377932618c49df43758cf60e141ba89b2853b39a474f940505390dd625881c70a7612fc7339395192d0dc625882311bba1a7c33f835f06d10dbe4df8199156d0da632e89be8563001468640cd892202e48be8f51097a032c0669463056205f63b0871902f90c9e21984b5064d0d8ea548c5685530ddc1b882a8867714ec19d43599cf20adc68b434b9cd6) (ReplayFast.packedGroup 6 0x67c2048203011e0852101c005281e013a0e0cfb1009d00060278fb1000106266e581eb1bb500060028df9000a00046ff415583da0622000c005080e013c00080a100c620bc921815482e7013c031821482ab0004027809918ed02c620c8262800308640a881730001023e055804e800302c40e080c502aa034420380050002023c957400181a2101c00292670f363b0c3d18f830f3a1c3c7d68155105e013c2968dcb1bb6084476d835d1ffa0004003824308660bda0aac82f01a2101c0aa8005283a013c62b9233069e1e742f48cbe82ab0344203815501a20014494804f069e34ca0e0c19f038203420cfc005009e029c63b4155800a05549338929052a1e6c0008ec323be08242928d3282ab00142cb8aef009e0e4458187df12521e6c62f8155194612a4a1d82bf0282067c129868d05b619cc27a875c816302c4100c0d102e7013c065c0ab00c502c61008005016238b46898e91081224a47c98d591ca62fcc9588ca6816300141008513009e02c47158d11246608443ce87a30f361bdc3878f831d8643c476d80390002001c0388ca507963ff421980cb01be05cc7ca81c5048902c600280b119c209245f982028493144c91984071012001469940b182e202c4100c201009e0014689946d014e329a100c2010437029c0274203880e144c213879d1eca3eb400287e71bb508062038513248614b20dcc23705b214fc0d592dd0641062603a86f70f3a144c21383d107a606220c5c39f0c6a00520c4c04f006a467403a404f809e0b9a064cec30401017e41380b280a70b5c7dc404f80be013c002805303123e64670405380a6017c0278005019208d40e683c9031207b43508ef920960f442008405041200e404b8135016a056c82381b8831314b4029c18900a6017c02784890405014e00284d70792062c01b805f009e0014064859724e2014c21287a31f06086c6ed418b80be013c244818b0407001404d8ce08317001426b8005031637e20ddc0291fe601720c5c05f0792062c02740cf8b2208b41d88746819300146008239019e032402f804f046a062401b80050b1607f4a30871b269e026c0688dfb289234ca067c023000a37fc1e4805f009e03240118235019e17dc9ae40cf80be013c0028c77080e001411a808f2985032600280231bfe06ec00280c91bf2017c0278005040633840678dfa8407073404d80d10792101c9309266819306ec0c480051bf2017c027800515de080c0648ce08407101c0028b570832139c04d848d21ee20bc10141bb8376001410c8c7700461dec00280271bf6141497f41bb804600146ff805f009e03240028ce100be013c11a81d5039a062405a8419283e12a40118aef00be013c11a815b0a3e4e0c13181310bee258a0c4c05f03e1033e28282b481930f240e680290e01017e064840926a6017c06740c98192095411a80e117aa017e015805f16ce06220dbc3fb08d90626064805f046a0384062416f83ce4de20acc35d075d031e3868137018d033e60480c985ce056413b805f0376033c0b782350166101c0c48535078a00ac8648433049245243d287330a6a03441fc8005046a162c25b81fd04fe06dc7d3835b00261d9407280c884ef017c0dd80cf02de034400283c50046329c2039149173606243d28c570a6a1ccc13b8763191d09de002835d096e0394651850d030105be2968023000a37fc01583c5080e45240c490c90f3a14d4219877f049205ba067c277000a033c6fc427784ee026c1408005078a008c689827d1d0d0a0602f82770136001401583c5080e2e6c864843b1a1909de0dd800500560f140118ca704ee328213fc58b0ed105be09283f90b1607f483b816f244909f6802903a84ef101c1b941bb80be0014015802304ee06ec5b38d1284ef017c002802b078a008c13b827d03d209fc7298763096e14d43bd92e484ff079c11a8407031214d42c5825884fb008c13e877b12c909f625b8277800a0f1401181bb0fee3a1a12ac05f05cd08f682482550661069638686fb1dce408497684bc82df3dfc0098fa7047a44d202fc00500be372a067c3c50365017e02f809d00be05bc02780cf004612dc1d980050ef60d6c8fe879d0dee1c3429640cf800a013c0678dfc80bf017c06241078b160efa02fc04f020e02a406880e500bd041e02783c50a5a466c0028023020e4c0c6894107878a041a0b7c1a5013a06940b7827704fa02a402783c500560e440118a07072e3c143cf93731f8e336213ec27d04ef05bc0278ce500464dc4707416f843206940278277078a05bc0548b2719ad09f6a4d804e84ef013ca4d8218834b013c1e2852d0fee08620b7c4072451033e843852c819304a43938180809f0cb402782e6810747449e2404f8192020c0d2816f009e033a0dfc3fb07da0fac28d858d1e7e0b22027c3fb0b220abc1f6811f024a0344002804f1cb905be0b781bf015203440028037013a07d42c8934f09d6115c68742758a9a1a6a0dfc005013a34320d2c083013a020c06481f1037e02a40d2421f896634ca0d2c0d1000a33840029299076a111c01d929f034a3a3428d82c9096635620dfc2b102df02a40df416d823e0c143514083800a37a4064816d0a5a05bc051821f0fa6034475386f70f3a48f4041421f800a028c0688ea70dee1e741e493991d1105be296816f018905b6002852d249e))))) (q (q (q (ReplayFast.packedGroup 6 0x8620d4c1550a3e105c24e92272721051602891c3082e00ec9c88ec31d8206a424e851b028a3e8426b821917ce06fc12941a987da0a520a2c05123860c7a0a1c3bb20761df43c4918508a2103c30587870de600ac01d806b070e09c4761843b09aa43d4764824b2362038c8cc8145028606c407480b90afa1d4c0d486e2855b07c41c282ad0405038e87a8ec92112038c8d8445b88b650bc006445b801a51dc006845b066d11b61e3860488b704740a880a900560f1c302815887db402c92b40cd819a4e32080c0b9026e0402156c51f07f60494156849b07d900360b9800d03010b4e1c0869f13350036169800c889b424c26b42d38102466c9e19404823304cc1c08998801b116c08c82d301aa018c0ac821b00c600341cf81550d020cdc0f5844c801b010c20780310b2207e45f9800d08d750dc13e400d8086103c13480b9026e448c0068703034e1c7c85881e281ff02e407f444d8d3e0e04393844c85a70464031815907f61d2c39e8063010202141c0872705a60e3c0b389ca8233018c1c88369006208640218fbb0a760e5c3be85911d861e2484b8ec909a6046418140fd871e03f2230c1eb066d116e053815087db0fec1f644599d7e092222bc67d0d020c2a227c53b030110fe207838900d61d542bc905a886b1a040f783c51f1e1bec1ec8ee71ca110c60318188885b018c17a441d83de1072215c02d0172280480386d888534ed4213c67b0b41109616b866082071944081915088471c4484c425d9442097453f4421804e4242208c2690822080a20ed2cb073d015e2d3805728290d1e1a3927e81931e5c06443db841204d41ed40db81b64942208c02d2121102609a82cf22050bb603182ec880f07ac58c40c9882a032211ec1f70479033e20c80ce837f50d40df40e78a1e039a06cc59501b1010626a8040880b06ac83843e795c60f9a201c43b0aa104f609e869888030c44359866d09910f7e91b839e87b7505c1f7868887af154c3c74233858208ca1e6cec909ad0f267ce817281fb03f408643c583de01ca1e1c02b078e201a1dbc35109660a020a5c27d096605ca083c4a9020d001600284f8800300040a5434180020d0210bc001042d08be000822e8767000498c43b180023a921d7c00115cd0eb60008b2a874b00045d6439f800237721cdc00116090e560008cb087230004657438d80022eba1c5c001172d0e160008b9486f300046da437780022ee21bac00117250dce0008bbc86e300045e0436b80022f3a1b4c00118d50d8e0008c6086b70004659435980022eea1aac00117610d4e0008b4286a3000461c434d800239f21a5c0011d3d0cee0008db28673000471943338002387a198c0011c690cb60008e2e865300045b7432780022db2192c00116e10c560008caa861f000474c430d80022ea2185c0011d390c160008e968607000465642f780023a8a17ac001186d0bb60008c2285cf000472c42db8002399216cc0011ccd0b460008e6c857f00046cb42b9800239aa15bc0011d410ad60008c3a8567000474d42b180023aa2157c0011c610a760008d84853700046db4295800236ba143c0011a990a160008cc0850300046b0427f8002358a13ec0011a6909de0008b2884d700046af42698002357212cc0011ac909560008be884a700046a9424980023502122c0011cfd09060008e7a84730004615421b800237da10cc001193d080e0008e788403000471341f180022e620e0c0011d0106de0008c348367000461e419f80022fd20c4c001182106060008dea82e700046014159800235d20aac0011c0505460008c7881e3000470440dd80022d62068c00116b9031e0008c96818b000464440b780022c22027c00119c5001633284f6800302dc068804f000202642964001800a338405b80c5018e08040028409000205546f440c582e614b40788211009e00cc0638201000a10240628df90a2624a49338d330f461e6c3d282f11f063b0c3998ddb1db60d7401c82450302071406f80dd00cd03c60a8832c818f06240b9815104020014062832d0422031c0ac80f0831305cc29683c302a21024062858b03fa0e3412c415182a202de00280b70189055601782951bf105460b99303033d03c66ed824d1a6503469818172818b08e4062943302e50316062817304d652a431d804e818b0344062817304320f0c0278063036503761da8b2681a3086c06840c5893a031420b81b70a590346078804f01420372062c0c5033e05540a8804f006649c40b980e1000a127406881890a360cb46708211000a101c1fd8ddb16a60d74120927526f204dc33a8d33023e133a0b9c00103e105560cf800106a200146438c9501c20bd462b40f1800209a2062c0f1009d02368048d2f290d00060008023000a02346fe408f80c635b2046c04f011a023c03180d104920554101408d809e14b404c800519c2013c04780c5000a00040118fb11d0a0234652840902e5023606280010046013c047806301a200145cf808d07ee0f2c7d88ffd0fd23a14219863508861e847ef8e8b07ca24a46ab40c584a603140028409038209540aa8df884ab001404781731c51094e129852d04aa0314494800517e634ca12ac04f000a00d49388df884a70314002840904060a14124c005011e372a10ac59109d637e2062c04f011e018c068408f811e013c05080c4811f) (ReplayFast.packedGroup 6 0x17c13e8063023a02e48ed8bb5047102ae00188270019023601b8521088e04948fd8fc3225e133404281028117000c02b803f06c60c0c0318ebf06d5017e13483051d7e06da01fc03f010201bc001805f00c602ba02fc03f0006008c02f84170a3e12a4055808b06a20d3401683c10f6d022e006805f082e000c28f918308a200fc950808b02aa10747d586f50f124ebc1cf8f8b07a60cac10d408b800602ac0b9405f80460354006803f00064a84016815525960e7c1e286fb1dce08c4a4e811c807f008c06a800300ae018c01f800d2542008c0408151010a08c433d805f0d3e075410b89f480af000c0548150807f003400192a102a9000e01f806f0006072a01fc03f02b1014e10f8238807f020400180b30436015c00683cb00a6022c021840f011a00fca1b8276811b50dc1d6403f8046103c021800d01be48342258443086600fc1fb83eb0fd2000c20b90271fbe14ac29783bf0a4e1234104808c81bf50dc140408d8086103c04387031f5a02340fc917f073d02360f182cf020a09f2045c043081e015c029943706c5015e0a8803f0ffa0032029c003007e105c0068053052a0a747d8851b093a135c0cf8029008d014e02b805301e5015e01f800d0b22117c27583f70629014e01f8417001a3ec41018315074a0c341fb8ffd0ffa110c22582691fbe050a001c15900a600fc02b808b073e02340758053007e015c045839f000602360068023011a00340f780750dea08540068ec301be105c7af826904aa146c24e928881bf3ec41cc8202811700fc02980570116037c075c20d04a5037e029803f00ae022c001c00304f90236140830f1f620d44210834c811703ac04580df04a61ca41e8808c81d7003411a827b082e04d409b83ad04d20fcc28d849d088e4af427c869508ba51aa06fc40f202a05ca045c00d1f62104202bc05300de0204056803f25960e7c029808b096201bc0118057069a07bc03a86fd0df61db439881c127ea102499c4057801a0f2c01f92cb073e014c045806f0046015c128867f01bd015e258806f03de1a0403a833d0dfa1bec09a876d1dce440c16782f902ee015a046d0150471022e029803f011602340db803b2086080c1e081b6811b03ac006408b80a6003401f92cb073e01bc0118fb104060c3c0f78075067a1bf409a876d22060c2c16793f480a7003401f841700a60da426b8389081e010c0848d2701160a54053808d033e07fc01485911f5d022e1fb83eb006e008c223875123f5014e029811b011605120b2c54702f9022e00680a7004600fc1db819d0866105c00681b1076a11c4232816702ca00ec259925704a61bbc3768389081e022c7d69199091a16720d8c00d0fd214d400681650966094c1e08166833b003401183b7241a482c1da853502cf059492b90c70dde3eb47b281bf04b1059612a89230471051608d805306c604dc011839122fa3b043dd941906b5046e01f811b001a04261fb84170211046e08d80810159046e05380230722014c01f800d06b619ec10c83cb2596037e2588133073e1a7c0e18361026a266c8818eed067e32a48ff85e680a7003402980df01e70034079831504d212cc0db40f3804600fc00683f3088e4af407991af24160fac72b40f386d60d8c10c83c1218d037e7d880a70629014e006803f00a6105c06f81650629037e01f84a90046105c00680810a36075c1b582190782022a029c02307963ec418a83f70b260f9201fc159023a037c01f813f08260db480a8043047100fe0ac800d1f62037c01f80fd00a609ac146830480a701bc0408167025a03f402985090a462542029d0a904d100fe0a280df001a00fc7bd86fb1dce1bf47bb802306960f2c01a8053073e07bc340811a80a73dec37a8ec304823b2410490f5026a0e341aa800d079603cc225842507c241147b9852f00a503ce1e5803507460f84212403f804600fc0ce834c807f067480f8509091e04fc209838b06ea00b47bd836d087a10dc90c86f5001200fc33c879501e61ab42be826e828b0034080cfb102a9037e0d880df02b20554242811c81bf06c4011800d0102037c1b5819f06a20bd40db82390c3a0e7c31591db04a9037e0d8800d01be3ff421981450202135c0868d2723b60a52080c1d307660404868800700863f3c12941018482040413541d384060c1440f8268828b029c0068ffd02b210cc011814506960d340e9830e828b10cc5f9839f02aa051408e40df8432010c18181b1062a0da400683cb24a6434484e84510866037c2918482836300347d880230102054494c81d7076a07d407e81b11d2a1c147b3824b04e209d675f810c84e312cc006424ba4ae349a0fac23904aa207c17a41d7888e3ec47de862b22da18bc13a41c38b5643d20dfc71d07b2109a0d8c081081e0b720d4c461073d02362c8822303ea02320a2c1d721a2010c100402b805611b2006c0230019050e40c8100808f0f04023408ba94e495a006c18101aa0034a17800d08b6051402891c30116147c0a1821928ee02a41004143a1c2105c0a1408ba0761df43c490e100560e1c01d806b09ae4614a3b8451053a022c69380b90f661b649e3839e811710ec81d87851eee1e0c773853b03521df47618417095213e414d81350cf6109c04585a9038615e410481e724620e7a0d4c503053619ec214414580a2470c0a281a9055a)) (q (ReplayFast.packedGroup 6 0x2a4118804b06664a84196404b801202a4031806b0006037c15981b70af6012a06fd2a10301036e0f580c980d64424064873e8157523410880aa817b435c10140ab8e0e1f2c38487eb082a1a9c287813f28023eca035c0bd0016000c0a880f101aa086c055815900d6029c86b817280d702ac0ac800300160544040800902aa086c02183890a361a3c1cf80f100d60cdc76d87030e0a1c7c06d811f04fa05ec05c80ff02e60b3c7d881fd0b16078c0c081a700621b7206dc51b0d1e0e7c0ac833706ba0fec0a68381133216cc1b240ab8006002c0a8800902aa03c405480a529320cdc0558172817b0024005800302a203c406a811d02aa02f405480a5066e05cc75f827d254202aa05ec11d000603c400581510102056409f80bd066e523438187070e3e1cc40ac90e504fa05dc1cf8183046102f608e8159027e000c078800902aa002c0a88081014e05cc95482310e0e143c12d873104fa060c06d839e815700a41e193a11bd1022627990e31f21021e2bd840c80b7129c33583be80971a9c084401f8af63eca004c0e3001202a400f403f814e0bd200fc009014e05cc085808c80130cdc01f859700b600241cf808d02b2051c00f811c807f00241cf805b066e00fc3ed8ec300963b0c0468211029e0f3201fc08d00064dec01f8147003e0d2a02dc05b01aa018c043803b02e5021e0468087042202ac044827c8157021c1fe8063010207f422a8105023a023476d8703082a01ac24783930301021e02d8063011a1054035808108620ce406f803b07fa0abc2478459022e02f4043870303fa11541c9833280b7018c004839f011a105404085970af61a04091843101be00ec15780ab022e0594761949300b5059615786810fb61eec9d3833326da115202dc3250c22023420a84b100d63b0c85a8087070e2124104805b02ca0cca091c063011a4dec3ed8ec3079102ae124834120520e2410040098012023419b821101562fcc0918d27003e4684086412397e6002404683370422048c14080df23420d2a091c12317e60cdc1fe820509fe037c0be83b3011a1054035842d05b23e741c9870282fb023410891a104f902ae5f980aa82ef0d3c05940ab8012007c0b8808d066e03f487887031f5a1c7c004801f02e203f41d9800301023f64140826b075a12149a2937f050e0f2c0558ffc80130cdc0048bf304fa0234108808981be468408e400980122fcc13e4009811a15ec19b8211082a05640448009286d051686b83ae82873fb40e3861682834e7c0c0411b814e0cda00fc0d5011a007c06f810b8206056200fc0df01c6023408d84b10102007c09781fd07fa3df499280130215007e06f815901c6162c046811b073e07f45748003010205cc053833701a2086c108835d00862a843848f83003e060425581410516495416f855303c607840d592dd14b6291c17582428237038c5f98143028a046c0218253092204dc7ec87230e0e43c41008167814e08e208dcbf30235051606f81588287037c0ac80e317e600ec08dc41508d5042e11e80b2811304dc2af808881f30de415a84b304fd014e02984d6819b3eec81d87831dce1c4c3be8ec1006210ec3d980cc81bf022c07180a901be023419b82650aa6086a06fc00301e2037c071c00b02a1037e20a803b02e2135406f810b01520804193832907121aac1e080290f221bcc385811b01f2038a08dc72b0491042e054833881bf3e74382878d01bd042601d82110b99041608b8f7f102903ce2aa90648017000c078800b1ef61bd43c494af0435002e0058180815b3ec40b9400b8016010c10d400b811a1054056800b01e600b40ac817301a2041413e8071211a1bd409a8ec3010e08241f34105805a423a056c0f300de020402880ac8017002c06a404b80060ec41088ec91bf9002e00180f1020a012c0798159021215ec7bd800b0dea09f410d8ec31d920f6c87a4109805a0f7a025c04b066d0416079815502b2000c0788fb102e6040e86b821a81e7000c078808b043603ae30c86aa81bf1aac10d400d801a0ae2062c02301e1016e2ff860d05be016a057c57b24d102ae59281fb0b16110c05580af204e436429981ad068d02be0fd858b08961a3411b81b903562c5c14440ab83f6162c1fa929d0a7e042a046c00301e1007e97183b9003d022e065817281070ec4a10834c80bf0da41c881570729015e1bc942109ad011e08682b728b6090201fc37926f60cea001c02301aa011c02f839f03de00fc03780570006032c011806b010204c403a86f502aa09f4340849102e600ec05782230d3e2124215405f8006032c02b8047007e00b40aa805f03ce07b40b9833704fa086c2c88223007602e424883890e41017e001804700ae0554065803f04fa12440378081015e017c1678a0080bf07cca434057801a51c4023803f00ae0e7c13e831b0239015e01f8047001a3ec4037800301024f2c09386951f9602bc04183af075a3afc1aa4047801a000c02f808b2932015c1fb83eb082e018c0118047042e0754046839f03521a04055816512cd02ae27f81a113ad0236055808a808f000c28f841700c60cb40db802904060f0402386f107de1bb4042905a8117000c02f805700c600fc0068363018a0dac10c81cd0782164427583150922022c37680292361022e20b8085087d017e02b808b0006018c01f800d011a) (ReplayFast.packedGroup 6 0x8c58881811f6201ac0aa4073a13244a40ba828c80d73ea40f68173005e3dec37e8f830df21c44031802d086601ac84c825880d705cc01d8023162206041e58035005e10cc0248179041e0962031c06302e600bc01d8023162206042198fb11ef61bec773815520460472031c173288e00ea030c181049a2c42027c02f086600c41cf818116221dcc810403182e600c401d80a1066e00bc219804302a207a4223818102823d52018c02f086600ec05082e302e2034406e833702aa0d7404c813302a207a403a81cf0dfa04747c1841900c200d41e58443006225a410387ad095500c620c8049014200c403382bb009e3d4a018c419038a0b0c11f803106f5018601d80a1066e05440f4815503024e7c95940318412013a001c03b000602640314003830210ec001815100174adc08e40038302000c005803100c1018e0b990e903010186070815701a900c620c8106801703c40c0802300762c4403040038302002c01d800300c610ec0018b1100460264018839480c705cc99f8f0c8007000c13f8023162205cc86f82528017002c13e4061a1d205ca005c18100c205cc01d8099019a17140b9800b086600c601884910e1a1ca48c986f902ea108a030c181078e3c32029c5090271013e0b180968097012c168403f8b222bfa001c003050900be01f803b0016008c58881808017010c017800b0076028403181330086013c01d80a1007e031c58884b700a5013e030800b008600ec0508063005e04ac1cf804f007e01240f4802d00e61bf47c1806b096e1ffc58882ab0412034a035c03b014200fc0c08b11009608c2030c03b0142018c01f82bf162212dc025829a801700bc01f803b00c201ac0c08b110e1a1bd47608077024200ec25b800b023901ae01f818102aa00ec0508061005e010c0318b1102b21c3437d8ee7268a00ec0508063025a162c0fd8153023901860218150805f010c017815080a7012c1ad402f81e2013c030839f03d2014c017803b0142018c03986f51d821bf43d38b110102055403581588103056429c90750ae21fda035c3f9096e0474872827d0946134433a80e70461018601f818101020554035803b1622018429280911e9901860308252810300ec58880a1010a4d72035c03b0142018c0298b1100d605541fc869709a2123438686f51d821a5c7a282cf03f60a943b14077807602840318b3c80d72cf438686f50df21bec76087111dce100a029c03f0301013e01d80a1066d012e04280248087026401d403f9ffa00ec01a80a100863d241e5853527d6054419b80d503da00fa021c151079600ec0508337004603540f68101006a0e9c29a806302b201d437e8f770b460f641e986f50f2a043c1cf8357026a16449af822d287a010c025827d02be0b5c08e8d1f27da1424270854501ea11440c38486809704d41464043807601240ae828d04f900fe06a807701e100ee001804e8067086c0118171284203c2015c157048900460868157056d003600c90fe8017439413e400988760b42001c00901c6000c006800b093a146c1cf81291a920602001c00d0016000c11a801100565264176402b80220034046800300d6165c040802b1f62075c02985fb033d00ae001806b057e17ec173401180060234203806a801b086c001806b008643e4046800d073e01ac00181eb1ddd0036001806b011a002c28d83fb0252053455086750e0605cc7b2816f27dd002e006811c8007000c008800d055d000e0048003088e0044071800d05b202a4086800b007d000e07180a70022002407183fb00061054006802b0a42043417a80331d2a04d40b6838e80670044001800d0e0a1e34355824080570044071800300120034164802b091a0bd413580a9021a03f47f281948057038c00482c900220fec00684cb22c604a46f080110006003408682f5005609aa008c0110086038c004800300d6165c040803300760604a4c8fb103ae052c0ac403b80620ee49dc403381c6002403585351f7a113a015c0b901ca065401587030e1e1c7c0c982e501fd00ae09b83cf03290046100801101c6002403585970102135c01582e71f62075c029402b81c6002c0b3401180760802005c06b1d623f4c87340038006002c1ca80030662003400182b7001201ac00185970102091400882b929323ec40eb80f8802301ac00183b9006214ec1cb87870de6029c15a925701520de2006c00d001300240aa400d80d600340718011000600ac01980a506f215ec39e804b269e029c0f3808f045e0322052c0e3005600cc938800301e20e7c071802b023601ac1ae80da805705cc015801102b1012e1c3841309aa03f48148d26805700ac006c0110102012c006805101650036025801101c61354052800d057e0ccc05582d08097004407184d500960c64052c06b0b2e02047d881d703e9012e01480e3002213540258605076a4a640c0404b80d6165c04082bf03ae09d4693401181c6004402580a900d6000c19882310af61a9c2068200809702940548188802305f407180030076004411880f100c601ac2bd86a7021205ca01dc0a901c50046025827900d6104c2cb800908620cb46eb803b07f6148489a92df0882112433a80d900223dd484f93a880234d3c008944f173903660358003066215ec004832d064a1c0c3848f650fd6169400f81e7041203640a1404b8012))) (q (q (ReplayFast.packedGroup 6 0x196032817281ff0f2c0b940ef81de05ca01ac03502e5010e0218172809301240b9406980d2011a00ac06b0029001603580048003000402340fda54a011a07cc09b0bc903d60358500803b026c00e40998952026202dc06b00b5018e026806281e3073402340678092019a076c00b0675038e07180d4811b03040c0406181820aaa00bc1cd002d014e030840a80230044029403b80220232006c00d0075026604c803a81d30a9c01d409d813a00ea025c0110095039e00882d281c700440d440e180223cea06fc0110231036e008822e81b30b5401d40d380222102068c26d0075033e68c803a819b004443f40cb80221de2063c0110a4d031688a803a818700ec0088b38818300ec00880e080f701ec01d40bf9f3e00ea05dc76b007502e60088f68816b490401d40b3a06a00ea058c7ab007502ae3fd803a814f00447ac40a380223d6a050c0110169025e04b803a8137106c01d40858022021204ac22d0075024e0088380812300441c1408380220df203fc011040d01c6114803a80bf00440e84049809200ea02bc01103a9011e0088336807f026c01d403982be00ea019c091007500c6049803a8057025401d4027802217c200ed25f0075005e1eb86aa80270044149829f0705004601d80a302b2004c008827c802700ac062803b002e02840b9802700e21bd4760801d21ca004c08e401d802e01bc00e803b002e028488d8172805700ec00b85c500de055c019401d807600ac02b40138046035401d8013014205cc00b942f28e20602009c01326be00ea009c03b002608d430882250832005c0378011014205cc05c942f030216441338261080a077ca4393d300fe058400e80190a6206b41a480cf0bd6409c27884ed212a13f40a1865309020e74096895e802700ec20c8012802f00c40a84013807608940088ef31f9214c401f40118062054401d8013006200441cf80a102e6009c00b80230162060406080710df61cc401c813502be50bc1288183069500e601d8017004602c40188013030203040508173044a3acc01c91c32085005e01d80a3007602840b980130302015ca0d821a802700ec051803b002e128c1f987d50062015c009808302ae03c2009c03b002e128c1f987d5018e02ac1108011046a184425b9403262e07dc2c5804700260b7c80c814305c211144d893eb08ce13240b58040802f00ec05f803b002200c402f850300fa09b40af910321c61d1c00b81331dd9017e01d803100220e7c050817301aa017c18580a706b5017e008803101aa1a7c0a8803b00220e7c05081730062017c1b08457004e07bc1e286fd0df61db439893f502fe0b3c09a91030a46097202fc369014e0a52008d2cb006200ec0588011262a017a008d2cb007650b401d806f0022028c98a80b2802300ec7f3803b014600ec03780a102e6148c03e80cb0bde030c00880bb091e1a9c1d8867b0391032e98a803a818f00ec06382b0818700ec14d80c3056103269ef80c90d9a1b2454440c995161b3c56240ab815600ea063d421038102ce059830e8187055c128402b807600ac0414011807600441a540c186d2113419d40338066020a05fc03302b102e601180d4816700ec14a8157056502c6051803a815707c4a1083588107020c01d40a9a41611d43f440a7804e10d2052c67f0cf6378a04fc4b7007501a603483871f5612641e387f11df21bd437c853d0a6e3d54197820b02763d9c21c8cfd0bfa03a49c7409d87aa0c2487f409982be0302047c62f0751013601d809b009a027c0b980a304360cdc0a88b1501e1013604d80230099023604293bd137d0136051815b0a3e4e0c3a387fb15e6006402683d50456081c17f830701da4f82040c1b30016032c14d406180c21b3436389fc80e708c403585070239018e216806305e901ae20c803a8063027401d401b804603c401d80990006026c00d8031033d006e01d809b00760274014810300e5000e01d83fd0006027401b839f040a026c04c8a0505e2008c0b9801b241601ac2c485870052014c4c3902680a707c419293a106b1006e0b981590036008c1ac827f05660ddc02980b1056d006e10b827d130e006c1f48419012a152c0408443074600a407283b500ba1bbc38f90e521aa090200dc217011e0204303801b08660232047c609088602361d180e5076a0174377871f21ca008c86b82630481006e00d80e505f602e412083c10375020686c814503e1006e20c801a8007000c1cf803b01320274094818103aa085c99f81e480ef27dc4f986bd13e901ce14e93a109ad01ae04285bc80070ff401d809b02aa000c0ac4063814200ea030c9e30d7e278202cc35d1fc20162027c631027900be33d851501ae26a418b8ab6801705cc01d809900c605cc018839f009e002c01d84190952057c7d180490ffe0284333802f05ae1d741148227017e04545888d1901ea10bc0c080c303160f2c0ec82cb0be61f1a005c15100620e7c0b9804f00c2055401784330015018601d8fb100c1013e035815502a205cc01d8fb1009d01ae0a8802d00e21be437d87111dce09f40b9802f086601ca031c1730076018c04c815080c705cc017803b00462c440c08fb1086602840318339065a3dec37d8ee721d6375a031c1730076008c5888181005e3ec4219802d1ef61be437d87111dce018c035830f00e60a02035c1730076) (ReplayFast.packedGroup 6 0x277200ec0010036011c1b38295067619ec04289f480230004008804b0126002c023805d00a2006c04684ff07ee0c040558027003a148c03e8fc509490076005806b039a01dc1a280448023012c042800b002200740788076803b00042768522802303c4008401580a2006c1fb808c80230d0c005802902260384162803101260b8c065810301ba01440018bf3011a05a498f83f721b9002e00a800b031a016a005c0150066011c0058185010a08ea005c001003a00540188047011a002c006852300860fdc02c801080170234005804b00a202a4792802a8017005401c800a803b008c0318015009a063c8e6803c802b007400a8f1f015600542b1801c801b018c0238051014200340f680ec802b0134031801d00d61914046802101520fdc3148f250056438c022800b01320a642548014805702542c880c680430134046806b0c8a0144024803501fe02fc1f8806701de0b34067401d80420134034808d0056002c00e8095018500760548f250039002e026808d008e009c036800b06ce0144039807500e200bc1404075800204bc05280e680e7000400580bd056500be0a4802e80e31244005804701ca2f143978fad0e3a0352036c001004e023414a83790676349c26b857b0cf601b42489189137e1f6c09685a10a6a02a2034c04d00c7006c020c051008100ae25480d108d203d2010c021004b0214058402180a60084012802b033200f604280cc80570004023802b073e0d7c4cd867f02a900ae023802b0476009c0fd811080571fbc0ed40258002014c02885230036009c066402180d200841f4802b004a00f4031831306020782034c0010346148a01ec1fb036a4bea012c001058e0e7c0498083014e0b040d1833f237201cc0aa402180420b1c01e8083032e034c031858b03f6021401283f50b7d018e01389a9137e1afc4e04021800219141508299053e01c419f8097003209cc0ee802700420174154839f0582468a02ec05103f2024a02dc2c701c101660318212808b087402d86b4807b0b1c048402989b20ef200fc3030d4e0e5200bd49d0116141c33d80470f861f147bb87eb0f4e107c72783952792007c3538044801b022c000800d00160434050829500ea123c37d8eeb272e3b9c33d8181097203b401a80ff05f90036000808b00f90026000808b0a45001e00083150cf60e42002c04d07ba26640028095016202cc78f800c800b013400283f50462011c1f18007141a036435c8a8d001207b41d886a70695002618193470729001e4cc8231063a0c1c02683e307ba06140cc80cd251e3f5404b400580020ffc012830b06b60b4417b8009091e07ec0d24001800a00041f9808c8003011c034805d000a0004290808d004e005c00384ff03f2015c0e6809301b62772003c0010a42001a00bc0010a4201740288001098a005c00280690462009c04681290292028c7844017800a0004290808d088e027c034805d290a084c35d8311251e271c0f0807900a1000604f8069000a000400b84008003011c0348231000a009c00080290102483407580b701c601fc1cf835f014e2832014c005002f01a411880c1013e017422382d900c20ae405782e68003001404683b5000a01a411880270002011c04f805d01d602dc1cf802901e60d2c12080870aa6176400b4029800a01a4023805d048a0ec401480f1007a03f40f5839500b200fc1bc40f38462011c05b839f06be001403480270d4e029c54640eb800a01a401380ea81bb0a5c1518090819b033425786cd0d8e2b22000c09f00d208c4002800101ba030407582d905721a9c4e040eb808e08c402e80fb00ae0734074c9f713d61b1c0d740dd80d2001401340cd895e2a3435f8a8a800308c402380b7073e0d7c0028069004e0374092800101d203342ae40e9800a01fc50640dd84620014034802700ba023404982bd1e4a02a402840b780ba04a40938050813f12740358005013e0fec7f7808d088e4af485b920a815b0c5c049409f809a001a034c005018206041f9809b0b2203a40428068800f001c02e800506760da407e84d681030014046400780ba02040238171000a0604028803724e20e7c0e680e301ca001a040c005018101a6058806386fe3c7c055405d800a0304056818080ab3eac07880f680a7022c025c00b02b101060058334800b02140024011839a014a002d35d000a05c400d805c800b001429a8041008e006c1cf804b009a018c18181e909320b6429080108097027c020c0410a420562002c00507f24c2a020c01b02a20104008c01b004600141fc80fb088e132498d8abf005a128424f812b0116004406e90d88083011c1cf81e90082008c26a808106e60dc4158806900950016011801b000a02041ad82b101d60702002c04700aa010405b8005073e0d7c348810528b23ce407889dc800b008c1fc800b00c62d041a98005021902de00d802307f20e6c05b8303000b03a424e800508ba03ca082c01b004601543458105057a1acc0268050820b015402080230126013415b80eb0481027e04f810c80ab1a2c011809f0d66148400d805500bb014400540558126036c0868379268e0a6a003c02906ba091c3a087430e1e3d9c02e8055076a001c9068433049d040e1478299012102e605c823282030144050c00b06d1014602880a080bf014402f405780a2015a033c06702e5)) (q (ReplayFast.packedGroup 4 0x2a2c53d8a83000e003c0008047061e035c283834b009a0cea002c00508e6118c00480290042002c5458a8914f200ac1a683ab150e06f4179402b8002011c0e2867b04060eac54381bd0fd22a0c003800f8b3e1f8c9624009800203040308bbf05b50016046802900420024906800f074e0e8401a800500a1003e0008009001649f49458f09001e438c1908323032206640cd8486801f49f4544800f0bbe159c543400f8136483400783a307c606f407c400f801e00d405a8050805329c4010c00b0023015c03240098002002400581c5008e0e7c1af80110262266c33f8315005a07a43f18bda80230004023839f06be00fc00d812f01ce01d433e830e80130004014801100160714023839f0a4600241af803f0332266c33f831503d20082014c00b009a005602b804a802300440148015009500a601480d1018a00441cf804b00a201ec00d825f004e02240648079017100a60008011001600f478f800d00360e7c03e808d05d200dc1fb8257206d004602680111e3e00f2008c39f008e004400e81e9003a022c023835f00160714010c7e31f550076000803f009a0c0c28383148023011c1cf835f0016265453f82e905de0a0c160849480170044042800b003a06640d1803a803b004400580c9032e39c2008c04b01e20044028801d010a) (q (ReplayFast.packedGroup 3 0x24013800f00fa148c006808d03f213fc05684da801f0474000803f02aa005c06a40098012001c0318047010a0734007819912c5003e074800480170b8c001c001009a01ac0028051000602341fb8037027a013c04740098c8e0014188804d1e220a8414c829f052202fc00c805103f202ea003c00900290016002808b00ae002a002c0050026002c161805f00950016002801b001600240204005800e011c002836700162cf4004c0570115001e00580110016001c93e800902a1001e042800b0192140c00380570085001e003836f02010016042800480131fa40464005800a0024010804700160714064927d0fd2) (ReplayFast.packedGroup 2 0x8c4000800500de000c023839f010a0d7c0f480df00aa022a002c001000a000c34f8675008e008c1cf801b062a0404026801d0606007c8a38b23101d000e003805305c6000c04d8005013a025400c809708a60092003c0530002001c002800b008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30864 : (runProg 6 (evenMask 217) (s30864,get4 s30864 0) p30864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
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
  intro h8 h10 h14 h18 h38 h52 h56 h72 h74 h82 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1136,Z5432,Z1136,Z1136⟩,⟨Z1958,(R (R (R Z6797 u18 18) u82 82) u99 99),Z1958,Z1958⟩,⟨(R u121 Z2932 121),(R (R (R (R Z7538 u18 18) u82 82) u99 99) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z300,(R Z4356 u56 56),Z300,Z300⟩,⟨(R Z1329 u18 18),Z5737,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2270 108),(R (R Z6957 u18 18) u82 82),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3178,(R (R (R Z7775 u99 99) u104 104) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R Z640 u14 14),Z4668,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1529,(R Z6066 u99 99),Z1529,Z1529⟩,⟨Z2434,(R Z7128 u99 99),Z2434,Z2434⟩,Z3382⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z5122 u14 14),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R Z1656 u128 128),(R Z6536 u99 99),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u37 Z2714 37),Z7424,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1177 85),Z5492,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6839 u99 99),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2953 57),Z7647,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z385 72),Z4464,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z1388 91),(R Z5783 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R Z7003 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3209,(R Z7810 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z707,Z4732,Z707,Z707⟩,⟨Z1548,(R (R Z6240 u18 18) u82 82),Z1548,Z1548⟩,⟨(R u108 Z2474 108),Z7158,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3445⟩,⟨⟨Z822,(R Z5156 u14 14),Z822,Z822⟩,⟨Z1759,(R Z6596 u99 99),Z1759,Z1759⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7452 u128 128),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4168 u14 14),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5594 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2144 108),Z6871,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7688 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4536,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1424 91),(R Z5863 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R Z7060 u104 104),Z2367,Z2367⟩,Z3268⟩,⟨⟨Z734,Z5020,Z734,Z734⟩,⟨(R u91 Z1584 91),(R Z6318 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,(R Z7335 u104 104),Z2584,Z2584⟩,Z3546⟩,⟨⟨(R u91 Z980 91),(R (R Z5189 u14 14) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u52 Z1828 52),(R (R Z6627 u104 104) u128 128),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2804,(R Z7482 u128 128),Z2804,Z2804⟩,Z3746⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4272,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u72 Z1243 72),(R Z5668 u56 56),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2222 u99 99),(R Z6924 u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z3123 57),(R Z7739 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u10 Z566 10),Z4600,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1496,Z5990,Z1496,Z1496⟩,⟨Z2404,(R (R (R Z7086 u18 18) u82 82) u99 99),Z2404,Z2404⟩,Z3326⟩,⟨⟨Z768,(R Z5083 u14 14),Z768,Z768⟩,⟨Z1622,(R (R Z6380 u18 18) u82 82),Z1622,Z1622⟩,⟨(R u52 Z2649 52),(R Z7374 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3593⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5371,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z6746,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2853,(R (R Z7517 u18 18) u82 82),Z2853,Z2853⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,Z5454,Z1148,Z1148⟩,⟨(R u37 Z1962 37),(R (R Z6803 u18 18) u82 82),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2937 121),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4384,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z5747 u56 56),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2274 108),(R Z6974 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3184,(R (R Z7786 u99 99) u128 128),Z3184,Z3184⟩⟩,⟨⟨Z654,Z4684,Z654,Z654⟩,⟨Z1535,(R Z6072 u104 104),Z1535,Z1535⟩,⟨Z2439,(R Z7136 u128 128),Z2439,Z2439⟩,Z3388⟩,⟨⟨Z809,(R Z5128 u14 14),Z809,Z809⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6552,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2734 101),Z7429,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3642⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4120,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u85 Z1188 85),Z5508,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6847 u128 128),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2974 121),(R Z7654 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z393 72),Z4480,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u91 Z1393 91),(R Z5798 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R (R Z7008 u99 99) u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3231,(R (R Z7817 u104 104) u128 128),Z3231,Z3231⟩⟩,⟨⟨Z717,(R Z4908 u14 14),Z717,Z717⟩,⟨Z1552,(R Z6262 u104 104),Z1552,Z1552⟩,⟨(R u57 Z2499 57),(R Z7298 u99 99),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3463⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R (R Z5174 u14 14) u56 56),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1763,(R Z6606 u104 104),Z1763,Z1763⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7458 u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4183 u14 14),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,(R Z5604 u56 56),Z1229,Z1229⟩,⟨(R u108 Z2155 108),Z6876,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7696 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z4552,(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,⟨(R u91 Z1428 91),(R Z5871 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,Z7071,Z2376,Z2376⟩,Z3276⟩,⟨⟨Z742,(R Z5060 u14 14),Z742,Z742⟩,⟨(R u91 Z1591 91),(R (R Z6354 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2591 u82 82) u116 116),(R Z7344 u99 99),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3563⟩,⟨⟨(R u52 Z999 52),Z5261,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1837 52),Z6715,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2827 u56 56),(R (R Z7502 u18 18) u82 82),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3752⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4288,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u72 Z1247 72),(R Z5689 u56 56),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2255 108),Z6936,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3138 121),(R Z7745 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4616,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1504,Z6006,Z1504,Z1504⟩,⟨Z2414,(R (R Z7092 u18 18) u82 82),Z2414,Z2414⟩,Z3339⟩,⟨⟨Z773,(R Z5091 u14 14),Z773,Z773⟩,⟨Z1627,(R (R Z6396 u18 18) u82 82),Z1627,Z1627⟩,⟨(R u52 Z2656 52),Z7386,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3599⟩,⟨⟨Z1109,Z5381,Z1109,Z1109⟩,⟨(R u101 Z1896 101),(R Z6771 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2857,(R (R (R Z7522 u18 18) u82 82) u99 99),Z2857,Z2857⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3891,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,Z5462,Z1158,Z1158⟩,⟨(R u37 Z1972 37),(R Z6821 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),(R (R Z7555 u18 18) u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4424,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1379 91),Z5751,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),(R Z6984 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3201,(R Z7794 u99 99),Z3201,Z3201⟩⟩,⟨⟨(R Z668 u69 69),Z4700,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1539,Z6110,Z1539,Z1539⟩,⟨Z2449,(R Z7142 u99 99),Z2449,Z2449⟩,Z3415⟩,⟨⟨(R u72 Z814 72),(R Z5135 u14 14),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1712,(R Z6568 u128 128),Z1712,Z1712⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7435 u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3651⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4133 u14 14),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1194,(R Z5568 u56 56),Z1194,Z1194⟩,⟨Z2112,(R Z6853 u99 99),Z2112,Z2112⟩,⟨(R u121 Z2978 121),(R Z7662 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),(R Z4500 u56 56),(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨(R u27 Z1397 27),(R Z5834 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,(R Z7014 u104 104),Z2329,Z2329⟩,Z3257⟩,⟨⟨(R Z722 u74 74),(R (R Z4917 u14 14) u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1559 27),(R (R Z6293 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R (R Z7310 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3472⟩,⟨⟨(R u27 Z941 27),(R Z5178 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,(R Z6612 u104 104),Z1788,Z1788⟩,⟨Z2792,(R Z7463 u104 104),Z2792,Z2792⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4220,Z141,Z141⟩,⟨(R u72 Z1235 72),(R Z5634 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2170,(R (R Z6887 u18 18) u82 82),Z2170,Z2170⟩,⟨(R Z3075 u44 44),(R Z7702 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u27 Z522 27),Z4568,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1469 u21 21),Z5968,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,Z7076,Z2380,Z2380⟩,(R Z3285 u56 56)⟩,⟨⟨Z752,(R Z5066 u14 14),Z752,Z752⟩,⟨(R u91 Z1598 91),(R (R Z6364 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2597 52),(R Z7361 u128 128),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3572⟩,⟨⟨(R Z1036 u82 82),Z5297,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1879 37),Z6729,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2834,(R (R Z7507 u18 18) u82 82),Z2834,Z2834⟩,Z3760⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4304,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5713 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2260 108),(R (R Z6947 u18 18) u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3150 121),Z7756,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4640,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1511,Z6038,Z1511,Z1511⟩,⟨Z2424,(R Z7110 u104 104),Z2424,Z2424⟩,Z3353⟩,⟨⟨Z777,(R Z5103 u14 14),Z777,Z777⟩,⟨Z1635,(R Z6464 u104 104),Z1635,Z1635⟩,⟨(R u52 Z2663 52),(R (R Z7401 u18 18) u82 82),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3614⟩,⟨⟨(R (R Z1117 u18 18) u21 21),Z5402,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6779 u18 18) u82 82),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2907 u116 116) u128 128),(R (R Z7528 u18 18) u82 82),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1173,Z5488,Z1173,Z1173⟩,⟨(R u101 Z1999 101),Z6829,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2946,(R (R Z7564 u18 18) u82 82),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z380 72),Z4448,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1383 91),(R Z5775 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2294 37),Z6996,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3205 u128 128),(R Z7805 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z700,(R Z4716 u56 56),Z700,Z700⟩,⟨Z1543,(R Z6138 u104 104),Z1543,Z1543⟩,⟨(R Z2457 u44 44),(R Z7147 u104 104),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3434⟩,⟨⟨(R u72 Z818 72),(R (R Z5144 u14 14) u56 56),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1736,(R (R Z6572 u99 99) u104 104),Z1736,Z1736⟩,⟨Z2758,Z7447,Z2758,Z2758⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R Z4148 u14 14),Z88,Z88⟩,⟨Z1203,Z5585,Z1203,Z1203⟩,⟨(R u10 Z2126 10),(R Z6860 u104 104),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u121 Z2982 121),Z7676,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4516,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1402 27),(R Z5849 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2351 u14 14) u38 38),Z7029,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R Z3262 u128 128)⟩,⟨⟨Z728,Z4925,Z728,Z728⟩,⟨(R u27 Z1566 27),Z6310,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2552 52),(R (R Z7315 u18 18) u82 82),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3538⟩,⟨⟨(R u27 Z956 27),(R Z5184 u14 14),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u52 Z1821 52),(R Z6622 u104 104),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2800,Z7474,Z2800,Z2800⟩,Z3724⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4252,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u72 Z1239 72),Z5656,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2194 u44 44),(R Z6893 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3110 57),(R (R Z7733 u99 99) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4584,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1482 85),(R (R Z5976 u18 18) u82 82),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2394,(R Z7081 u128 128),Z2394,Z2394⟩,Z3317⟩,⟨⟨Z758,(R Z5075 u14 14),Z758,Z758⟩,⟨Z1616,(R (R (R Z6370 u18 18) u82 82) u104 104),Z1616,Z1616⟩,⟨(R Z2642 u116 116),(R Z7368 u99 99),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3578⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5363,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u37 Z1885 37),Z6737,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2840,(R (R Z7512 u18 18) u82 82),Z2840,Z2840⟩,Z3809⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4324,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5728 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2266 108),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3166,(R (R Z7770 u99 99) u104 104),Z3166,Z3166⟩⟩,⟨⟨Z618,(R Z4657 u56 56),Z618,Z618⟩,⟨(R Z1524 u14 14),(R (R Z6047 u18 18) u82 82),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2430,Z7118,Z2430,Z2430⟩,Z3375⟩,⟨⟨Z796,(R (R Z5111 u14 14) u56 56),Z796,Z796⟩,⟨Z1646,Z6494,Z1646,Z1646⟩,⟨Z2700,(R (R Z7406 u18 18) u82 82),Z2700,Z2700⟩,Z3619⟩,⟨⟨(R u85 Z1129 85),Z5415,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1939 101),Z6790,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R (R Z7533 u18 18) u82 82) u99 99),(R (R (R Z2911 u104 104) u116 116) u128 128),(R (R (R Z2911 u104 104) u116 116) u128 128)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1137,Z5441,Z1137,Z1137⟩,⟨(R u37 Z1959 37),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2933 121),(R (R (R Z7540 u18 18) u82 82) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4360,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1354 u74 74) u82 82),(R Z5739 u56 56),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u108 Z2271 108),(R (R (R Z6958 u18 18) u82 82) u128 128),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3181,(R Z7782 u99 99),Z3181,Z3181⟩⟩,⟨⟨(R Z642 u14 14),Z4672,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1530,(R Z6068 u99 99),Z1530,Z1530⟩,⟨Z2435,(R Z7129 u104 104),Z2435,Z2435⟩,Z3384⟩,⟨⟨Z804,(R (R Z5123 u14 14) u56 56),Z804,Z804⟩,⟨(R Z1657 u128 128),(R Z6538 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2722 u21 21),(R Z7425 u99 99),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3637⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4108 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1178 85),(R Z5505 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6840 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2954 57),Z7649,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u72 Z387 72),Z4468,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u91 Z1389 91),(R Z5784 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),(R Z7004 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3210 u128 128),(R (R Z7811 u104 104) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z711,(R Z4904 u14 14),Z711,Z711⟩,⟨Z1549,Z6250,Z1549,Z1549⟩,⟨(R (R Z2485 u104 104) u128 128),Z7161,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3446⟩,⟨⟨(R u72 Z823 72),(R (R Z5161 u14 14) u56 56),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1760,(R (R Z6598 u99 99) u128 128),Z1760,Z1760⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7453 u99 99) u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4172 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5596,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2145 108),Z6872,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7691,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z473 10),(R Z4540 u56 56),(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R u91 Z1425 91),(R Z5865 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z7065,Z2368,Z2368⟩,Z3270⟩,⟨⟨Z735,(R Z5038 u56 56),Z735,Z735⟩,⟨(R u91 Z1585 91),(R Z6320 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u116 116),Z7338,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3547⟩,⟨⟨(R u91 Z982 91),(R Z5190 u14 14),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u52 Z1830 52),(R (R Z6628 u104 104) u128 128),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2805,Z7486,Z2805,Z2805⟩,Z3747⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4276,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u72 Z1244 72),Z5671,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2250 108),Z6927,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3132 121),(R (R Z7740 u99 99) u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u10 Z567 10),Z4604,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1500,(R Z5994 u99 99),Z1500,Z1500⟩,⟨Z2406,(R (R (R Z7087 u18 18) u82 82) u104 104),Z2406,Z2406⟩,Z3327⟩,⟨⟨Z770,(R (R Z5084 u14 14) u56 56),Z770,Z770⟩,⟨Z1624,(R (R Z6384 u18 18) u82 82),Z1624,Z1624⟩,⟨(R u52 Z2650 52),(R Z7375 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3594⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5372,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R (R Z6765 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2854,(R (R Z7519 u18 18) u82 82),Z2854,Z2854⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1155,Z5457,Z1155,Z1155⟩,⟨(R u37 Z1969 37),(R (R Z6804 u18 18) u82 82),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2938 121),(R (R (R (R Z7545 u18 18) u82 82) u104 104) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z326,(R Z4408 u56 56),Z326,Z326⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z5748 u56 56),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2275 108),Z6980,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3192,(R Z7788 u99 99),Z3192,Z3192⟩⟩,⟨⟨Z660,Z4688,Z660,Z660⟩,⟨Z1536,Z6082,Z1536,Z1536⟩,⟨Z2443,(R (R Z7137 u99 99) u104 104),Z2443,Z2443⟩,Z3390⟩,⟨⟨Z810,(R Z5131 u14 14),Z810,Z810⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6558,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7431,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1189 85),Z5529,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2067 57),(R (R Z6848 u99 99) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2975 121),(R Z7657 u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z396 72),Z4488,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1394,(R Z5813 u56 56),Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R Z7010 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3233,Z7835,Z3233,Z3233⟩⟩,⟨⟨(R Z718 u74 74),(R Z4909 u14 14),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1553,(R Z6264 u104 104),Z1553,Z1553⟩,⟨(R u121 Z2516 121),(R Z7299 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3465⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5175 u14 14),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1773,(R Z6607 u104 104),Z1773,Z1773⟩,⟨Z2781,(R Z7459 u99 99),Z2781,Z2781⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4184 u14 14),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1231,Z5606,Z1231,Z1231⟩,⟨(R u108 Z2157 108),(R Z6877 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7697 u99 99) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z4556,(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,⟨(R u91 Z1429 91),Z5954,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2377,Z7072,Z2377,Z2377⟩,Z3277⟩,⟨⟨Z744,(R Z5061 u14 14),Z744,Z744⟩,⟨(R u91 Z1592 91),(R (R Z6356 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u82 82),(R Z7353 u99 99),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3564⟩,⟨⟨(R u52 Z1007 52),(R Z5264 u56 56),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u108 Z1859 108),(R (R Z6717 u18 18) u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2829 u56 56),(R (R (R Z7503 u18 18) u82 82) u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4292,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1249,Z5691,Z1249,Z1249⟩,⟨(R u108 Z2256 108),(R Z6938 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3142 121),(R Z7746 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4620,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1505,Z6022,Z1505,Z1505⟩,⟨Z2416,(R (R Z7093 u18 18) u82 82),Z2416,Z2416⟩,Z3341⟩,⟨⟨Z774,(R Z5092 u14 14),Z774,Z774⟩,⟨Z1628,Z6456,Z1628,Z1628⟩,⟨(R u52 Z2657 52),Z7390,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3602⟩,⟨⟨Z1110,(R Z5399 u56 56),Z1110,Z1110⟩,⟨(R u101 Z1898 101),Z6774,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2858,(R (R (R Z7523 u18 18) u82 82) u104 104),Z2858,Z2858⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1168,Z5463,Z1168,Z1168⟩,⟨(R u37 Z1973 37),Z6824,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),(R (R (R Z7556 u18 18) u82 82) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u72 Z335 72),Z4428,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1380 91),Z5760,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2287 37),Z6990,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3202,(R (R Z7795 u99 99) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R Z669 u69 69),Z4704,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1540,(R (R Z6114 u18 18) u82 82),Z1540,Z1540⟩,⟨Z2450,(R Z7143 u99 99),Z2450,Z2450⟩,Z3417⟩,⟨⟨Z815,(R Z5136 u14 14),Z815,Z815⟩,⟨Z1726,(R (R Z6569 u99 99) u104 104),Z1726,Z1726⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7442,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4135 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1199,Z5569,Z1199,Z1199⟩,⟨Z2117,(R (R Z6855 u99 99) u128 128),Z2117,Z2117⟩,⟨(R u121 Z2979 121),(R Z7664 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z4504,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R u27 Z1398 27),(R Z5843 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2332,(R (R Z7015 u104 104) u128 128),Z2332,Z2332⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z723 u74 74),(R Z4919 u14 14),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1560 27),(R (R Z6294 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,(R (R (R Z7311 u18 18) u82 82) u99 99),Z2537,Z2537⟩,Z3475⟩,⟨⟨(R u27 Z945 27),(R (R Z5179 u14 14) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1791,(R Z6617 u104 104),Z1791,Z1791⟩,⟨Z2794,(R Z7465 u104 104),Z2794,Z2794⟩,Z3718⟩⟩,⟨⟨⟨Z161,Z4232,Z161,Z161⟩,⟨Z1236,Z5636,Z1236,Z1236⟩,⟨Z2181,Z6890,Z2181,Z2181⟩,⟨(R u108 Z3094 108),(R Z7703 u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u27 Z524 27),Z4572,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1470,(R (R Z5973 u18 18) u82 82),Z1470,Z1470⟩,⟨Z2381,Z7077,Z2381,Z2381⟩,(R Z3288 u56 56)⟩,⟨⟨Z753,(R Z5068 u14 14),Z753,Z753⟩,⟨Z1606,(R (R (R Z6365 u18 18) u82 82) u99 99),Z1606,Z1606⟩,⟨(R u52 Z2600 52),(R (R Z7362 u99 99) u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3574⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z5309 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1880 37),Z6732,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2837,(R (R Z7509 u18 18) u82 82),Z2837,Z2837⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4308,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5716,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2261 108),(R (R Z6948 u18 18) u82 82),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3155,Z7757,Z3155,Z3155⟩⟩,⟨⟨(R u108 Z610 108),Z4648,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1513,Z6042,Z1513,Z1513⟩,⟨Z2427,Z7113,Z2427,Z2427⟩,Z3359⟩,⟨⟨Z783,(R Z5107 u14 14),Z783,Z783⟩,⟨Z1640,Z6473,Z1640,Z1640⟩,⟨(R u52 Z2667 52),(R (R (R Z7402 u18 18) u82 82) u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3615⟩,⟨⟨(R u85 Z1123 85),(R Z5412 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1936 101),(R Z6784 u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7529 u18 18) u82 82),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1174 u21 21),Z5489,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2000 101),(R Z6830 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2950 57),(R (R (R Z7565 u18 18) u82 82) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z381 72),Z4452,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u91 Z1384 91),Z5778,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2296 37),Z6998,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3206 u128 128),(R Z7806 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z701,(R Z4720 u56 56),Z701,Z701⟩,⟨Z1545,(R Z6140 u104 104),Z1545,Z1545⟩,⟨(R u108 Z2462 108),(R Z7149 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3437⟩,⟨⟨Z819,(R Z5146 u14 14),Z819,Z819⟩,⟨(R Z1737 u38 38),(R Z6578 u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2760,Z7448,Z2760,Z2760⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4152 u14 14),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1206,Z5587,Z1206,Z1206⟩,⟨(R u10 Z2135 10),(R Z6861 u104 104),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨Z2998,Z7679,Z2998,Z2998⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4520,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u27 Z1404 27),Z5851,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z7054 u18 18) u82 82),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3263⟩,⟨⟨Z729,(R Z4933 u56 56),Z729,Z729⟩,⟨(R u27 Z1570 27),(R Z6313 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2553 52),(R (R Z7317 u18 18) u82 82),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3539⟩,⟨⟨(R u91 Z967 91),(R Z5185 u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1822,(R Z6624 u104 104),Z1822,Z1822⟩,⟨Z2801,Z7477,Z2801,Z2801⟩,Z3742⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4256,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1240,Z5658,Z1240,Z1240⟩,⟨(R Z2195 u44 44),Z6899,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3112 57),(R Z7735 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4588,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1483,Z5984,Z1483,Z1483⟩,⟨Z2395,(R (R Z7083 u18 18) u82 82),Z2395,Z2395⟩,Z3319⟩,⟨⟨Z759,(R Z5076 u14 14),Z759,Z759⟩,⟨Z1617,(R (R (R Z6371 u18 18) u82 82) u104 104),Z1617,Z1617⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z7369 u99 99) u128 128),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3579⟩,⟨⟨(R u85 Z1070 85),Z5366,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6739 u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2841,(R (R (R Z7513 u18 18) u82 82) u99 99),Z2841,Z2841⟩,Z3810⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4328,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5734 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2267 108),(R (R Z6953 u18 18) u82 82),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3172,(R (R Z7771 u99 99) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z630,(R Z4659 u56 56),Z630,Z630⟩,⟨(R Z1526 u14 14),(R (R Z6048 u18 18) u82 82),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2431,(R Z7119 u99 99),Z2431,Z2431⟩,Z3376⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z5113 u14 14),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1653,(R Z6498 u99 99),Z1653,Z1653⟩,⟨(R u37 Z2703 37),(R (R Z7408 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3620⟩,⟨⟨(R u85 Z1130 85),Z5416,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1940 101),(R (R Z6794 u18 18) u82 82),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2915 57),(R (R (R Z7534 u18 18) u82 82) u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1141,Z5443,Z1141,Z1141⟩,⟨(R u37 Z1960 37),(R (R Z6800 u18 18) u82 82),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2934 121),(R (R (R Z7541 u18 18) u82 82) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4364,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1355 u82 82),Z5740,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2272 108),Z6972,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3182,(R Z7784 u99 99),Z3182,Z3182⟩⟩,⟨⟨(R Z643 u14 14),Z4676,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1532,(R Z6070 u104 104),Z1532,Z1532⟩,⟨Z2437,Z7132,Z2437,Z2437⟩,Z3385⟩,⟨⟨(R u72 Z805 72),(R Z5125 u14 14),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R Z1658 u128 128),(R Z6540 u104 104),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u101 Z2729 101),(R Z7426 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z4112,Z35,Z35⟩,⟨Z1184,Z5506,Z1184,Z1184⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6843,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2956 57),Z7650,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z390 72),Z4472,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 Z1390 91),(R Z5785 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R Z7006 u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3211,(R Z7815 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z712,(R Z4905 u14 14),Z712,Z712⟩,⟨Z1550,Z6254,Z1550,Z1550⟩,⟨(R u57 Z2490 57),Z7165,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3449⟩,⟨⟨Z826,(R Z5167 u14 14),Z826,Z826⟩,⟨Z1761,(R (R Z6600 u99 99) u128 128),Z1761,Z1761⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7455 u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4176 u14 14) u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5601,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2148,(R Z6873 u128 128),Z2148,Z2148⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7694,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z474 10),Z4544,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u91 Z1426 91),(R Z5869 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R (R Z7068 u18 18) u82 82),Z2371,Z2371⟩,Z3271⟩,⟨⟨Z738,(R Z5053 u56 56),Z738,Z738⟩,⟨(R u91 Z1586 91),Z6328,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2589 u82 82) u116 116),Z7341,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3550⟩,⟨⟨Z989,(R Z5191 u14 14),Z989,Z989⟩,⟨Z1831,Z6654,Z1831,Z1831⟩,⟨Z2806,(R Z7488 u128 128),Z2806,Z2806⟩,Z3749⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4280,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1245,Z5674,Z1245,Z1245⟩,⟨(R u108 Z2251 108),Z6930,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3136 121),(R Z7742 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4608 u56 56),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1501,(R Z5996 u99 99),Z1501,Z1501⟩,⟨Z2407,(R (R Z7089 u18 18) u82 82),Z2407,Z2407⟩,Z3331⟩,⟨⟨Z771,(R Z5085 u14 14),Z771,Z771⟩,⟨Z1625,(R (R Z6390 u18 18) u82 82),Z1625,Z1625⟩,⟨(R u52 Z2651 52),(R (R Z7376 u104 104) u128 128),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3595⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z5378 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1894 101),Z6768,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2855,(R (R Z7520 u18 18) u82 82),Z2855,Z2855⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1156,(R Z5460 u56 56),Z1156,Z1156⟩,⟨(R u37 Z1970 37),(R (R (R Z6805 u18 18) u82 82) u128 128),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),(R (R Z7552 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4412,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1377 27),(R Z5749 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6982,Z2276,Z2276⟩,⟨Z3193,(R Z7789 u99 99),Z3193,Z3193⟩⟩,⟨⟨(R Z665 u69 69),Z4692,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1537,(R Z6098 u128 128),Z1537,Z1537⟩,⟨Z2444,(R Z7139 u99 99),Z2444,Z2444⟩,Z3412⟩,⟨⟨(R u72 Z811 72),(R Z5133 u14 14),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6562,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2738 101),Z7432,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3645⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4128 u14 14),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1190 85),(R Z5538 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2086,(R Z6850 u99 99),Z2086,Z2086⟩,⟨(R u121 Z2976 121),(R Z7658 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4492,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u27 Z1395 27),(R Z5819 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),(R Z7011 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3234,(R Z7836 u128 128),Z3234,Z3234⟩⟩,⟨⟨(R Z719 u74 74),(R Z4913 u14 14),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1554 27),Z6270,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),(R (R Z7308 u18 18) u82 82),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3469⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5176 u14 14),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1786,(R Z6608 u104 104),Z1786,Z1786⟩,⟨Z2790,(R (R Z7460 u99 99) u128 128),Z2790,Z2790⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4188 u14 14),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1232,Z5607,Z1232,Z1232⟩,⟨Z2160,(R Z6882 u128 128),Z2160,Z2160⟩,⟨Z3052,(R Z7699 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z4560,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,⟨(R u91 Z1430 91),Z5956,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2378,(R Z7073 u99 99),Z2378,Z2378⟩,Z3280⟩,⟨⟨Z747,(R Z5062 u14 14),Z747,Z747⟩,⟨(R u91 Z1596 91),(R (R Z6358 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7354 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3569⟩,⟨⟨(R u52 Z1008 52),Z5276,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z6722 u99 99),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z2830 u56 56),(R (R (R Z7504 u18 18) u82 82) u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4296,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5703 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2257 108),Z6941,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3143 121),(R (R Z7747 u104 104) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4628,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1507,(R Z6026 u128 128),Z1507,Z1507⟩,⟨Z2418,(R (R (R Z7094 u18 18) u82 82) u128 128),Z2418,Z2418⟩,Z3351⟩,⟨⟨Z775,(R (R Z5098 u14 14) u56 56),Z775,Z775⟩,⟨Z1629,(R Z6461 u104 104),Z1629,Z1629⟩,⟨(R u52 Z2661 52),(R (R Z7399 u18 18) u82 82),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3603⟩,⟨⟨Z1111,Z5400,Z1111,Z1111⟩,⟨(R u101 Z1899 101),Z6776,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2889,(R (R Z7525 u18 18) u82 82),Z2889,Z2889⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1169 u21 21),(R Z5469 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1974 37),Z6826,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),(R (R Z7558 u18 18) u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u72 Z336 72),Z4432,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1381 91),Z5767,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),(R Z6992 u99 99),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3203,(R (R Z7796 u99 99) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z670 u69 69),Z4708,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1541,Z6130,Z1541,Z1541⟩,⟨Z2451,(R (R Z7144 u99 99) u128 128),Z2451,Z2451⟩,Z3420⟩,⟨⟨Z816,(R Z5141 u14 14),Z816,Z816⟩,⟨(R Z1734 u38 38),(R (R Z6570 u99 99) u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7444 u99 99),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4140 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,(R Z5583 u56 56),Z1201,Z1201⟩,⟨Z2122,(R Z6857 u104 104),Z2122,Z2122⟩,⟨(R u121 Z2980 121),(R Z7665 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z4508,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R u27 Z1399 27),(R Z5847 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,Z7022,Z2341,Z2341⟩,(R Z3259 u128 128)⟩,⟨⟨Z724,Z4922,Z724,Z724⟩,⟨(R u27 Z1564 27),(R (R Z6295 u18 18) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,(R (R (R Z7312 u18 18) u82 82) u104 104),Z2541,Z2541⟩,Z3483⟩,⟨⟨(R u27 Z951 27),(R Z5180 u14 14),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1818,(R Z6618 u104 104),Z1818,Z1818⟩,⟨Z2795,(R Z7466 u104 104),Z2795,Z2795⟩,Z3719⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4240 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u72 Z1237 72),(R Z5648 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2188,Z6891,Z2188,Z2188⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7704 u99 99) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4576 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1475 85),(R (R Z5974 u18 18) u82 82),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2382,Z7079,Z2382,Z2382⟩,(R Z3289 u56 56)⟩,⟨⟨Z754,(R (R Z5069 u14 14) u56 56),Z754,Z754⟩,⟨Z1608,(R (R (R Z6366 u18 18) u82 82) u99 99),Z1608,Z1608⟩,⟨(R u52 Z2604 52),(R Z7365 u99 99),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3575⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5320,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1881 37),(R (R Z6734 u18 18) u82 82),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2838,(R (R Z7510 u18 18) u82 82),Z2838,Z2838⟩,Z3799⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z4312,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5721 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2263 108),(R (R Z6949 u18 18) u82 82),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3158,(R Z7758 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z611 108),Z4652,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1515,(R (R Z6045 u18 18) u82 82),Z1515,Z1515⟩,⟨Z2428,Z7115,Z2428,Z2428⟩,Z3372⟩,⟨⟨Z784,(R Z5108 u14 14),Z784,Z784⟩,⟨Z1643,Z6476,Z1643,Z1643⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R (R Z7403 u18 18) u82 82) u104 104),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3616⟩,⟨⟨(R u85 Z1124 85),(R Z5413 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1937 101),(R Z6785 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z7530 u18 18) u82 82) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1175 85),(R Z5490 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z6831 u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u57 Z2951 57),Z7633,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4456 u56 56),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1385 91),(R Z5779 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z6999,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3207 u128 128),(R (R Z7807 u104 104) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z705,Z4724,Z705,Z705⟩,⟨Z1546,Z6159,Z1546,Z1546⟩,⟨Z2465,(R Z7150 u104 104),Z2465,Z2465⟩,Z3441⟩,⟨⟨(R u72 Z820 72),(R Z5147 u14 14),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1750,(R Z6582 u99 99),Z1750,Z1750⟩,⟨Z2762,Z7450,Z2762,Z2762⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4156 u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1212,Z5591,Z1212,Z1212⟩,⟨(R u10 Z2136 10),(R (R Z6862 u104 104) u128 128),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7680,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4528,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1421 91),(R Z5853 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2354 u14 14) u38 38),Z7058,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3265⟩,⟨⟨Z731,Z4979,Z731,Z731⟩,⟨(R u27 Z1571 27),(R Z6314 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2555 52),(R (R Z7318 u18 18) u82 82),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3540⟩,⟨⟨(R u91 Z971 91),(R (R Z5187 u14 14) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1824 52),(R (R Z6625 u104 104) u128 128),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2802,(R Z7478 u128 128),Z2802,Z2802⟩,Z3743⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4264,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u72 Z1241 72),(R Z5659 u56 56),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2197 108),(R (R Z6918 u18 18) u82 82),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3117 57),(R Z7736 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4592,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1487 85),Z5985,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2398,(R (R Z7084 u18 18) u82 82),Z2398,Z2398⟩,Z3321⟩,⟨⟨Z764,(R Z5078 u14 14),Z764,Z764⟩,⟨Z1620,(R (R (R Z6372 u18 18) u82 82) u104 104),Z1620,Z1620⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7371 u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3589⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z5369 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6743,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2842,(R (R (R Z7514 u18 18) u82 82) u104 104),Z2842,Z2842⟩,Z3811⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4332,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1307,Z5735,Z1307,Z1307⟩,⟨(R u108 Z2268 108),(R (R Z6954 u18 18) u82 82),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3173,(R (R Z7773 u99 99) u104 104),Z3173,Z3173⟩⟩,⟨⟨Z634,(R Z4660 u56 56),Z634,Z634⟩,⟨Z1527,Z6057,Z1527,Z1527⟩,⟨Z2432,(R Z7120 u104 104),Z2432,Z2432⟩,Z3378⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5115 u14 14),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1654 u128 128),(R Z6500 u99 99),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u37 Z2706 37),(R (R Z7409 u18 18) u82 82),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3632⟩,⟨⟨(R u85 Z1131 85),Z5417,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1941 101),(R (R Z6795 u18 18) u82 82),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z7536 u18 18) u82 82) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1147 u82 82),Z5452,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1961 37),(R (R Z6801 u18 18) u82 82),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2935 121),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4380,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1356 u74 74),(R Z5743 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2273 108),(R Z6973 u99 99),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3183,(R Z7785 u99 99),Z3183,Z3183⟩⟩,⟨⟨Z644,(R Z4680 u56 56),Z644,Z644⟩,⟨Z1534,(R Z6071 u104 104),Z1534,Z1534⟩,⟨Z2438,Z7135,Z2438,Z2438⟩,Z3386⟩,⟨⟨Z807,(R Z5127 u14 14),Z807,Z807⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6550,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2732 101),Z7428,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1186 85),Z5507,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6846,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2973 121),(R (R Z7652 u99 99) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u72 Z391 72),Z4476,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z1392 91),Z5788,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R Z7007 u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3219,(R (R Z7816 u104 104) u128 128),Z3219,Z3219⟩⟩,⟨⟨Z713,(R Z4907 u14 14),Z713,Z713⟩,⟨Z1551,(R Z6258 u99 99),Z1551,Z1551⟩,⟨(R u57 Z2493 57),(R (R Z7293 u18 18) u82 82),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3460⟩,⟨⟨Z830,(R Z5173 u14 14),Z830,Z830⟩,⟨Z1762,(R Z6605 u104 104),Z1762,Z1762⟩,⟨(R Z2778 u38 38),(R Z7456 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4180 u14 14),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5603,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2154 108),Z6875,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7695,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4548,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1427 91),(R Z5870 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,Z7070,Z2374,Z2374⟩,Z3274⟩,⟨⟨Z739,(R Z5059 u14 14),Z739,Z739⟩,⟨(R u91 Z1590 91),(R (R Z6353 u18 18) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2590 u82 82) u116 116),Z7343,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3551⟩,⟨⟨Z995,(R Z5192 u14 14),Z995,Z995⟩,⟨(R u52 Z1834 52),(R Z6672 u128 128),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2821,(R (R Z7501 u18 18) u82 82),Z2821,Z2821⟩,Z3750⟩⟩,⟨⟨⟨Z191,Z4284,Z191,Z191⟩,⟨(R u72 Z1246 72),Z5675,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2254 108),(R (R Z6932 u18 18) u82 82),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3137 121),(R Z7743 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z577 10),Z4612,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1502,(R Z6000 u104 104),Z1502,Z1502⟩,⟨Z2411,(R (R Z7090 u18 18) u82 82),Z2411,Z2411⟩,Z3337⟩,⟨⟨Z772,(R Z5086 u14 14),Z772,Z772⟩,⟨Z1626,(R (R Z6394 u18 18) u82 82),Z1626,Z1626⟩,⟨(R u52 Z2655 52),Z7383,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3596⟩,⟨⟨Z1095,Z5380,Z1095,Z1095⟩,⟨(R u101 Z1895 101),(R Z6770 u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2856,(R (R (R Z7521 u18 18) u82 82) u128 128),Z2856,Z2856⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3888,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1157,Z5461,Z1157,Z1157⟩,⟨(R u37 Z1971 37),Z6819,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),(R (R Z7554 u18 18) u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z332 72),Z4416,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1378 91),Z5750,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R Z6983 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3194,(R (R Z7790 u99 99) u128 128),Z3194,Z3194⟩⟩,⟨⟨(R Z666 u69 69),(R Z4696 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1538,Z6105,Z1538,Z1538⟩,⟨Z2445,(R Z7140 u99 99),Z2445,Z2445⟩,Z3413⟩,⟨⟨(R u72 Z812 72),(R (R Z5134 u14 14) u56 56),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6564,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),Z7434,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4132 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z5550,Z1193,Z1193⟩,⟨(R u121 Z2100 121),(R Z6851 u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2977 121),(R Z7661 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4496,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u27 Z1396 27),Z5829,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,(R Z7013 u104 104),Z2325,Z2325⟩,Z3251⟩,⟨⟨(R Z720 u74 74),(R Z4916 u14 14),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1558 27),Z6282,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),(R (R Z7309 u18 18) u82 82),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3470⟩,⟨⟨Z936,(R Z5177 u14 14),Z936,Z936⟩,⟨Z1787,(R Z6610 u104 104),Z1787,Z1787⟩,⟨Z2791,(R Z7462 u104 104),Z2791,Z2791⟩,Z3715⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4216,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1234,Z5616,Z1234,Z1234⟩,⟨(R Z2168 u74 74),(R Z6883 u128 128),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u52 Z3070 52),(R Z7700 u99 99),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u27 Z518 27),Z4564,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,Z5966,Z1447,Z1447⟩,⟨Z2379,(R Z7074 u104 104),Z2379,Z2379⟩,Z3283⟩,⟨⟨Z749,(R Z5065 u14 14),Z749,Z749⟩,⟨(R u91 Z1597 91),(R (R Z6362 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z7357,Z2594,Z2594⟩,Z3570⟩,⟨⟨(R u52 Z1009 52),(R Z5294 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1878 37),(R Z6723 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2831 u56 56),(R (R Z7506 u18 18) u82 82),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3757⟩⟩,⟨⟨⟨Z247,(R Z4300 u56 56),Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5704 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2259 108),Z6944,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3144 121),Z7754,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4636 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1509,Z6030,Z1509,Z1509⟩,⟨Z2420,Z7108,Z2420,Z2420⟩,Z3352⟩,⟨⟨Z776,(R Z5102 u14 14),Z776,Z776⟩,⟨Z1634,(R Z6463 u104 104),Z1634,Z1634⟩,⟨(R u52 Z2662 52),(R (R Z7400 u18 18) u82 82),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3613⟩,⟨⟨Z1115,Z5401,Z1115,Z1115⟩,⟨(R u101 Z1901 101),Z6777,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R Z7526 u18 18) u82 82),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u21 21),Z5472,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1998 101),Z6827,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2945 121),(R (R Z7559 u18 18) u82 82),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4444,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1382 91),Z5773,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),(R Z6993 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3204,(R Z7803 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z699,(R Z4712 u56 56),Z699,Z699⟩,⟨Z1542,(R Z6134 u99 99),Z1542,Z1542⟩,⟨Z2455,(R Z7146 u104 104),Z2455,Z2455⟩,Z3432⟩,⟨⟨(R u72 Z817 72),(R Z5143 u14 14),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1735 u38 38),(R (R Z6571 u99 99) u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2753,(R Z7445 u104 104),Z2753,Z2753⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4144 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1202,Z5584,Z1202,Z1202⟩,⟨(R u10 Z2124 10),(R Z6858 u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2981 121),Z7673,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨(R u27 Z1400 27),(R Z5848 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2350 u38 38),Z7025,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3260 u128 128)⟩,⟨⟨Z726,Z4924,Z726,Z726⟩,⟨(R u27 Z1565 27),(R (R Z6296 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2544 52),(R (R Z7314 u18 18) u82 82),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3531⟩,⟨⟨(R u27 Z954 27),(R (R Z5183 u14 14) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1819,(R Z6619 u104 104),Z1819,Z1819⟩,⟨Z2797,(R (R Z7467 u104 104) u128 128),Z2797,Z2797⟩,Z3722⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4244,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1238,(R Z5649 u56 56),Z1238,Z1238⟩,⟨(R Z2193 u44 44),(R Z6892 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3105,(R Z7709 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z544 91),Z4580,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1481 85),(R (R Z5975 u18 18) u82 82),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2389,Z7080,Z2389,Z2389⟩,(R Z3290 u56 56)⟩,⟨⟨Z757,(R Z5072 u14 14),Z757,Z757⟩,⟨Z1614,(R (R (R Z6368 u18 18) u82 82) u99 99),Z1614,Z1614⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z7367 u99 99),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3577⟩,⟨⟨(R Z1040 u116 116),Z5325,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1883 37),Z6736,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2839,(R (R (R Z7511 u18 18) u82 82) u128 128),Z2839,Z2839⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z4320,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5724,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2265 108),(R (R (R Z6950 u18 18) u82 82) u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3160,Z7761,Z3160,Z3160⟩⟩,⟨⟨(R Z612 u74 74),Z4656,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1518,(R (R Z6046 u18 18) u82 82),Z1518,Z1518⟩,⟨Z2429,Z7116,Z2429,Z2429⟩,Z3373⟩,⟨⟨Z787,(R Z5110 u14 14),Z787,Z787⟩,⟨Z1644,Z6488,Z1644,Z1644⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R Z7405 u18 18) u82 82),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3617⟩,⟨⟨(R u85 Z1125 85),(R Z5414 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1938 101),Z6788,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R (R (R Z7531 u18 18) u82 82) u99 99) u104 104),(R (R (R Z2910 u104 104) u116 116) u128 128),(R (R (R Z2910 u104 104) u116 116) u128 128)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1176 85),Z5491,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2016,Z6837,Z2016,Z2016⟩,⟨(R u57 Z2952 57),(R Z7644 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z384 72),Z4460,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u91 Z1387 91),Z5782,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),(R (R Z7001 u99 99) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3208 u128 128),(R Z7809 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z706,Z4728,Z706,Z706⟩,⟨Z1547,(R (R Z6238 u18 18) u82 82),Z1547,Z1547⟩,⟨(R u108 Z2468 108),(R (R Z7151 u104 104) u128 128),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3443⟩,⟨⟨(R u72 Z821 72),(R (R Z5153 u14 14) u56 56),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1755,(R Z6592 u99 99),Z1755,Z1755⟩,⟨Z2771,Z7451,Z2771,Z2771⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4164 u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1222 u8 8),Z5593,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2138 u44 44),Z6869,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7685,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4532,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1422 91),(R Z5857 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z7059 u99 99),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3267⟩,⟨⟨Z733,(R Z5008 u56 56),Z733,Z733⟩,⟨(R u91 Z1580 91),(R Z6316 u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2573,Z7333,Z2573,Z2573⟩,Z3545⟩,⟨⟨(R u91 Z977 91),(R (R Z5188 u14 14) u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1825,(R (R Z6626 u104 104) u128 128),Z1825,Z1825⟩,⟨Z2803,Z7481,Z2803,Z2803⟩,Z3745⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4268,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1242,Z5661,Z1242,Z1242⟩,⟨(R u108 Z2203 108),(R Z6923 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3118 57),(R Z7738 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨(R u85 Z1493 85),Z5986,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2401,(R (R Z7085 u18 18) u82 82),Z2401,Z2401⟩,Z3322⟩,⟨⟨Z765,(R Z5082 u14 14),Z765,Z765⟩,⟨Z1621,(R (R Z6378 u18 18) u82 82),Z1621,Z1621⟩,⟨(R Z2646 u99 99),(R Z7372 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3591⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5370,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z6745,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2850,(R (R Z7516 u18 18) u82 82),Z2850,Z2850⟩,Z3813⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4352,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u10 Z1319 10),Z5736,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2269 108),(R (R Z6956 u18 18) u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3174,(R (R Z7774 u99 99) u104 104),Z3174,Z3174⟩⟩,⟨⟨(R Z639 u14 14),Z4664,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1528,Z6062,Z1528,Z1528⟩,⟨Z2433,Z7126,Z2433,Z2433⟩,Z3380⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z5120 u14 14),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R Z1655 u128 128),(R Z6534 u99 99),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u37 Z2708 37),(R (R (R Z7410 u18 18) u82 82) u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3633⟩,⟨⟨Z1135,Z5431,Z1135,Z1135⟩,⟨(R Z1957 u104 104),(R (R Z6796 u18 18) u82 82),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2931 121),(R (R (R Z7537 u18 18) u82 82) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30864 ok30864)
