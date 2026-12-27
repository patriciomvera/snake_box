import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s42476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 7379400274593406222360) (lf 1302559) (lf 1302559)) (node (lf 8254890043) (lf 1112479277309526028) (lf 8254890043) (lf 8254890043)) (node (lf 7852630117) (lf 7305649321597894688782) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205152083657170950) (lf 3375461) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10773348921001831055364) (lf 954848890963263516) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575611) (lf 1112485875318915098) (lf 12953575611) (lf 12953575611)) (node (lf 7584194641) (lf 8707655924293503942688) (lf 7584194641) (lf 7584194641))) (node (node (lf 936845490254872712) (lf 878304192388087836) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 103915728511141) (lf 9297996775047603634216) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 1062958371697426502) (lf 14027399367) (lf 14027399367)) (lf 8523849851)) (node (node (lf 10330428900450345598996) (lf 878304193998700596) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 417811) (lf 9298239972726016966702) (lf 417811) (lf 417811)) (node (lf 2007253) (lf 6493893502061884063756) (lf 2007253) (lf 2007253)) (lf 3178761))) (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 87421577519247) (lf 1080947480969609240) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026781) (lf 1062926485860220940) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007367) (lf 6051252713483388846100) (lf 15504007367) (lf 15504007367))) (node (node (lf 1171595) (lf 3211631) (lf 1171595) (lf 1171595)) (node (lf 8412490009117514285188) (lf 837764099294576670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 891800695136108576) (lf 35738221944865) (lf 35738221944865)) (node (lf 1007699) (lf 8707800041680603316260) (lf 1007699) (lf 1007699))) (node (node (lf 29139004465171) (lf 878304192522305566) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 954858790057574446) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 5682236760618164142088) (lf 1794255) (lf 1794255)) (lf 2072701)) (node (node (lf 32437673631771) (lf 1080971125435793466) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702859460773) (lf 98416626425882) (lf 134702859460773) (lf 134702859460773)) (node (lf 14363033752) (lf 6936669403027247153164) (lf 14363033752) (lf 14363033752)) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777241) (lf 7379454319987958022172) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 1112485874513608718) (lf 103916399665325) (lf 103916399665325)) (node (lf 16846266603) (lf 8707709960891962720276) (lf 16846266603) (lf 16846266603))) (node (node (lf 1215997190170861574) (lf 3473785) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8486285992611741450374) (lf 9371729702649489375262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953526449) (lf 936847139790258212) (lf 12953526449) (lf 12953526449)) (lf 1728691)) (node (node (lf 117108525703317) (lf 878307491728326696) (lf 117108525703317) (lf 117108525703317)) (node (lf 104465417232550) (lf 1135009372222488634) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027448463) (lf 5903651732698609958920) (lf 14027448463) (lf 14027448463)) (lf 2072813)) (node (node (lf 8043618172539877081226) (lf 1135017070347386952) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023609) (lf 806232303356608520) (lf 2023609) (lf 2023609)) (node (lf 138553096569036) (lf 7305703363693911605260) (lf 138553096569036) (lf 138553096569036)) (lf 3162395))) (node (node (node (lf 9597689991) (lf 3293521) (lf 9597689991) (lf 9597689991)) (node (lf 864779649745649816) (lf 6641611578635998052380) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084401006900703232156) (lf 846758097833058324) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298240007368016167084) (lf 7674638252865355120666) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14027202703) (lf 900827138058944536) (lf 14027202703) (lf 14027202703)) (node (lf 11342766217) (lf 1135001675372658728) (lf 11342766217) (lf 11342766217)) (node (lf 1468229558448218118) (lf 936845487502917680) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16443547861)) (node (node (lf 84023517438318590189256710) (lf 13087637600) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783081) (lf 1135039059036438640) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107619411) (lf 7674584199774221926408) (lf 6107619411) (lf 6107619411)) (lf 17047716080)) (node (node (lf 86322065875085) (lf 1080989267981631588) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543145) (lf 1062947927477813256) (lf 4362543145) (lf 4362543145)) (node (lf 1576312652178309150) (lf 8707529813608332689422) (lf 1576312652178309150) (lf 1576312652178309150)) (lf 3375401)))) (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 2214846491) (lf 8412471985918548705304) (lf 2214846491) (lf 2214846491)) (node (lf 8254873627) (lf 846775145632071692) (lf 8254873627) (lf 8254873627)) (node (lf 15906676963) (lf 7305703364793423233038) (lf 15906676963) (lf 15906676963))) (node (node (lf 13490004103) (lf 3359079) (lf 13490004103) (lf 13490004103)) (node (lf 99517145063587) (lf 9371909845535072895004) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 936847139119169562) (lf 12819325103) (lf 12819325103)) (node (lf 1974509) (lf 7674737335355692335136) (lf 1974509) (lf 1974509))) (node (node (lf 5570207763) (lf 954848892238331932) (lf 5570207763) (lf 5570207763)) (node (lf 130304812916909) (lf 9298023796645367906344) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512009) (lf 1112518864292118608) (lf 13490512009) (lf 13490512009)) (lf 8523833403)) (node (node (lf 10805780631) (lf 963877534721294388) (lf 10805780631) (lf 10805780631)) (node (lf 1466515) (lf 8855337974269622157364) (lf 1466515) (lf 1466515)) (node (lf 5839151175) (lf 8707502790911056789516) (lf 5839151175) (lf 5839151175)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 855771900802187414) (lf 6862900449926877265948) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860061) (lf 666610818162524174) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175128745) (lf 7674566191972782178324) (lf 16175128745) (lf 16175128745))) (node (node (lf 17985282052) (lf 3482023) (lf 17985282052) (lf 17985282052)) (node (lf 1368103) (lf 94568603975710) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779502624) (lf 936836691409895456) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 2056437) (lf 7674737344151785357360) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 963877533244899358) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 1080959579624177710) (lf 4228259887) (lf 4228259887)) (node (lf 1925315) (lf 6936615357632695353352) (lf 1925315) (lf 1925315)) (lf 1711436586065756220)) (node (node (lf 10404224882845128286226) (lf 954870336271843392) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9002857885867424759956) (lf 806221308240166920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 6051252709085342334988) (lf 1794139) (lf 1794139)) (lf 3522835))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (node (lf 10625756950164884652056) (lf 756690507358601244) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 936826793187762190) (lf 139100906021037) (lf 139100906021037)) (node (lf 200118633341028) (lf 6051252716781923729434) (lf 200118633341028) (lf 200118633341028))) (node (node (lf 13892837519) (lf 3219847) (lf 13892837519) (lf 13892837519)) (node (lf 26940786663433) (lf 963857188119035934) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 1062947929356861476) (lf 1630403) (lf 1630403)) (lf 8121131109)) (node (node (lf 6641530511650192507012) (lf 1026927928699289640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 104465350049934) (lf 1080973873275338824) (lf 104465350049934) (lf 104465350049934)) (node (lf 62128917192777) (lf 7305604282303086018568) (lf 62128917192777) (lf 62128917192777)) (lf 139104664527037)) (node (node (lf 33537319477275) (lf 116561319755860) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564839) (lf 806241099449761800) (lf 1564839) (lf 1564839)) (node (lf 1135026967093543068) (lf 7674692288364302270476) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3293467))) (node (node (node (lf 11208351879) (lf 3473749) (lf 11208351879) (lf 11208351879)) (node (lf 6644080675) (lf 7084360458003596869660) (lf 6644080675) (lf 6644080675)) (node (lf 9298010295745849426076) (lf 936830091722645524) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298240007367613317292) (lf 8707709964190497603610) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879587981) (lf 1080971123154092056) (lf 11879587981) (lf 11879587981)) (node (lf 101716168319113) (lf 8855220874082240544808) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489772093634) (lf 891816092325429308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2023543)) (node (node (lf 14429642899) (lf 138551552737404) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 8855247898978539700270) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698586323) (lf 7674638242969750470664) (lf 14698586323) (lf 14698586323)) (lf 17047617728)) (node (node (lf 12684861595) (lf 126456924405862) (lf 12684861595) (lf 12684861595)) (node (lf 8120639529) (lf 806222408020246540) (lf 8120639529) (lf 8120639529)) (node (lf 193520556703776) (lf 6936669404126758780942) (lf 193520556703776) (lf 193520556703776)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 2080595983) (lf 864785696656195608) (lf 2080595983) (lf 2080595983)) (node (lf 138001394393243) (lf 891789700019830796) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676901) (lf 7674692289463813898254) (lf 15906676901) (lf 15906676901))) (node (node (lf 11342520453) (lf 3539303) (lf 11342520453) (lf 11342520453)) (node (lf 95119098552453) (lf 6420223629252828135454) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 1112479278651703328) (lf 17114325167) (lf 17114325167)) (node (lf 16175177905) (lf 7305703376888051138596) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403094675) (lf 1035935127148740636) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 1134999473396383784) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646729) (lf 5903588682303826657288) (lf 1646729) (lf 1646729)) (lf 16980599003)) (node (node (lf 101715094446217) (lf 107214464286772) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661720085) (lf 8855401031261475225664) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430036119) (lf 6493920523659648335884) (lf 14430036119) (lf 14430036119)) (lf 3260685))) (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 1318945) (lf 8855148809891132719132) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 1112473779885522958) (lf 68723570810909) (lf 68723570810909)) (node (lf 16174882985) (lf 7674584206371291693076) (lf 16174882985) (lf 16174882985))) (node (node (lf 11610988677) (lf 3473779) (lf 11610988677) (lf 11610988677)) (node (lf 11342766243) (lf 94568604172318) (lf 11342766243) (lf 11342766243)) (node (lf 12953575613) (lf 1062937480976498720) (lf 12953575613) (lf 12953575613)) (node (lf 2056439) (lf 8707755018878469062716) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371656237074) (lf 107212987891742) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4228243471) (lf 98967590010932) (lf 4228243471) (lf 4228243471)) (node (lf 8634058124478226382986) (lf 5682263782215928414216) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2072827)) (node (node (lf 10404369013426501148690) (lf 107215269593152) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 466967) (lf 1112467182413004808) (lf 466967) (lf 466967)) (node (lf 6107586587) (lf 7674566187574735667212) (lf 6107586587) (lf 6107586587)) (lf 3277077))) (node (node (node (lf 1543577607) (lf 3244363) (lf 1543577607) (lf 1543577607)) (node (lf 106113677910173) (lf 837764099160358940) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472885) (lf 1062947927880466446) (lf 139101174472885) (lf 139101174472885)) (node (lf 139104396091627) (lf 8707583863400931000346) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805698701) (lf 3441021) (lf 10805698701) (lf 10805698701)) (node (lf 10920724719606218145828) (lf 9372026940224896368670) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 178126521434116) (lf 846773494955343920) (lf 178126521434116) (lf 178126521434116)) (lf 8389566549)) (node (node (lf 7822230220957683957892) (lf 1144021519011135528) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 1144031964640034902) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756680) (lf 6493974564656153624584) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1040507)) (node (node (lf 18143888187405) (lf 117660831383638) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023591) (lf 891811141637423112) (lf 2023591) (lf 2023591)) (node (lf 6510305311) (lf 8707800028486463782924) (lf 6510305311) (lf 6510305311)) (lf 3211553))) (node (node (node (lf 7305658333200028598407) (lf 3162463) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15235063971) (lf 7084387479601361141788) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 1062930883168067604) (lf 4362592303) (lf 4362592303)) (node (lf 8523669551) (lf 6493992592248802672672) (lf 8523669551) (lf 8523669551))) (node (node (lf 14027071625) (lf 711654512359882780) (lf 14027071625) (lf 14027071625)) (node (lf 11879653513) (lf 7084360464600666636328) (lf 11879653513) (lf 11879653513)) (node (lf 8486466157489704943750) (lf 936852084572684348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 974935)) (node (node (lf 1253401) (lf 900815592314437678) (lf 1253401) (lf 1253401)) (node (lf 12953460905) (lf 8486403089496225153070) (lf 12953460905) (lf 12953460905)) (node (lf 8043744303020015894674) (lf 8707709954294892953608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227907)) (node (node (lf 103914654638221) (lf 1135039060579942512) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 1112473779751305228) (lf 12416622745) (lf 12416622745)) (node (lf 15772459235) (lf 6051252710184853962766) (lf 15772459235) (lf 15772459235)) (lf 3326251)))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 88521357615247) (lf 1135001674298916888) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126003273486450842) (lf 936825696293617676) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892455) (lf 8707800029585975410702) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 3260781) (lf 13490135177) (lf 13490135177)) (node (lf 125905692565637) (lf 8855193846986918133790) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356260913) (lf 1112485875721568288) (lf 35738356260913) (lf 35738356260913)) (node (lf 16174948529) (lf 7674692301558441803812) (lf 16174948529) (lf 16174948529))) (node (node (lf 7748434236364146507923) (lf 1144021518205829148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062946280693858444) (lf 810743601981456430) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794253) (lf 7305541231908302716936) (lf 1794253) (lf 1794253)) (lf 17114816699)) (node (node (lf 12416458905) (lf 900827140340645946) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 109959216627784) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430052505) (lf 8707529812508821061644) (lf 14430052505) (lf 14430052505)) (lf 3211535))) (node (node (node (lf 2483200005) (lf 3260741) (lf 2483200005) (lf 2483200005)) (node (lf 35736342749209) (lf 6420223628153316507676) (lf 35736342749209) (lf 35736342749209)) (node (lf 11658900736126696718364) (lf 1112477078420455438) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 126459139653800) (lf 7674638249566820237332) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 11745419427) (lf 7084333437505344225310) (lf 11745419427) (lf 11745419427)) (node (lf 12953559225) (lf 891802890870874148) (lf 12953559225) (lf 12953559225)) (lf 2056403)) (node (node (lf 86321931657363) (lf 783718703467708456) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243471) (lf 1135006073687605300) (lf 4228243471) (lf 4228243471)) (node (lf 1941709) (lf 6936642379230459625480) (lf 1941709) (lf 1941709)) (lf 16980598973)) (node (node (lf 6862900449933387776138) (lf 109964249792584) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515699) (lf 806229004821676040) (lf 1515699) (lf 1515699)) (node (lf 1794203) (lf 7305649320498383061004) (lf 1794203) (lf 1794203)) (lf 3408153))) (node (node (node (lf 2617368583) (lf 3178833) (lf 2617368583) (lf 2617368583)) (node (lf 10805813401) (lf 94568469757980) (lf 10805813401) (lf 10805813401)) (node (lf 103915996946589) (lf 806234503185203220) (lf 103915996946589) (lf 103915996946589)) (node (lf 132507057823917) (lf 7674584209669826576410) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879440521) (lf 783709907374686232) (lf 11879440521) (lf 11879440521)) (node (lf 97318121824421) (lf 864785697729937448) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 891809491229130800) (lf 1630279) (lf 1630279)) (lf 7852433461)) (node (node (lf 2080579607) (lf 107214867365946) (lf 2080579607) (lf 2080579607)) (node (lf 1369155862660497448) (lf 139649520484448) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1728595) (lf 8707583853505326350344) (lf 1728595) (lf 1728595)) (lf 17114833137)) (node (node (lf 88521223397525) (lf 126456924258400) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543157) (lf 936847137911209992) (lf 4362543157) (lf 4362543157)) (node (lf 8523571287) (lf 6493920524759159963662) (lf 8523571287) (lf 8523571287)) (lf 3195173))) (node (node (node (lf 9740061028098481635332) (lf 3490145) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 55528894275619) (lf 7822284264148849655836) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341791) (lf 806232304564568090) (lf 4228341791) (lf 4228341791)) (node (lf 201219084517422) (lf 8707601881097975398432) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 936836692953890952) (lf 107213927710748) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 19998818338) (lf 9297969753449839362088) (lf 19998818338) (lf 19998818338)) (node (lf 44535120453641) (lf 936857582130823238) (lf 44535120453641) (lf 44535120453641)) (lf 206716307161204)) (node (node (lf 18143619751945) (lf 1080959577409585198) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 1080959575597514798) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304852) (lf 5460875833932270125068) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3326211)) (node (node (lf 10537312397) (lf 6198808653873847435288) (lf 10537312397) (lf 10537312397)) (node (lf 864792845361676440) (lf 1112477078286237708) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8634112179769926238370) (lf 7674566188674247294990) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 155653) (lf 155653)) (node (lf 18144022454295) (lf 8855148807692109463576) (lf 18144022454295) (lf 18144022454295)) (node (lf 67624059232283) (lf 806241099718197260) (lf 67624059232283) (lf 67624059232283)) (node (lf 7315693605) (lf 7674584203072756809742) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152083657170948) (lf 3391845) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 10773348927598900822020) (lf 9298113862040845713436) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 846775146571595802) (lf 12953575599) (lf 12953575599)) (node (lf 7584194609) (lf 7305757417884556427296) (lf 7584194609) (lf 7584194609))) (node (node (lf 1204243) (lf 878307490923020316) (lf 1204243) (lf 1204243)) (node (lf 97318390243469) (lf 9371783751342576058408) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 1062963868517138483) (lf 114912455614601) (lf 114912455614601)) (lf 8389615707)) (node (node (lf 10330428900450345598984) (lf 878307492533633076) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482931) (lf 837768493180338228) (lf 1482931) (lf 1482931)) (node (lf 1745045) (lf 6936615359831718608908) (lf 1745045) (lf 1745045)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3309885) (lf 1597587) (lf 1597587)) (node (lf 105014032031887) (lf 6198817663272125448220) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311931) (lf 1112518859728715788) (lf 68723839311931) (lf 68723839311931)) (node (lf 15503777959) (lf 6493974571253223391252) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 8412526037914533249156) (lf 900814494077878302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35737953509409) (lf 1112497970349654048) (lf 35737953509409) (lf 35737953509409)) (node (lf 679987) (lf 7305757426680649449520) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 878307491057238046) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719375) (lf 963865989312331822) (lf 3288719375) (lf 3288719375)) (node (lf 1925327) (lf 5903597689503081414664) (lf 1925327) (lf 1925327)) (lf 68727732019261)) (node (node (lf 32437539397651) (lf 107214866939962) (lf 32437539397651) (lf 32437539397651)) (node (lf 134702322458773) (lf 98418102820912) (lf 134702322458773) (lf 134702322458773)) (node (lf 117661972889752) (lf 7305604284502109274124) (lf 117661972889752) (lf 117661972889752)) (lf 3358995))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293661) (lf 7822176177757792567324) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665309) (lf 846775145766289422) (lf 103916399665309) (lf 103916399665309)) (node (lf 137454793089250) (lf 7674737328758622568468) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 10671480967) (lf 3506553) (lf 10671480967) (lf 10671480967)) (node (lf 1384489) (lf 6862999530218191224862) (lf 1384489) (lf 1384489)) (node (lf 12953526433) (lf 936838890433151012) (lf 12953526433) (lf 12953526433)) (lf 9224480056518695862450)) (node (node (lf 99516071190661) (lf 900827139132686376) (lf 99516071190661) (lf 99516071190661)) (node (lf 96768768655502) (lf 900825490133680192) (lf 96768768655502) (lf 96768768655502)) (node (lf 13893165199) (lf 6051225685288554807304) (lf 13893165199) (lf 13893165199)) (lf 16980484285)) (node (node (lf 1286173) (lf 1144024269602144328) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 1112477078017802248) (lf 1564851) (lf 1564851)) (node (lf 119860996178076) (lf 7674638245168773726220) (lf 119860996178076) (lf 119860996178076)) (lf 3195163))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 1335331) (lf 7084333436405832597532) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 846775146168942612) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8855504637150434525356) (lf 8707655920994969059354) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10805682313) (lf 963877532842246168) (lf 10805682313) (lf 10805682313)) (node (lf 101716705222821) (lf 6641611585233067819048) (lf 101716705222821) (lf 101716705222821)) (node (lf 12027736550504451858438) (lf 1112503468981616688) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16443547829)) (node (node (lf 10671562903) (lf 125357413204068) (lf 10671562903) (lf 10671562903)) (node (lf 12953460911) (lf 1144046258291196016) (lf 12953460911) (lf 12953460911)) (node (lf 5839151123) (lf 8707601867903835865096) (lf 5839151123) (lf 5839151123)) (lf 139654890127552)) (node (node (lf 103914386186389) (lf 125357412778084) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362543129) (lf 1062924286836965384) (lf 4362543129) (lf 4362543129)) (node (lf 1576329145255378974) (lf 5903651735997144842254) (lf 1576329145255378974) (lf 1576329145255378974)) (lf 3408169)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 2214846487) (lf 783720903363379224) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665754) (lf 846753703746043916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369789605) (lf 7674638246268285353998) (lf 15369789605) (lf 15369789605))) (node (node (lf 92919001325703) (lf 3408231) (lf 92919001325703) (lf 92919001325703)) (node (lf 99517413499043) (lf 85769960816668) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 936833392875012122) (lf 12819325087) (lf 12819325087)) (node (lf 16175177937) (lf 8707755003485306273824) (lf 16175177937) (lf 16175177937))) (node (node (lf 5570256915) (lf 954870333855924252) (lf 5570256915) (lf 5570256915)) (node (lf 130304007577741) (lf 9371810772940340330536) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712329) (lf 5239505895649074839560) (lf 1712329) (lf 1712329)) (lf 8255135803)) (node (node (lf 10268893321) (lf 107214464090164) (lf 10268893321) (lf 10268893321)) (node (lf 1482805) (lf 1135006070466150452) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 5682263784414951669772) (lf 5839052823) (lf 5839052823)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 855771900802187406) (lf 7379409283991684235292) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738221977629) (lf 693632411363393550) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175112393) (lf 8707583860102396117012) (lf 16175112393) (lf 16175112393))) (node (node (lf 17985404941) (lf 3359091) (lf 17985404941) (lf 17985404941)) (node (lf 3154452519) (lf 1026915283644481566) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238511067168) (lf 1112503467907874848) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 2007267) (lf 8707755012281399296048) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 107212987695134) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719375) (lf 837768498280611892) (lf 3288719375) (lf 3288719375)) (node (lf 1925339) (lf 7305550239107557474312) (lf 1925339) (lf 1925339)) (lf 1711436586065690684)) (node (node (lf 10404368998033204142098) (lf 107215269396544) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9002839869819446395028) (lf 630578722608611336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 745555) (lf 6493974566855176880140) (lf 745555) (lf 745555)) (lf 3178773))) (node (node (node (lf 738671712145571973) (lf 3457353) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10625756967207516225564) (lf 9297915703657241051164) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021021) (lf 936847138313863182) (lf 139100906021021) (lf 139100906021021)) (node (lf 200119438671981) (lf 6493974574551758274586) (lf 200119438671981) (lf 200119438671981))) (node (node (lf 13892968591) (lf 3375485) (lf 13892968591) (lf 13892968591)) (node (lf 26940786647049) (lf 8855401012569777553438) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 1112518861339328548) (lf 1728707) (lf 1728707)) (lf 8121131093)) (node (node (lf 7822122132367603810436) (lf 1080971124227833896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 1144024268058640456) (lf 1450033) (lf 1450033)) (node (lf 184724396580936) (lf 7674539163777948139528) (lf 184724396580936) (lf 184724396580936)) (lf 16980549821)) (node (node (lf 15944730714125) (lf 1135023667417153620) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564823) (lf 1112485874110955528) (lf 1564823) (lf 1564823)) (node (lf 138552693850268) (lf 8707709956493916209164) (lf 138552693850268) (lf 138552693850268)) (lf 3326235))) (node (node (node (lf 13355835527) (lf 3490133) (lf 13355835527) (lf 13355835527)) (node (lf 319523) (lf 810733701276532764) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 936847138716516372) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8523751527) (lf 7674737332057157451802) (lf 8523751527) (lf 8523751527))) (node (node (lf 14027071629) (lf 107212585238552) (lf 14027071629) (lf 14027071629)) (node (lf 12416524453) (lf 783718702192640040) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 1112497972228702268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 991351)) (node (node (lf 10671546503) (lf 878300895061114926) (lf 10671546503) (lf 10671546503)) (node (lf 11879686313) (lf 7084387489496965791790) (lf 11879686313) (lf 11879686313)) (node (lf 14295916691) (lf 8707655911099364409352) (lf 14295916691) (lf 14295916691)) (lf 16913400000)) (node (node (lf 88521223348365) (lf 1135033563021803622) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639513) (lf 1112467182681440268) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 7305604285601620901902) (lf 6913040483) (lf 6913040483)) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 2080563215) (lf 900814493675225112) (lf 2080563215) (lf 2080563215)) (node (lf 855787295844221082) (lf 1112497969007476748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16443547813) (lf 8707709957593427836942) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004101) (lf 3178861) (lf 13490004101) (lf 13490004101)) (node (lf 125905692598437) (lf 6641584558137745408030) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 792721498770374688) (lf 17114325151) (lf 17114325151)) (node (lf 132507057660081) (lf 7674638258362913259556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 85771236081692) (lf 14161191059) (lf 14161191059)) (node (lf 130304812884109) (lf 1134999473396580392) (lf 130304812884109) (lf 130304812884109)) (node (lf 2703450) (lf 6051162634893771505672) (lf 2703450) (lf 2703450)) (lf 16980598971)) (node (node (lf 10268876937) (lf 1135014320561684532) (lf 10268876937) (lf 10268876937)) (node (lf 93091568025198314593337380) (lf 1080969471202164800) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 6936642381429482881036) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 18144022470681) (lf 711654511084814364) (lf 18144022470681) (lf 18144022470681)) (node (lf 11658630518499585720348) (lf 720654009127665678) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 131956832239816) (lf 8707601874500905631764) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 11611119757) (lf 3506547) (lf 11611119757) (lf 11611119757)) (node (lf 11745435815) (lf 1135001674701570078) (lf 11745435815) (lf 11745435815)) (node (lf 12953575601) (lf 1112518861070893088) (lf 12953575601) (lf 12953575601)) (node (lf 2023651) (lf 8707800054874742849596) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840614172431630340) (lf 1135014319085289502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516143) (lf 1026919682630516788) (lf 516143) (lf 516143)) (node (lf 1712333) (lf 5903624711100845686792) (lf 1712333) (lf 1712333)) (lf 16980598973)) (node (node (lf 102815008792731) (lf 1135014321366990912) (lf 102815008792731) (lf 102815008792731)) (node (lf 516135) (lf 806225706286743560) (lf 516135) (lf 516135)) (node (lf 8255135771) (lf 8707583855704349605900) (lf 8255135771) (lf 8255135771)) (lf 3293461))) (node (node (node (lf 2617319431) (lf 3260747) (lf 2617319431) (lf 2617319431)) (node (lf 10805829785) (lf 864785696924631068) (lf 10805829785) (lf 10805829785)) (node (lf 106115557073053) (lf 1112518859862933518) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307900350637) (lf 6493992588950267789338) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 11879440525) (lf 3539325) (lf 11879440525) (lf 11879440525)) (node (lf 10920688686960707141640) (lf 783720904437121064) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 178127595175940) (lf 1112492473865175088) (lf 178127595175940) (lf 178127595175940)) (lf 8389566517)) (node (node (lf 7822230220957885309060) (lf 95669055479854) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 125355869110368) (lf 62126769446953) (lf 62126769446953)) (node (lf 16174948559) (lf 6936696422425988169736) (lf 16174948559) (lf 16174948559)) (lf 1040447)) (node (node (lf 33537319477269) (lf 1135024766928781398) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023575) (lf 891787500996575240) (lf 2023575) (lf 2023575)) (node (lf 8523620439) (lf 5682263785514463297550) (lf 8523620439) (lf 8523620439)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (node (lf 1017911383462019235) (lf 837755299040804892) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592287) (lf 1062947928283119636) (lf 4362592287) (lf 4362592287)) (node (lf 201219084517478) (lf 6936714450018637217824) (lf 201219084517478) (lf 201219084517478))) (node (node (lf 14027202697) (lf 878288799225069596) (lf 14027202697) (lf 14027202697)) (node (lf 12416524425) (lf 7379508369780556333096) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 1112503469786923068) (lf 1646665) (lf 1646665)) (lf 2089207)) (node (node (lf 18143619768341) (lf 900827139535339566) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686377) (lf 8855337970971087274030) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 7674737322161552801800) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 10805813389) (lf 138551552344184) (lf 10805813389) (lf 10805813389)) (node (lf 12953526441) (lf 720652909616037900) (lf 12953526441) (lf 12953526441)) (node (lf 15369789603) (lf 6493974567954688507918) (lf 15369789603) (lf 15369789603)) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (node (lf 105014166282395) (lf 8412499007516312977432) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004372998078618) (lf 1112503466565697548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913024071) (lf 6493947549655459119124) (lf 6913024071) (lf 6913024071))) (node (node (lf 13490266249) (lf 3309933) (lf 13490266249) (lf 13490266249)) (node (lf 125906229436549) (lf 756691606870229022) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738356162593) (lf 846775146974248992) (lf 35738356162593) (lf 35738356162593)) (node (lf 16174948529) (lf 8707709969688055742500) (lf 16174948529) (lf 16174948529))) (node (node (lf 1220629) (lf 878294296917508126) (lf 1220629) (lf 1220629)) (node (lf 1062952877965025420) (lf 837765199745728558) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925325) (lf 7674476113383164837896) (lf 1925325) (lf 1925325)) (lf 16846250171)) (node (node (lf 12416393353) (lf 954870335869190202) (lf 12416393353) (lf 12416393353)) (node (lf 103916265447573) (lf 1080981565830070358) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295834777) (lf 5903651734897633214476) (lf 14295834777) (lf 14295834777)) (lf 3244303))) (node (node (node (lf 172037) (lf 3293509) (lf 172037) (lf 172037)) (node (lf 53328528793625) (lf 6641584557038233780252) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187765) (lf 806234502782550030) (lf 106115557187765) (lf 106115557187765)) (node (lf 131956832010408) (lf 8707655917696434176020) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 148436083138566) (lf 3408249) (lf 148436083138566) (lf 148436083138566)) (node (lf 15503515811) (lf 783713203023888414) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 891811143516471332) (lf 106115557105825) (lf 106115557105825)) (lf 2056371)) (node (node (lf 99516071190675) (lf 878297596123529256) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524477583) (lf 864793394579767354) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679501) (lf 7305577260705321746440) (lf 1679501) (lf 1679501)) (lf 16980549869)) (node (node (lf 8043492070650799079562) (lf 1035937878545055816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564857) (lf 693629117391912968) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 7674584201973245181964) (lf 14698569883) (lf 14698569883)) (lf 3424537))) (node (node (node (lf 4764852231) (lf 3211601) (lf 4764852231) (lf 4764852231)) (node (lf 106113677893785) (lf 1080958479038808092) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905971885) (lf 1112479277846396948) (lf 139100905971885) (lf 139100905971885)) (node (lf 139104396091565) (lf 8707601877799440515098) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14026924169) (lf 878297595049787416) (lf 14026924169) (lf 14026924169)) (node (lf 92919941079177) (lf 900814494748966952) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687899719) (lf 1112497971423395888) (lf 56630687899719) (lf 56630687899719)) (lf 16980549861)) (node (node (lf 1677910023) (lf 107215270019136) (lf 1677910023) (lf 1677910023)) (node (lf 1369155863667154990) (lf 1080989266438127716) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5839167571) (lf 6493992579054663139336) (lf 5839167571) (lf 5839167571)) (lf 17114833089)) (node (node (lf 88521223397517) (lf 13087211616) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639465) (lf 936823497270362120) (lf 3825639465) (lf 3825639465)) (node (lf 6107619359) (lf 6936642382528994508814) (lf 6107619359) (lf 6107619359)) (lf 3227941))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 55528894308389) (lf 864776896805077020) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 1112477079225761818) (lf 8523341883) (lf 8523341883)) (node (lf 1648386740367179822) (lf 6936768493214165762080) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 936845489046913160) (lf 783712106397941788) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 19998916654) (lf 7084387486198430908456) (lf 19998916654) (lf 19998916654)) (node (lf 5436416009) (lf 1112503470458011718) (lf 5436416009) (lf 5436416009)) (lf 1693419988264583224)) (node (node (lf 31338296188949) (lf 1080971124630487086) (lf 31338296188949) (lf 31338296188949)) (node (lf 434227) (lf 95665565466670) (lf 434227) (lf 434227)) (node (lf 1745107) (lf 5682236762817187397644) (lf 1745107) (lf 1745107)) (lf 3514795)) (node (node (lf 12684861589) (lf 774704908015468568) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 738667308125552652) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 8707583856803861233678) (lf 1876069) (lf 1876069)) (lf 3326257))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 18144022454287) (lf 774711505085333528) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341787) (lf 1112485874379390988) (lf 4228341787) (lf 4228341787)) (node (lf 7852564517) (lf 8707601871202370748430) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268778631) (lf 3457381) (lf 10268778631) (lf 10268778631)) (node (lf 10773348927599102173188) (lf 963856088607408156) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953575583) (lf 891811142845382682) (lf 12953575583) (lf 12953575583)) (node (lf 7583965233) (lf 7674692299359418548256) (lf 7583965233) (lf 7583965233))) (node (node (lf 1543675923) (lf 900805696709787676) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577765) (lf 864783493874843688) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646791) (lf 1062963873282097232) (lf 1646791) (lf 1646791)) (lf 8389615675)) (node (node (lf 84122774184073) (lf 900827139937992756) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532083) (lf 8412553066105004310580) (lf 1532083) (lf 1532083)) (node (lf 16443416725) (lf 7305550241306580729868) (lf 16443416725) (lf 16443416725)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 7010483411371519295630) (lf 774706007795548188) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504349) (lf 666610813599121422) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108012517094375590) (lf 6936696429023057936404) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 954857689606422558) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 936836688792412192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 111830139851395718072385586) (lf 7674692308155511570480) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004497941) (lf 900827138461597726) (lf 29139004497941) (lf 29139004497941)) (node (lf 401455) (lf 95669055127598) (lf 401455) (lf 401455)) (node (lf 1695883) (lf 6051171642093026263048) (lf 1695883) (lf 1695883)) (lf 68727329366077)) (node (node (lf 50031738724379) (lf 1135014320964337722) (lf 50031738724379) (lf 50031738724379)) (node (lf 6936804533563976614036) (lf 114361222750288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14362935448) (lf 7674539165976971395084) (lf 14362935448) (lf 14362935448)) (lf 3391763))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293657) (lf 7895963154052764991516) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 891811142040076302) (lf 139100906021045) (lf 139100906021045)) (node (lf 1941613) (lf 8707754996888236507156) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3539321) (lf 11745222791) (lf 11745222791)) (node (lf 26940786663461) (lf 8855301933377975222302) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953460897) (lf 1112503468176310308) (lf 12953460897) (lf 12953460897)) (lf 2007157)) (node (node (lf 117110136316053) (lf 954870334661230632) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465417232526) (lf 105564659777600) (lf 104465417232526) (lf 104465417232526)) (node (lf 114363102445710) (lf 6493947543058389352456) (lf 114363102445710) (lf 114363102445710)) (lf 2072765)) (node (node (lf 18143888236565) (lf 116561319559252) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466535) (lf 806234502379896840) (lf 1466535) (lf 1466535)) (node (lf 138553096568988) (lf 8707655913298387664908) (lf 138553096568988) (lf 138553096568988)) (lf 3244315))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (node (lf 2617548835) (lf 7379481341585722294300) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697948) (lf 846758101792555028) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298240007368015970476) (lf 7305757414586021543962) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11879424137) (lf 107212585041944) (lf 11879424137) (lf 11879424137)) (node (lf 97318121808009) (lf 6862972514117985091624) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229559387742214) (lf 1062947930162167856) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16443416757)) (node (node (lf 14429659287) (lf 131954482970736) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607919) (lf 7084360467899201519662) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107586579) (lf 6936768480020026228744) (lf 6107586579) (lf 6107586579)) (lf 17047716032)) (node (node (lf 10537361557) (lf 1135032463510175844) (lf 10537361557) (lf 10537361557)) (node (lf 8120705081) (lf 1112518859460280328) (lf 8120705081) (lf 8120705081)) (node (lf 1576329144852725790) (lf 6051225688587089690638) (lf 1576329144852725790) (lf 1576329144852725790)) (lf 3424553)))) (node (node (node (node (lf 1161947396767268868) (lf 3424567) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 2214846479) (lf 810742501127651352) (lf 2214846479) (lf 2214846479)) (node (lf 105016045559963) (lf 891789696731340812) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307497681061) (lf 8707655914397899292686) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 110511187370119) (lf 3424615) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229436579) (lf 1144000075715575836) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 1112503467505221658) (lf 17114325179) (lf 17114325179)) (node (lf 16175177905) (lf 8707800039481580060704) (lf 16175177905) (lf 16175177905))) (node (node (lf 82814444134824463330082835) (lf 107212853477404) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915460010125) (lf 900812290893873192) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 5460866824533992112136) (lf 14027399305) (lf 14027399305)) (lf 17114833147)) (node (node (lf 88520954912905) (lf 1026927929504596020) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538930286613) (lf 864793389479493690) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419007622332438) (lf 5903624713299868942348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 855771900802154638) (lf 7895918118056491204636) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723839311925) (lf 806229005224329230) (lf 68723839311925) (lf 68723839311925)) (node (lf 16175112361) (lf 6493992585651732906004) (lf 16175112361) (lf 16175112361))) (node (node (lf 147336437276676) (lf 3391859) (lf 147336437276676) (lf 147336437276676)) (node (lf 6912548903) (lf 1035922482899238942) (lf 6912548903) (lf 6912548903)) (node (lf 11806208974138999439392) (lf 1062937480237834272) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 2007251) (lf 8707800048277673082928) (lf 2007251) (lf 2007251))) (node (node (lf 83417800140907063963435012) (lf 1026927928028200990) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154436111) (lf 864790096044884020) (lf 3154436111) (lf 3154436111)) (node (lf 1794187) (lf 7674485120582419595272) (lf 1794187) (lf 1794187)) (lf 1711436585663037500)) (node (node (lf 10404369013426501156891) (lf 1026927930309902400) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9002857884217955877012) (lf 1112466082901360648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007707) (lf 6936696424625011425292) (lf 1007707) (lf 1007707)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 10625756967207516209176) (lf 783720903631814684) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138605) (lf 936826795805245454) (lf 106115557138605) (lf 106115557138605)) (node (lf 200119438647396) (lf 7305631313796454940698) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 7600842271574514024582) (lf 3391869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31338833158153) (lf 1080950779504492574) (lf 31338833158153) (lf 31338833158153)) (node (lf 1859779) (lf 846773490995847216) (lf 1859779) (lf 1859779)) (lf 8121131061)) (node (node (lf 7822230220957885309074) (lf 107213658980392) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416622121) (lf 1144030865128407124) (lf 35737416622121) (lf 35737416622121)) (node (lf 184725470322760) (lf 8707556831907562078216) (lf 184725470322760) (lf 184725470322760)) (lf 16980484285)) (node (node (lf 33537051025429) (lf 117660831187030) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023615) (lf 846775145363636232) (lf 2023615) (lf 2023615)) (node (lf 6510305367) (lf 7674737324360576057356) (lf 6510305367) (lf 6510305367)) (lf 3490079))) (node (node (node (lf 13355901063) (lf 3539285) (lf 13355901063) (lf 13355901063)) (node (lf 811043) (lf 8412526031313100505116) (lf 811043) (lf 811043)) (node (lf 1564735) (lf 936830094340128788) (lf 1564735) (lf 1564735)) (node (lf 7584145455) (lf 8707755000186771390490) (lf 7584145455) (lf 7584145455))) (node (node (lf 14027202701) (lf 1135014318682636312) (lf 14027202701) (lf 14027202701)) (node (lf 11342749833) (lf 9297942731852075089960) (lf 11342749833) (lf 11342749833)) (node (lf 8486430125394151096454) (lf 936852081955274803) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1040503)) (node (node (lf 14429708439) (lf 878304193596047406) (lf 14429708439) (lf 14429708439)) (node (lf 12953460909) (lf 8855274920576303972398) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 7305757404690416893960) (lf 14698602707) (lf 14698602707)) (lf 3162371)) (node (node (lf 103914654638229) (lf 131950724448368) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526453) (lf 806225706555179020) (lf 12953526453) (lf 12953526453)) (node (lf 1594330349893869602) (lf 7674539167076483022862) (lf 1594330349893869602) (lf 1594330349893869602)) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 86440483642843358226989070) (lf 1026915283241828376) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1126004373065261234) (lf 936825693676134412) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 134706081079461) (lf 7674737325460087685134) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 92919001325701) (lf 3195245) (lf 92919001325701) (lf 92919001325701)) (node (lf 125906229469349) (lf 6862945487022662680606) (lf 125906229469349) (lf 125906229469349)) (node (lf 9371810785588751483038) (lf 806241101060374560) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1974481) (lf 8707655926492527198244) (lf 1974481) (lf 1974481))) (node (node (lf 10403111059) (lf 107212853674012) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580074636) (lf 1144006672785539112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695949) (lf 6493884492663606050824) (lf 1695949) (lf 1695949)) (lf 17114816747)) (node (node (lf 12416393365) (lf 1144021519816441908) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025198314593337364) (lf 1135012667535917120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150857) (lf 7305577262904345001996) (lf 14430150857) (lf 14430150857)) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 35736342749213) (lf 9371657643955939688476) (lf 35736342749213) (lf 35736342749213)) (node (lf 11658900736126696767516) (lf 806232303759261710) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 131956832239784) (lf 6936768486617095995412) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 112711552966797) (lf 3539315) (lf 112711552966797) (lf 112711552966797)) (node (lf 11342766215) (lf 1144008873956327454) (lf 11342766215) (lf 11342766215)) (node (lf 12953575585) (lf 806241101328810020) (lf 12953575585) (lf 12953575585)) (node (lf 2023603) (lf 8707800060372300988486) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840616371454885892) (lf 1144021518340046878) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 385039) (lf 1080962878159061044) (lf 385039) (lf 385039)) (node (lf 15906513101) (lf 6051198663690790535176) (lf 15906513101) (lf 15906513101)) (lf 16980599021)) (node (node (lf 102815008776339) (lf 954873085252239432) (lf 102815008776339) (lf 102815008776339)) (node (lf 516119) (lf 1112470480947937288) (lf 516119) (lf 516119)) (node (lf 1794259) (lf 6493992581253686394892) (lf 1794259) (lf 1794259)) (lf 3227927))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (node (lf 106113677910169) (lf 900814493943660572) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472877) (lf 806229005626982420) (lf 139101174472877) (lf 139101174472877)) (node (lf 139104127639725) (lf 6936714446720102334490) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026924173) (lf 3383707) (lf 14026924173) (lf 14026924173)) (node (lf 10920724715757726105608) (lf 810742502201393192) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1459221260487163908) (lf 891809487940640816) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 7852564565)) (node (node (lf 1237015) (lf 107214062059566) (lf 1237015) (lf 1237015)) (node (lf 1369129474381430824) (lf 131952938975328) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16174948553) (lf 7305631303900850290696) (lf 16174948553) (lf 16174948553)) (lf 17114816703)) (node (node (lf 33537319477261) (lf 1144031966183538774) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653869361316282518) (lf 1112497968739041288) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510272543) (lf 5903624714399380570126) (lf 6510272543) (lf 6510272543)) (lf 3326241))) (node (node (node (lf 22541666164743) (lf 3318163) (lf 22541666164743) (lf 22541666164743)) (node (lf 1351717) (lf 837755300651417628) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 1062930883906732052) (lf 8523358271) (lf 8523358271)) (node (lf 1648386740367179822) (lf 7305649331493499338784) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 14027202721) (lf 756690508633669660) (lf 14027202721) (lf 14027202721)) (node (lf 6789194545579406164104) (lf 810740298346299432) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416071) (lf 936857579513495603) (lf 5436416071) (lf 5436416071)) (lf 2023655)) (node (node (lf 13745439023113) (lf 954870335063883822) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174817457) (lf 9371846805035894243374) (lf 16174817457) (lf 16174817457)) (node (lf 5704933397) (lf 8707754990291166740488) (lf 5704933397) (lf 5704933397)) (lf 3260675)) (node (node (lf 12684894365) (lf 139651063988344) (lf 12684894365) (lf 12684894365)) (node (lf 12953526425) (lf 806232303625043980) (lf 12953526425) (lf 12953526425)) (node (lf 15772475619) (lf 6936696425724523053070) (lf 15772475619) (lf 15772475619)) (lf 3211569)))) (node (node (node (node (lf 1204363) (lf 3195197) (lf 1204363) (lf 1204363)) (node (lf 88521357582479) (lf 8855220865286147522584) (lf 88521357582479) (lf 88521357582479)) (node (lf 1548349) (lf 1062926485121556492) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 7674539170375017906196) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793297612932) (lf 3342701) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6641602578041397330052) (lf 9297915704756752678942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222010417) (lf 891800691847618592) (lf 35738222010417) (lf 35738222010417)) (node (lf 1007733) (lf 7674737337554715590692) (lf 1007733) (lf 1007733))) (node (node (lf 29138736029715) (lf 878297595452440606) (lf 29138736029715) (lf 29138736029715)) (node (lf 1062952877763625100) (lf 864786797510000686) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679499) (lf 8707493781512778776584) (lf 1679499) (lf 1679499)) (lf 16846119099)) (node (node (lf 6789122479188201341064) (lf 107214866743354) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 1144046255204073568) (lf 101716973625493) (lf 101716973625493)) (node (lf 14363033800) (lf 6051225687487578062860) (lf 14363033800) (lf 14363033800)) (lf 3260687))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 53330676293663) (lf 6862945485923151052828) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187757) (lf 1112479277443743758) (lf 106115557187757) (lf 106115557187757)) (node (lf 131956697792680) (lf 7305757411287486660628) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 148437156880390) (lf 3424633) (lf 148437156880390) (lf 148437156880390)) (node (lf 15503581351) (lf 8486285987109820284958) (lf 15503581351) (lf 15503581351)) (node (lf 12953559217) (lf 891802894159364132) (lf 12953559217) (lf 12953559217)) (lf 1859795)) (node (node (lf 86321931657349) (lf 878300894658461736) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015240155279) (lf 102266124894266) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480269) (lf 7674512142180183867400) (lf 15906480269) (lf 15906480269)) (lf 2072821)) (node (node (lf 8043618172539944263818) (lf 1080973874818842696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515687) (lf 1112473779482869768) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 8707601870102859120652) (lf 16846119067) (lf 16846119067)) (lf 3473689))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (node (lf 12953329821) (lf 94568469954588) (lf 12953329821) (lf 12953329821)) (node (lf 139100905971869) (lf 806241100255068180) (lf 139100905971869) (lf 139100905971869)) (node (lf 139104127590573) (lf 6936768489915630878746) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11879587983) (lf 878300893584719896) (lf 11879587983) (lf 11879587983)) (node (lf 11342766245) (lf 94569275064360) (lf 11342766245) (lf 11342766245)) (node (lf 1468229559387750471) (lf 936845484885434416) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16980549845)) (node (node (lf 5838675991) (lf 109964250415176) (lf 5838675991) (lf 5838675991)) (node (lf 1369155863667154984) (lf 1144039661221429348) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 6107603027) (lf 6936714436824497684488) (lf 6107603027) (lf 6107603027)) (lf 17114734785)) (node (node (lf 103914654638235) (lf 138551552344160) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 1112503466297262088) (lf 3825639449) (lf 3825639449)) (node (lf 8523571231) (lf 7305577264003856629774) (lf 8523571231) (lf 8523571231)) (lf 3309861))) (node (node (node (lf 9740205152082650513412) (lf 3228003) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10773132748219717271556) (lf 8412580074508629049372) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4228243487) (lf 806234503587856410) (lf 4228243487) (lf 4228243487)) (node (lf 201219084435502) (lf 7305703374689027883040) (lf 201219084435502) (lf 201219084435502))) (node (node (lf 936845490254889100) (lf 878297595318222876) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 19998916642) (lf 837761896110571560) (lf 19998916642) (lf 19998916642)) (node (lf 1477224663142154248) (lf 1062958370958917683) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 206716307161144)) (node (node (lf 31337759285257) (lf 107214061633582) (lf 31337759285257) (lf 31337759285257)) (node (lf 483379) (lf 8855464071760653877294) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 5903597691702104670220) (lf 14295916693) (lf 14295916693)) (lf 3547567)) (node (node (lf 12684861581) (lf 6641530511643681980440) (lf 12684861581) (lf 12684861581)) (node (lf 4228358203) (lf 806234502648332300) (lf 4228358203) (lf 4228358203)) (node (lf 7315693667) (lf 6493992582353198022670) (lf 7315693667) (lf 7315693667)) (lf 3375413))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 155655) (lf 155655)) (node (lf 34636831121435) (lf 6641584554839210524696) (lf 34636831121435) (lf 34636831121435)) (node (lf 67624193450011) (lf 846753699786547212) (lf 67624193450011) (lf 67624193450011)) (node (lf 13134604257418382426148) (lf 6936768483318561112078) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 11342520455) (lf 3506533) (lf 11342520455) (lf 11342520455)) (node (lf 95119098552483) (lf 963856090218020892) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 1112497969947000858) (lf 17114341567) (lf 17114341567)) (node (lf 62129722499121) (lf 8707709967489032486944) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 900827138327379996) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511117) (lf 864783495485456424) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512009) (lf 1062963869255565392) (lf 13490512009) (lf 13490512009)) (lf 8523833435)) (node (node (lf 10268893333) (lf 954870335466537012) (lf 10268893333) (lf 10268893333)) (node (lf 1466531) (lf 864790090944610356) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 7674485122781442850828) (lf 1761367) (lf 1761367)) (lf 3260681))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 720663361889681550) (lf 6420178592157042720796) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860085) (lf 806225706689396750) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175128805) (lf 7305631310497920057364) (lf 16175128805) (lf 16175128805))) (node (node (lf 147336437276676) (lf 3342703) (lf 147336437276676) (lf 147336437276676)) (node (lf 8412526040113757855876) (lf 963864888861179934) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806208975238779568160) (lf 936847139521822752) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2023669) (lf 8707709976285125509168) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 954870333990141982) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 1026916384095633454) (lf 3288719399) (lf 3288719399)) (node (lf 1794243) (lf 6493893499862860808200) (lf 1794243) (lf 1794243)) (lf 14020088513050675347516)) (node (node (lf 50031738707987) (lf 900827140743299136) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 630578718045208584) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14228717720) (lf 8707556834106585333772) (lf 14228717720) (lf 14228717720)) (lf 3490067))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 10625612834976808796184) (lf 756690505747988508) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 1112497969141694478) (lf 103916399599773) (lf 103916399599773)) (node (lf 68727060930661) (lf 8707800032884510294036) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745353871) (lf 3187075) (lf 11745353871) (lf 11745353871)) (node (lf 22542605918217) (lf 900806793335734302) (lf 22542605918217) (lf 22542605918217)) (node (lf 7121298999747529801888) (lf 1062939679261089828) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8389599349)) (node (node (lf 117110136348821) (lf 107213658783784) (lf 117110136348821) (lf 117110136348821)) (node (lf 855780697969049742) (lf 1080969475228827712) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 6936669400828223897608) (lf 1712209) (lf 1712209)) (lf 16980549869)) (node (node (lf 18143888236557) (lf 1080980471888609364) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 1112479277041090568) (lf 1466519) (lf 1466519)) (node (lf 138553096503452) (lf 7305757406889440149516) (lf 138553096503452) (lf 138553096503452)) (lf 3277083))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (node (lf 303139) (lf 8855220867485170778140) (lf 303139) (lf 303139)) (node (lf 9298023808194401632412) (lf 891811142442729492) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298226494919463764140) (lf 7674692296060883664922) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14026907785) (lf 1035935126880305176) (lf 14026907785) (lf 14026907785)) (node (lf 11879653541) (lf 7084333443002902364200) (lf 11879653541) (lf 11879653541)) (node (lf 127008023060679) (lf 1112518862144634928) (lf 127008023060679) (lf 127008023060679)) (lf 1135041811574325428)) (node (node (lf 10671546515) (lf 13087637624) (lf 10671546515) (lf 10671546515)) (node (lf 16174686383) (lf 7379508373079091216430) (lf 16174686383) (lf 16174686383)) (node (lf 14430150867) (lf 7305703361494888349704) (lf 14430150867) (lf 14430150867)) (lf 139654890127552)) (node (node (lf 10537361549) (lf 1144039662764933220) (lf 10537361549) (lf 10537361549)) (node (lf 3825541145) (lf 639588116323221516) (lf 3825541145) (lf 3825541145)) (node (lf 6510223393) (lf 6493947546356924235790) (lf 6510223393) (lf 6510223393)) (lf 3457321)))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 837764098891923480) (lf 4228128799) (lf 4228128799)) (node (lf 138001528627387) (lf 891811141905858572) (lf 138001528627387) (lf 138001528627387)) (node (lf 16443613413) (lf 7305757407988951777294) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778629) (lf 3457383) (lf 10268778629) (lf 10268778629)) (node (lf 99517413531813) (lf 1144000075715772444) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 806234503990509600) (lf 12819226783) (lf 12819226783)) (node (lf 16175177937) (lf 6936768495413189017636) (lf 16175177937) (lf 16175177937))) (node (node (lf 10134659219) (lf 1026927927893983260) (lf 10134659219) (lf 10134659219)) (node (lf 130304812884133) (lf 92367030583336) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399305) (lf 5682227753418909384712) (lf 14027399305) (lf 14027399305)) (lf 16980599019)) (node (node (lf 10805780629) (lf 1080971125033140276) (lf 10805780629) (lf 10805780629)) (node (lf 31339638464533) (lf 1135009369001033786) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134471) (lf 6051198665889813790732) (lf 14430134471) (lf 14430134471)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 855771350710796430) (lf 711654509474201628) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311901) (lf 693632415926796302) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369576617) (lf 7305649324896429572116) (lf 15369576617) (lf 15369576617))) (node (node (lf 10537246853) (lf 3424627) (lf 10537246853) (lf 10537246853)) (node (lf 6912598055) (lf 1080958479173025822) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 1062947929088426016) (lf 106115691421857) (lf 106115691421857)) (node (lf 2007219) (lf 7674737350748855124028) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 1080971123556745246) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 385063) (lf 900818893063913524) (lf 385063) (lf 385063)) (node (lf 1925259) (lf 8707502788712033533960) (lf 1925259) (lf 1925259)) (lf 16980599021)) (node (node (lf 10404369013426366930962) (lf 1080971125838446656) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 516153) (lf 806222407751811080) (lf 516153) (lf 516153)) (node (lf 745499) (lf 7305631306099873546252) (lf 745499) (lf 745499)) (lf 3227925))) (node (node (node (lf 1006706695) (lf 3195211) (lf 1006706695) (lf 1006706695)) (node (lf 10805829789) (lf 810742501396086812) (lf 10805829789) (lf 10805829789)) (node (lf 106115557138589) (lf 1112503466699915278) (lf 106115557138589) (lf 106115557138589)) (node (lf 1639378441600868452) (lf 7674566195271317061658) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9597722761) (lf 3416479) (lf 9597722761) (lf 9597722761)) (node (lf 31339370061833) (lf 86869472444446) (lf 31339370061833) (lf 31339370061833)) (node (lf 6778691657) (lf 846775148047990832) (lf 6778691657) (lf 6778691657)) (lf 8389566565)) (node (node (lf 7822230218758660702340) (lf 1135014319756378152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688745) (lf 117659287683158) (lf 62125695688745) (lf 62125695688745)) (node (lf 184725470445649) (lf 6051252706886319079432) (lf 184725470445649) (lf 184725470445649)) (lf 2089087)) (node (node (lf 33537051025421) (lf 1026938375871692886) (lf 33537051025421) (lf 33537051025421)) (node (lf 1368215) (lf 891787497708085256) (lf 1368215) (lf 1368215)) (node (lf 8523620443) (lf 8707754992490189996044) (lf 8523620443) (lf 8523620443)) (lf 3178785))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (node (lf 11208532131) (lf 8855247889082935050268) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 1112503467102568468) (lf 4362592315) (lf 4362592315)) (node (lf 8523751471) (lf 8707800036183045177370) (lf 8523751471) (lf 8523751471))) (node (node (lf 11879587977) (lf 1144021517937393688) (lf 11879587977) (lf 11879587977)) (node (lf 12416589993) (lf 6862999535715749363752) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 936852088599216188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 974951)) (node (node (lf 14429642887) (lf 878307492130979886) (lf 14429642887) (lf 14429642887)) (node (lf 16174686381) (lf 7379562416274619760686) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 7674692286165279014920) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 10805813397) (lf 131954482544752) (lf 10805813397) (lf 10805813397)) (node (lf 12416622761) (lf 806229005090111500) (lf 12416622761) (lf 12416622761)) (node (lf 15504023779) (lf 8707556835206096961550) (lf 15504023779) (lf 15504023779)) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 88521357615255) (lf 1080958478770372632) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150620029082) (lf 936847138179645452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008066820260004) (lf 8707754993589701623822) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 11342651529) (lf 3244397) (lf 11342651529) (lf 11342651529)) (node (lf 125906229502117) (lf 7084306415907579953182) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 792721503333777440) (lf 1581121) (lf 1581121)) (node (lf 1974449) (lf 7305757420083579682852) (lf 1974449) (lf 1974449))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 14161240211) (lf 14161240211)) (node (lf 1062952877965025444) (lf 9372080988917983051816) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679555) (lf 6936606350433440595976) (lf 1679555) (lf 1679555)) (lf 17114816731)) (node (node (lf 10805780617) (lf 878307492936286266) (lf 10805780617) (lf 10805780617)) (node (lf 93091568007182266614972436) (lf 9372026958916594040896) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150809) (lf 7674512144379207122956) (lf 14430150809) (lf 14430150809)) (lf 3162383))) (node (node (node (lf 106501) (lf 3227973) (lf 106501) (lf 106501)) (node (lf 53328528793629) (lf 774711505353768988) (lf 53328528793629) (lf 53328528793629)) (node (lf 11658900734477227950108) (lf 720654013691068430) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1080990369708572840) (lf 7305703368091958116372) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503532199) (lf 6862972508620426952734) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 846775147242684452) (lf 106115557171361) (lf 106115557171361)) (lf 2056419)) (node (node (lf 83418980840616371656237060) (lf 107213927809064) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3154436111) (lf 98967590207540) (lf 3154436111) (lf 3154436111)) (node (lf 14027432077) (lf 6493920521460625080328) (lf 14027432077) (lf 14027432077)) (lf 139105067180221)) (node (node (lf 120409073901723) (lf 963880284506996808) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123072213014) (lf 693629112828510216) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 2056411) (lf 6936714439023520940044) (lf 2056411) (lf 2056411)) (lf 3375385))) (node (node (node (lf 1543626759) (lf 3342667) (lf 1543626759) (lf 1543626759)) (node (lf 12953329823) (lf 963864888726962204) (lf 12953329823) (lf 12953329823)) (node (lf 139101174472861) (lf 806232304161914900) (lf 139101174472861) (lf 139101174472861)) (node (lf 139104396091621) (lf 7305649328194964455450) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805698697) (lf 878288798956634136) (lf 10805698697) (lf 10805698697)) (node (lf 10920724719606218145800) (lf 837764099965665320) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 178127595274244) (lf 891811144321777712) (lf 178127595274244) (lf 178127595274244)) (lf 7852564533)) (node (node (lf 1677910035) (lf 107214464712756) (lf 1677910035) (lf 1677910035)) (node (lf 11216124835161333678120) (lf 11543707744) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1080978823360118984) (lf 7674566185375712411656) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 140204511772862)) (node (node (lf 33537050976269) (lf 125357412614240) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515577) (lf 936823494652878856) (lf 1515577) (lf 1515577)) (node (lf 8523620383) (lf 6051198666989325418510) (lf 8523620383) (lf 8523620383)) (lf 3178789))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528088969251) (lf 7379562406379015110684) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228341807) (lf 1112518860265586708) (lf 4228341807) (lf 4228341807)) (node (lf 201218144911406) (lf 7674584212968361459744) (lf 201218144911406) (lf 201218144911406))) (node (node (lf 792721504878035080) (lf 878294296783290396) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 163831125229602) (lf 810740299956912168) (lf 163831125229602) (lf 163831125229602)) (node (lf 4899528713) (lf 936857586157355078) (lf 4899528713) (lf 4899528713)) (lf 2023639)) (node (node (lf 18143619768329) (lf 107214061436974) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320616) (lf 963865984212058158) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 7852433429) (lf 8707800026287440527368) (lf 7852433429) (lf 7852433429)) (lf 3318163)) (node (node (lf 103914386137229) (lf 1144052856904466556) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416524441) (lf 720652914179440652) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 7305631307199385174030) (lf 15504007331) (lf 15504007331)) (lf 3260721)))) (node (node (node (node (lf 1597579) (lf 3244349) (lf 1597579) (lf 1597579)) (node (lf 105014166282383) (lf 8855301930079440338968) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026805) (lf 1062947927746248716) (lf 35738222026805) (lf 35738222026805)) (node (lf 13208400238163494748198) (lf 8707556838504631844884) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155211) (lf 3162479) (lf 1155211) (lf 1155211)) (node (lf 8412526040113757855906) (lf 783720903766032414) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738222010401) (lf 891811143248035872) (lf 35738222010401) (lf 35738222010401)) (node (lf 958515) (lf 8707755005684329529380) (lf 958515) (lf 958515))) (node (node (lf 46730922074131) (lf 878300893987373086) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488437388) (lf 900815594529030190) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695939) (lf 5460875831733246869512) (lf 1695939) (lf 1695939)) (lf 9372081034554964132026)) (node (node (lf 1269787) (lf 1026927929907249210) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 98415686901772) (lf 103915996881045) (lf 103915996881045)) (node (lf 117661972889752) (lf 6493947545257412608012) (lf 117661972889752) (lf 117661972889752)) (lf 3293455))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 35736342732825) (lf 7084306414808068325404) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187741) (lf 806241099852414990) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906726115) (lf 7674692292762348781588) (lf 15906726115) (lf 15906726115))) (node (node (lf 148437157003279) (lf 3449251) (lf 148437157003279) (lf 148437157003279)) (node (lf 15503515783) (lf 8855220868584682405918) (lf 15503515783) (lf 15503515783)) (node (lf 12953559201) (lf 936838887815667748) (lf 12953559201) (lf 12953559201)) (lf 1859763)) (node (node (lf 99516339658901) (lf 878304193193394216) (lf 99516339658901) (lf 99516339658901)) (node (lf 855780697969049742) (lf 1080966176693944378) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448519) (lf 8707529810309797806088) (lf 14027448519) (lf 14027448519)) (lf 16980549821)) (node (node (lf 8043618171440365453450) (lf 109964249989192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515671) (lf 720650710592782344) (lf 1515671) (lf 1515671)) (node (lf 16980287645) (lf 6936768482219049484300) (lf 16980287645) (lf 16980287645)) (lf 3490073))) (node (node (node (lf 4765048839) (lf 3260753) (lf 4765048839) (lf 4765048839)) (node (lf 12953329817) (lf 1135001674567352348) (lf 12953329817) (lf 12953329817)) (node (lf 139100905906333) (lf 1112485874916261908) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298240007368016167116) (lf 7305703371390492999706) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14027071631) (lf 878307490654584856) (lf 14027071631) (lf 14027071631)) (node (lf 11879653543) (lf 94569275260968) (lf 11879653543) (lf 11879653543)) (node (lf 1468220762355195910) (lf 936847140595564592) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16980549813)) (node (node (lf 5838659603) (lf 116561320181844) (lf 5838659603) (lf 5838659603)) (node (lf 11879702701) (lf 131952939040880) (lf 11879702701) (lf 11879702701)) (node (lf 5704933395) (lf 7305649318299359805448) (lf 5704933395) (lf 5704933395)) (lf 16980517057)) (node (node (lf 10805813403) (lf 139651063988320) (lf 10805813403) (lf 10805813403)) (node (lf 8120639541) (lf 1062924286098300936) (lf 8120639541) (lf 8120639541)) (node (lf 8523538463) (lf 7674512145478718750734) (lf 8523538463) (lf 8523538463)) (lf 3326245))) (node (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10773348927599102173218) (lf 900805695434719260) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8523341855) (lf 806241100657721370) (lf 8523341855) (lf 8523341855)) (node (lf 1974385) (lf 7674638256163890004000) (lf 1974385) (lf 1974385))) (node (node (lf 936845490254889096) (lf 878300893853155356) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 163831125229602) (lf 837761897721184296) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027399367) (lf 1062958375723958342) (lf 14027399367) (lf 14027399367)) (lf 2056315)) (node (node (lf 31338296188937) (lf 1135014320159031342) (lf 31338296188937) (lf 31338296188937)) (node (lf 417827) (lf 1080959576134516782) (lf 417827) (lf 417827)) (node (lf 14295916693) (lf 6051171644292049518604) (lf 14295916693) (lf 14295916693)) (lf 3383707)) (node (node (lf 6936696433977169445004) (lf 7084252369413516525592) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124059) (lf 738667312688955404) (lf 4094124059) (lf 4094124059)) (node (lf 6778806309) (lf 6936714440123032567822) (lf 6778806309) (lf 6778806309)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p42476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1702820c603207f134c7848648a07b15cc81b503b89ea40d601b90350a9940e603d8789904a1e2281bc58702e2167a81ac85b20674064053503189f2153244dc8751136193a817c0551f553b961db86a51dca202a153c2eb07a90a7e1538013053d40b611083d4a05716d4361502985e60f527fcd02903aa3fe2814cdb1039e393a813c7770f91204e1db8831102540960b885a68f8723243e15023808e0a8a810c3f3098d3b262d3863d1d9218ca80fc63d0c7617bc312501d80860bb4153501b8f064066464878ca02f132c2984fef8ae6169a762c3851d893ed610c8fb48fd33fbc3f450159fa6171a805c485201608b2809c3f520233fd40ce4417870a122c20b500f926e256c1a68954a01b0e1420b500b877e131a804c5830b81401e3e982468f831f0409788c70f554016250835a911b22fc44647fb904a1fea801c5670d8540060598a16915b22b43524fff835e002c17e4ffd808a078408881509ff7006415047cd90f61f327fcc1c91b493fde1008fb89f8b07247e248958392074c70e47ad912a232442d408391921eb2040c083000202027fac3cb098d3d5634a8f548f5f22dc3d74ff3820e06ba7f8c8bd10ed3fbe46388329fdb0acc1a04415870a10527f5c6950aad3fa61238fe78f82231c3e74fe583ce3f8e2dc85c68fab20943ea4fb981423ee27f0c4a104953f7e21182fa9fbb0c6c1504fdb873a0f527ecc10702593f5e01185309fab05c40a54fd38e2610527e8c4cd0d853f3e191835a903b232440e4fcd87ea131a7e5c4350fd2231c40d4fc9873a053a7e3cf011125228e2998f549043228c4104fc587fe10d27e1c8250f293f060b8807a9f7f073c05547d391461f4a7dec7f506b53eee3f488c70fe53ee6066806102013ede0518fb582223c5a7d9c31b05393ec60ea80aa9f5f00ac0544aad9546139c5564fad87160a8a7d5c02b00f93ea60e38f93020e3d823e3c8a30f8d3e9e2c181fb0b891cce399873f0d853e967cf80a89f4712d426183d49f430e241c380269f3f3b443254f9d859609f27cdc2c306b91fe643a87f89f3300dc7af4f97803a004429e80b69f2b0bcc0c8809c9f2700cc0e880a6888300cc0568ed10c91104e43a889a874f0e1422083a9074e104c024828b0222009a7c8c383027e0fc41d44f8f80f63e363cb88c70f013e2e1df83bb045d3e2642b85129f0f20d442d4f85806e02a47c1c54b1f031e5441288629eff09742e34f7d81521e3c03e8785916e1e127bdc6890cbd3de63cc8f77919222527b6c2311eda1a5428e809f0a4a02847bac5570a1a03da7b9c2ed0539102e1be81a108153dc61be840a9edf0efc1dd82249edb08c404f80a101f93dae2d7821103553da608381aa9ecf3d740544f658f3220d646488349ec71e2c0534f6183563b5c3c54f5f814e13447aec795104a20f27adcedb017520be417883111a5200645f88009eb304a41ca481591aa205237ec6eb0df93cfe79f83949eaf149428e8f558a16155a7a9c37b1dc31b347704f51832e09827a0c57b0d853b8637583df1e810d2624882b30691201e16883b71dc21f823bec77d100d0e561bd839490cf233c4334f4f9b5e13d46d847bf870611441f686df07511dee37587bf0ef6230c37d4f4d9e8a0b5a3f3c8a90fcd3d2e41588bd917e22f27a4c1831e8f3c9c46143ad87060eb2455c0a3070a22aa7a2c7e7115223027a1c38307da0ea27a0c6fb07263cfe3ff88ba8457160c0a84227844e0f2c1154f3d8ab61dec43585789e7709243c688c90fa13ce63be882e8f771eec0c148ab8902104a447c8a9111d1dfe3bf88ab0d491ffe46787fe90131dfc40483b69e6f20ac3f2c8bf0fc9222646a88889e6b06041db8ee10f6d1eee3dd88bf10553cce35d83d49e630f9c16b81830fce22a43de4f2f8dc60eaa796c5111e57065c04e4f2989ea2f42793c77b0f7d3c9627a8d609d8f0e147634f23870a1bcc38c86c2868b1bbc2f583449e430e0c1d343ab87060eaa78fc19301393b1e38c8ec69e3b222446a87e09e37346c27a8d18868b136c30f434386860f241a242c184de0b0278cc8390f63228c3d84f178b7206ea78ac21b042e06fc789c385082a1ac41ea43a587060e92788ca3f15e2109457d4419870a1c4c20c4f0f870a104a786c47109560edc77088269e17130425983d49e13225c41bc8b7106d13b626484ec9e0f00d4782c0a91e070d643c688c90fe93b261fb8ec89dff3bfc780c8c70fd13bfe3c5883309a215cc05681c30b913bf605487738f1e1dcc41b84d29df7180c26947ef8c0600f426947778eee1fba77cc18d02913bde01e84d305063bd641d87dd90ea1f72779c54106913bc63a386c28fd723243f54eef865602f2776c0bd1da73b4c3f54ecf806a3b3c0544eeb807a0b2c27b8ee980aa01f2773c32505f13b9646788ac907f231c41f4ee38d061922770c8d510113b7e3f488c70f153b7602d80bc9db71e2c76cc8c70f2d3b5e46387c09dab1f0c769c8c90f313b4644d88750f253b3e14087db8f1e0ed645b87da87630ec41da84a69d9b1b44394487990f621e2765c139027a009a764c6f5056e0f52763c48d08353b162468719082d3b0e239823d09553b063798ebf857a189275ec59302ca169a75dc5eb0c0d3ae61b58eb781660c7a16fc2ef05be0f52148c3d9083e1292143c2870522009a37cc6eb0df1) (q (ReplayFast.packedGroup 6 0x4174733513b84e218842fc513980420a8288dcdc91c22446c75751378d1a44d630882e70c79414682883a8a23f141488f51338716054e0a98011029944660278323223202f2895c7350d85447e6e48d6f223e44ac7085131911621d4303512f8a72197c80bc7470e6a40ac80b86c2a2573abc02a802b01ba3a94895911d1d3144ae6798cef105e44148928eaf09e644a42da85b91cce44ac71f80490b06063c0a5810f225b164c2d0512b8a72072c7cc85730e82172a894c5390b8e170c3a387350ae615ec26886c3106618fc138883f224f44342fc51258a72183c304902b0b8e170c39a8f40a24712244185039a13a399a423d039108d448680d80a6a23f3abc88d8dc8a23b3bac80d8faea23735bc87891198f3240647d75117919a1e2a88ac53922271d0432f51118f261e2c3bb8ed911a943de01a826721ed443e3b68f62a21b1864270510b9db602b2884c76b0ed21c343ab5107891a1c643ab5105905e0974881c68922031d043b550ff916a1e2a87ec6071106213a87dc515111f148c33147b5911e1ed287ccedf05f143de056879321eb1ddc77350f39db243c619a8edca1df20e43d88134a1db015427b8779107a1342875d06d09a143a62d78f890f9606aa873c83d1f86029a872c4d1107e20ca871c68d0c22198a831c26320c543862cb84eea1bf15cc09750dd808a054286dc18f0b4d1f7e301810704ce144c7c488110f8e1f7c41b81ab050604ac26b50d98f8e144a86bc71d082d435676c80baa1a71e6405d50d1843622bc0df50cf8e421932091c7d9106a1dbc141812309ad43360608ed305f1432e13382f8a193019c01350c78232009a862c67f0c91430e2cb84eaa1830c8c85fc80f0f3202f285ed06d09a542ee1918eed20ed42e627b84d0a16f202c44948b78bae19e2417c8b71b9220bc85ac0d11c2142ce17c90b18fe23e22417c8b71b923acc11880e31ade42c419588b30f321e7c7bb86830c961924367882ea16322dc6e480e91d4942be28885a6a15b21fc44550ab866a0be2854c54300d60c8406650a784de009a852c1d92109428e79c86a4a143229433b509f8cee2294422509d822206ea84dcd6f213300ac05350979ade424e02780ba916f41fc45b8eb30d06424a84ac04f20b9424e752878b1db203740778e111ade42460279068a11f09e43b6508d809e02f2845c80b0f1541ae2ed880a916f22dc708906b1f5e035c6b7506ba0d63acc3c984130462192c32486cf064a20be45287f906b60d6433c847507c21c04253882f0e5142262a1806b019922de83f88b7040241ac843c78b1db241e2842c111029522de45b90838f32406483f507d842241e245bd07f210641ac45b87930ff241f41ad84971ea1420e8359081916635ba83fc037015141f6191906aa0f702a400080bca0f30c8c05f507786460bea83ac8c91d5d41ce176809ca0e31c642468414a0af08447b59047800e02ea80ac32b0cf13f4e28284ec9f6b041c7b54f95902615d43524f618b5e202a78ac78b1db21e4c3bb8ebd8646235605e88cf80120be2466ced911930c8c76e48c78b5e221245fc87d0e5122de0f78e3f0066070c82b48b59db222ce0278eee916300ac82348af870a4052456c0a31e2922a601b8efc913f1bdc75e488580663d8243dc0411f29187e377861e8df71bac37d458d8de216321c9c37b07250e5e1bd8396852311bc148485183b23ed2418c3851fa51e9641887a4903320c440c4825917e21423d4c8bf0f511de641287788fe320943f847df904a1f7a3e5c8250f951e8641287a0901f2324407476f91921dba3ecc8c90fb11e9e43d87a690d721ec435488391522212425c8a9109521fe46788ac8eeb233c3ba487d919e233243ac8cf1105043646a810c904721d4411484d916e21320b0c8b702c11dc645b8770908722dc421480b918e202a3b6c8c70ed921c6463889e90ab231c43846a5916a1a92429c8b30d49214645786a4909f22c435245ed90fe17b2426c87d0bd9144e429851290232144289480f909e144a406c8550a25202e4268512876f20441db47b5901e0eda3d4c80d076d1e8e40583b682c31ed40b0410d8f4604323d3c7a702191e963d4810c8eeb1e94086400d8eea00323b7c76f00191de63bc800c8ee31dc4006476d8eda003278bc0a31e2d06f605181bc8373028c0dc41bf814606fa0e0c0a3038113c626484f089d3132427440cd8142033220dc38508351d5e37987568377028c0dd4571899615c205bc09f016d04661c4811887530e0c1d44ebf8dea3afa312c6f50c4913be26484ee89d7132427545f9899a17e2139c38704e5164e37b8592a0d73a9483580e91b9141be2b985c2a0d73a9406e906a9ec3072c0838f61015941ae75280ef20d63842836c8350f0541ae6b787978056013c054878b118e1e5c834c3350179419e31086c2a0a7414c268506585ce0a82815c5b72055417e82f80a8a0c717ec15050618f1a1e6282fc78b118e1e5c82ec21101753ed60508fb4a0b7145429085c2a0b30cec16048a590ea229282bc1df1cce415605687958f2a209442bc8570b5e144a3c6c8c90f19414e093807aa0a30124150504f80b61e0c3cc884100f601f405d80bd09be057423e82ab208d413601b86031df91e363c680a8a097018c03283d4a09314446b750479f5601ec403c3e7100d411639090438b52) (ReplayFast.packedGroup 6 0x3f061798e85232e169c0038fc0a333455c757814d1c2201ac2a184eb0b2213240508dc905e63a146778cf31d3246640e181c703a2399c71f85b90b060124088909d0296009c111819504de0f528cccdc91d32455c757814d1c2201ac2a184eb0b2213b401582f31d0a33bc6768cf119e63e6405385730f161e3c3c886231dae1e143d788370fa6134c36a9195000e014402991971cce466471f804903ca044478b814b044606541ea519982f204b404083db07261ff440188090fce083c168849b048d465e10485af03554656812807aa2af13dc8ab51938c9a461639085c0a2af0bcc7428dc9029a38448c2911d209a3a94759868d0a72455c02a802b014e1e2c3c7883f0f0a20dc81784d3058617ec8868636a30b053470880a11b920bcc7428cef19e63a648c28e670b72464c0e181d11c7e160c0248111213a052c0df8151044608840ca83a307aa01a413780270996133428b86c30e2617228c9c05500560bcc7428f99014e15cc3c7878520ea01ec71f81712323012484251859b92015401582f31d0a33b467881c71f32029c3c5878f1f8620fc3c2883720ea134c36a91851d6617f48c68f88a243074489090749f9306547e450978c4a18d2816c2232059081e1039096a31f06fc1118830a31b16c42d9918b8af246264358852a303452429842079ade05347088dc905e63a148c08539040e455e0e181c703a2399c71f84078b720b1e088909d0b0606fc1119156840f35bc8c0805509e6372401582f31d0a33b46788f99014e1e2c3c78ed7107e1e1441b9075205e01ec26983e702ee1b548c285ff058e09dc3b6855f0af221943bf810d101216cc10384070359461636a864509be13842ad85eb0af2181c4418868a30313cc1798e851b92053470880a119de33cc75991810386071c0e88e671c7e16e4088909d0b06088c110904d1d3201240a5819507aa170c034826f0a2e009a8c0cdc91d660154279802b05e63a146768cf1014e1e2c3c78fc3107e1e1441b90751f32134c36a85fd09be156c2bc88650efe16b47c44fe79fce09228bfc04f213545ce0e083fb1dbf0bf476f80aa90933b4c05f414d85e602e442491730386372474281d11c7e071c73385b902223c5c8ad81bf0916160c11683bf030e052c0a680491e4145ce8bf8dc8a2e33b64106915ca2d71f4c3ce48499b9245cc0278d6f05e63a1442490498386071c0e891711ccd21266e4904922d63acc8c082f31d0a45cc026820d009e35bc02b8059000e00dc6768cf1014e1e2c3c787911db21ebc3e980bf09fa212419583391d4a202417891851c7e461e0208f1ea30b05ec12383d9025942160f29084a307010c04e82e501f946068b9804f1ade0bcc742904d1d32010c8bf81c3038e07447338e3f022245b28bfc2f31d0a08348bec037014e1e2c8bdced922b945ce01b9173015145e603783d4a2ef081405d5175820e04ba8b9c78b1db20bcc84d8e84a2e338fc8b7c111008245b62c18193029545ae6e4803720c245a61798e8522cf016c84d516580b608140e3910ba21602ea8a8c1c322a1458e3368648a2c3186431c515f85da18e288cd1191f25457619a80bea2b714e43a385850b9145661798e85040208147db8e66a2af20c42e45049a09237228aac5c9037e454e2458830a2a300dc0539119a16a1e2a882c1c3015542d676c909b841a02ea824d049212f14147575083809e01ea82ec773014d412602d904920ba425c71f90832071425e27982f31d0a00cc2888d6f20eb05e403d505d85e63a143c1878120323b647c98e3f20730bcc742905d017608041029038a09313cc82481c300b60bcc74280730056426c3c5878f1db21e1484b807b040a05e473381e51c7d20be407879885e70bcc41790b4881310142048ee4823b099c13e811d0ee120be417910505e6420474c9075222f1e643f590aaa10314f41888047016d41d617980e91d4a038c84042f3a232065c17948ad8f621e42179d11905e6035c70842f3a23222b46e4803720ea0bb4054878b1db21e4c3ee82f30586160c41785391d3244140a9838b1e4209f43a3800920ba1722456d11920ea0b841798e3f222e3abc6e4803701521e2c76b882f0a7237248828cef19e644948a18e670b72170c2e385810af61cd436191490c4217e401088ad1e2d445e88c80ef1d4a372401b9116a11f423c09a5075a23245440778ea51b9200dc054878b1db2454c02090750139454e6e4911901de3a9401b80a90f163b648a9907580ce41d28a9d11922a238fc04e80111b9200dc054878b1dae20bc29c8dc9220a450c73385b921a23c5a442c211110945462889118a29f084405f514d8512009a8a5c1490dca052a8a4c6410c7e1b0a8a3c14902961b9479051458dc60eb28a1c10703963daa894c2011e2d447e3a08664a22f445c05450ab84ce42aa88ccdc91ade447c8949118a26744cc13e5129814244144178cef19e614e489484c90a8601ac27684eb0c42163c8a1902b0e8e16042e551438a7214c42e386411de1450681586c30c8214c2894c82f01ba3a94015910519de33cc757805509ee447474c8611225216a4845d08b1f5d44fe2fd84d2a237203c43951199b92384488f8d6f223644fc88c8ea4a27f20bc29c8d6f009e44146778cf30d1a44947d7878b1db241742e185c70af6160439a86c3227b1884319505d8b72))) (q (ReplayFast.packedGroup 6 0x41f413c85a90b5e0b1c73352058412289a901d07d01a60532900c14d03f209e28fbc32523ed47fe389900ca3fb42dc6e451f79f121f2c3f891f6a3f73bd414051f99dd6180c85e51f7a3ca06aa8fad0b70c9141f60a6853b20f947ce01e860309ad47c602d80baa3df164427551ed8062134403d85731fa94566179820d1d0941f68f6814d04f2384483e8e6703c2039475281110b7206fc1fd91590f321fac83b5159829a07848ac9078a0fb09e40a6804503f241f43cc87c31ed6040c8b6507d829a039483e8ea4a3db38440a68279008a0bcc7428d6f0062013c84d87990fb220d48f68e6703c202dc07f830306163a6475982670c061dbc26b919d8ae646728f6ce111ade0bcc742804f21361e648eac5af101d44be14b8f2084f3053489780cf029a14ec70882f31d0a08348f78ea523aa399c0a681e70b720cac05f87990fd641bc13c800923d909e613c800b219947be89780e5029947b619182f8a3d706fc8a981ba84f30534897803f1c7e00ec04188350ede04d426b8263071609e42fd8e9923d30bb415151e78a7605328f2c00b05f1478e1ef86faa3c30f3c1a051df840a016c05d87990f8646ba8eec1e70b72475e8ec8530a3a7099c3b751c7a3ae04ba897d1c723a601ac2a184c9029a14ec04f8cef19e6475473381e70b7214c489784f323b713b427586210b1e47662e385c30dba1c3c36151d7800e01ea897d1c7029a14ec8ea8e6703ce474c2dc85430992027c298912f018e05340698ea50a0a0c94532512f80d6150c89781bca3ab38fc1798e85235e215e3e58856a3a73abc1798e851ade13dc71f8055007641d43c188350f86053429d91af1cce079c2dc91d18b86472e2b984d0a38f35bc8e58011001e38448e88eaf029a14ec02782f31d0a38fc0bc803b19de33cc8e38e6703ce16e478b81bf0402122c849879b0f0a01ec27985c30b8e08b42bd85810e261644361862109dd474602782f31d0a38fc01d814d09ee46f483a8e670f02079c76c8f170402424a8e5c14d0a76472a8e7c67f0c79473624581bea39735bc708804f05e605348e38e6703ce02dc07f83031d32472619a8eed9dda42aa8e3c2f31d0a38fc0838205212647163cc87c31ed5470e43e8726a38342ac7698edca37f19dc452879ea37b00b402790750f023b648bb512f8e3644bc06651b9840a424a869c10307f606fa824c05b040a1dbc8694dc98c063b8a103c2671dcd05366e4820705e63a14824814c9e3f20dc268414d9b923c7c87b814ca0530b8481451b18336062c1ea414d840e053470880d91d4946a626b857323253f761f883a89e3f081c74c8043029a384403091a923623c7c7ee51b7819a16f4897c48908293f761798e851b9238fc7c9878f0f5e1e4c3bb81d1029a38441038e9901b23a9401b804300c202846778cf305da02740b8818b03363f7430891b3236e46e426685290d1244ba8ddc4cf135946e60a68e11040e018405091b4a36f081c021814d1c220184050851f236b009c8b9c2631dcd3f7610382ed0b720bcc7428dc91c7e3e4c3c787af03a2010c8b991b31fb945ce10382ed1b920bcc7428e3f03a2010c30983a9236a45cc7d951b580423eca7eecfdd22e705347088dc919de33cc131826f07aa088c8b951b38042040c151838b025946c674c91a92362081c021814d1c22018478fc2ed1e3d46c61798e851cce37240e38037014e1e2c76b8e3f235f041c8cb51ad8e82171a8d5c57f229146a62888206a34f161c26e51a583ca468e08881bea34314c40df871b0829467e123820101994676081800b02a20e2c14151578cfe18ea175c28d004d081e1038d6f029a38446e482f31d0a33bc67991571d5e150c03584eb09da164417581c3038e07447338e3f0b72160c84e82230c460f540ca85a685d735bc10391571d5e13240a68e1100d6150c275858f0b2213b46e4802b014233bc67980a70f263f0c31184130fba215c73385b905d6467475985390a62452413390f70c1e1d1c2c086e71d4a0e2c346827d058618f28ceccef19e6180c324864d0cfe1a0c3908ea5218b3c2c3b542eb840e0bcc74c82eb1d6644dc08042eb9ade372401582f31d0a029c3c788370f5e1e143c58ced19e2202c2d585ad05d615cc2c184d71c7e17f43008179025e04dc3bf80070ffa01e47e0c3db07250bae74c8dc9029a38446b7820722ae3abc035854309d600ac0538fc310ae399c2dc84ed0c4616446778cf305d638fc0f28111009242740a882231fb50bae74c8dc9029a38446b7820722ae3abc035854309d63f0401582f31d0a029c3c787af0f0a164408d8179233a01e4003812f099e43142d382eb033946761798e851ade05e46e48fc10056029c3c5880b0b5a16ac74c878f0f5e33b467882c3218a133c2fe8601026e1dfc1ed919b8ffa0e4a862cd6f040e455c757814d1c2201ac6e4854309d600ac0538793082613b4310858f0b22466c862863ca3370bcc08d8cef19e6184c31386c30b4e06741fa87310ed5466610485af1f513f066b7820722ae3abc0a68e1100d6150c275858f09920bcc7428dc9014233bc67991991f82070c0e381d11cce38fc2dc904d1d6614e48ad91809f8335bc10391991b9200ac6768cf11f32029c2b987930f161e3c7e187771dae1e1441b84d30daa17fc7e08f8904ce0bf417c85ab0b5a11dc7b888190d49) (q (ReplayFast.packedGroup 6 0x41c3b7826704da181c440877f0b66203a911d01902994876818805500621e0c420807b00fa13840be921d1d76049c2689221907a3f0c0a6521f8b9a202a90ec67f1b5a372c90dc4c522013aee15680a71f321e3c2bb811f106e46dc26982d11d7621d643a87e2a4330154018921710b6216442e9053106a203c41f8785180e302c6d68efb09a613442d484e100f601f42fe86010ae615d40be82ad0b860b440ef87e11b4216cc3bf52178d0240c290ac52b0b85414e018885b10ba406441a878520a6029a909c5e7213643a42a55075805a41d2908c785241f2174904520d8af616048a4520b83c24272904c5e70a95481e85d854aa40716e40df5201833206241ea51f78e42171a86ad0d50f01476e01580550f261e2c3c78777107e1e1426f84e1205e01ec0ae82ad07ce06043db87bd10121f9c20282d12397099c17e51b784ce443a8dac57b229145a63a085c70a56197a8acc6bd0c8544be3a08e86a243435442c50e98f42218a869c80b10b1430618180d3016e383c8de81e71cc942ee3c488628eeb1dd43d1503982061dba759c0551d5f00ac8904ea58e82170274cc26705013a16421885c9c2321842a64d6f8c9233be76880a885e73e040544279820e43a20a6c033015104ce76c87f28247048c6b7814d04f2070c1798e8501ca033c7528e11064604cc75990811d32224667790aa8267048c6b7814d04f2039475280cf1c220c8c09984d905e63a143418e6711261fcc324835906b617f411a849b017e1e7c3cc88a50eee203c33b90770e160ab430f81a51ee220644484e6786463b6478088cf1ddd38fe31183d499e700f43f48efa99e31fac7734cef8eee1e7c2b0c20d017d11b64198ed923e10b1e00b809c826704cc71f8eaf058e384402d8560880f0efc1dd822c8267048c6b7814d04f2070c01f82f31d0a14ec0728ea5016e3abc1638e1122d21e6441a87eb01063ddc0e28e670b72016c2038323007604cc75990811d32099c2364133864616e4279864520ee0be418b83fb0016098c17681bf002e02740b881330ae6133c86785c8826700ec26b813319db17ec7d642c7829a048c16344079c22016c2038e3f0ac3048c6b78279038605342b08e670222039475290bb21820fec2d481be8ac309e40e1814d024635bc07290391d4a1e6485d81a5101d101e708805b029a048c6b7827903860bcc74281c51cce16e40728ea5064623243cc87eb080e3a64133803908db0bdc869876e880f384402d8279038605340918d6f05e63a140728ea511921e6c42184df0f3220d43f58323038a399c2dc8ced19e2420475990bb05f20fec002826d037e06f40b384d3218218042b0870b0d4a08b440c846d1ee1048e0a6853b080e13dc75784c909e6048c035854309da18843118619029a09e40e1915901a63a94022809f19de3acc8408e9904e6009c08891271ccd33be192814d008a132404f868319de19dc73388a102221fac8da44078246101c2a1806b0992053413c81c322b2034c752809f19e6399c088912f044646842d491b721623a628dbccf31cce053404f82790386101c264812322b2044402280b700d6009c13180d31d4a00c41458ffd0ae6134487a883a99e733cc74c814d0246034c75291278b5e42c2679c2790246101c2a1806b029a070c0698ea521023acc677c50509da16bc30c868323ed101e13c81c322b2048c67784071ccd33be7578055029a048c13c81c322b2034c7528045006233bc8e58e9899df3abc02a814d024609e40e1915901a63a9402280b7006233bc67991db00f605c42c191b702a614ac2d4829707460a2c407902b1082449a8edc7830fd6203c0d291d1864a0bea8dbc279038646762c185c2a2b30bcc74282791c7e0714733812322b216e42a1806b0992053404f853104f2070c6778cf30a0a476a8acce3f05e63a14757805509ee00c483a8783106a09e40e28e670b72070c8e84123806201cc13c81c3029a0bcc708804f024601148ac80b701fe0c2c1818eb31d32180c13390930f321f6441a876f233a47ca7b2c03109ee424c7b284d282473844027803100e6053471f91b70fd6048c0238e9921563842091c2790386053417980b701fe0c2c1818eb31d32099c3018122a36f013c1798e850f32426a897c111213a46dc0dc507d8dc644ba13cc14d20fa09e4163c0cf1add09e613c8eb3029a480429e907d01a63a948408e99058e42c613390b11dcd09e60a6853b04f1102613384d30fd20be213cd07d0812150c035814d01a63a9413c84f309da1864341814d20fa034c75282c723ef0c94850d0a11019479e269919f907620f43ee87890502002403e4279829a41f49008279008a034c75280b70c8a10242a1806b099200c404f82f31d0a0c5c8f38e670222009c131828b02a205242b9817109a220ec41c883d0eee1f4c3c482f901020c841a6919ea3cf0b1c0a6907d01a63a941798e85041247da204c031240241f40a68279008a3abc02a84f708123acc8408e9901a63a948e5c2cb1dd6099c3c187810eda1f6441a810304fa0e2c8e581508813479c20451f9a1b206ba204c4091d5d47b627b803123f110261798e8524063a9427b8055006248040a68279008a33b467882c710223e243c2883710861f2c03e807b09a647b426884df059e0b240bb85fd0c02040c088855b1cce10240d742c7a402) (ReplayFast.packedGroup 6 0x18f2961c6850a994b062dc9234a57f08140d452bd8092053c01082a2a5770ffc0d452b983f2054a95bc1d7014d4ad60fd8152a5671b2c37d4b2d8a7607f405b4a5194a22cb4527841f14a52cb65288421084a2cb25a0c04f21aa01f2115c383071208aa59cc38316824acc59c8429149d2cee0358fd294a32944595842b16754ace5a08427084a297a958cc5d072232d25a0c38507062d04595843114a14abe5f7821117d14a7e1c28383253d2c8e54f8b230baa2c92956c73d0ed54aae0fa84669dc30dec2128ee0a17b42f403d52a9806242f49535289828a4a22953c4fb006201ea7c7c04f1f1e02f2952c04f00aa311286ec38307124372951c1f525431d142e2529f83ea12fc94ec74508c94a6e42c854ca0af3b5c76c9056a5331f1c42f5297a0324a5642d854c8ef70fac094877aa52718248155291809e016c68c505d806e4172947c169004d4a3602182a2a5171f1c3c880aca5131b941d54a6f8722073453752878e7a1b842e2471188e20d341558710a50b02c418f804301f53c361a682ab1e19030602d80c0a5073e1c2a652818076134293fc54d0076491293ec6cd23c549ee28885a4a4f300dc7b384d0a4ef016c0278d66a4eb013c03e527380920522938c5270a5a0f1c0388fa0a4df0d6c936c7f91c2149ae0839264a4d3041c0e69264a4cf0d6c0998edca4cb47148a75263a0960272930c59309cf139c2d3525f8d0e153a7adc04f1eb5497610085870bc5496e341864aa08f411c0d552598f1e20dc26892578ae617122e5c05b09c117162e285190b9549560e380aaa4a73b5c0d44f9f9f3e02b2928c1df1e2d493e02d84dea49b0ffc7c487f105f5492e7c0854ea4931e4c3cf80a9000202ea923c05509bd49167c384d0a48700dc0535241801e005c2dc81e7037e3c5c05b85c709161124418471187c21c4291fc645063148f63f3884e9e6f0ab416a46698d921be2330c6610a3619a215cc0271f420ae41ea471185ae3cdc255418382b208ec0c1470f8e1e1c44298523b84a6031c1165239841605cc124523789ea152a91ac53b03e6170a919c6cd0df548c63848f70a01b1204806522f8da20f8c2168f588ef71b2c3bd8180a45b11d4253522388e6129a910c45d1f21487e36f8f90882f06cc20b521d88e6486e1f286fb1e96129a90cc6872061477e2a690e90179476e34591b58a6a155a34fc2110b5e1a7a860c035015121d67429030821b13cc091810d1ada21d46b290c1005200ec01e8d391aba07e4876c303016d43066b290c1106e217407492091aa543060748d5309a617ec8608d5d1df643b46b850c1808e0c0c05b80d30386079c0fc8d291a8e477c69c4e3d89261d5a675cea50a56444a43ac4f31a2e00dc09188750f1a354a43ac03710ea15cc2c184d1244234e243ac0a90f16202c2d485c303be16bc6a3410d821a13cc43a8ea3243233a467580311c7a3a5c8608eb106161a34876860f0c1240ac3a08665236a1702876c68d21d943068ed8efa9c7b011c18190c1016e07e471e52199d4603a474152178b5247da907c5c30b9616a4390912f9016224c325487589e621d489791db906e483a897c0550062134c26886d52412216c42c885d107e1e1427084df20ea01ec03e86ef0bd6156c2bc817f055a21a443587e705a2203c13385ad0eda0e0442950ed86161d043344c6184d60abc17c487580aa13cc43a8e7b03e643b401884d10ae6170c2e585a918c21d047534c61901e318243ac03109e644bc43a804501d207e405b830b06063a1c77d8e72a25f015427990ed906620dc41f885d09be487c2a5487580aa00c426984d110ea216c42c885d107e1e1427084df00f601f437785eb055a44bc87691daa25f0f9c268855b09a61b5477d880f05a21f8c43385790b5a047c43f837f0edd21d601884d10ae6134c8189217225e21d28edc0e91c4944be40785a90b82170c0f9912ea1db1b5403d807d07ce047c829c76f1817099c603c26d04d61eda43ac67f0bf601543c1884100fa4894270410d821a13cc43a8dc700aa302c6038031242241d403d8d9302e2160c829883509a6134436a920910b220fc27084df0bd6156c2bc88650efe417e2d6880ea0a7210426f8ebb8b0e1682401c7e7100531968e6909c90eb00c4279878d8f1a1a8a3dbc2d110ea181a351c85b241104363518ea31b7e13cc6328055021a38d48299031244619fc753805519a6333c01884f30f062104817807b09c20b0c0be86191d76070c89286348d4713cc3518dc71d061edc71e803103de160c06e85c31c1e16e4027905f1cc9368683080ba8f6f1edc829804f01ba383a3dbc54d0d021ef475846a389e61edc2c18055021a36b40f780dd0b86360c2d485b91b42084434fc82f0175043608d80310f1a01540188783108201ec03e84e109be05741f381810dde1ee4086886706fe1a7c1c086a30af243b2632c03101524064630c85b242d1ef6346921a8f6f00c4279921918ca364c630878d0219158e2958662821b01543c1884100f601f427084df02ba0f9c0c082ad0f6e1ef43f382d104ce02a43c591db0eda158c086521980aa00c490c921d10b6216442e9053106a20fc3c28dcb09a6138403e868d245717ec912c619058618d290ed21900aa00c490e883509a6134436a85730aea488c6d692251b4248a60ef92278b72170a912cc0b180e)))) (q (q (ReplayFast.packedGroup 6 0x148c33354158a3e009aa09c6e31e4150462bd85c8a81f1bdc0b683d4a81b1bd431a53db8e8219828fdc39f053d46de01e91fa9e1b0f8478647bb806a46da11cc2390f75212619a8848a48314ec92052a989f64aa2442c5af110945a629c9168a43b1b1c90e50158d064052980c02d27b54ade01d92b6a4e300ac980523b878a49c2871c48f24751e9e18290e287030e043d347a587021e929c7c3df271d4c3e021930ea46311ec918535f8a764d7a9b6c44f26d94e36228938ca5130fc494452218dbe4882a05c5230cc9502618482f6a80f0c24a02c68d25d9500e76a81b0a8033e1c2a642f78a720bda9ffc4f325854146828829e9f0f3e1c2694891866a22429fec2f10d1a18449fdc5110c790dfe01b80a90f261ddc1bec37d06fe0bf29fcc1e522dd4fce29c93f2a7ef16e40ef85c6a7eb1c842e453f38b721d342e353f18a7e4bda9f7c53f23b54fb63a693d0a7d700dc17992c2a7d34c543c953e78d0619da887c38106fe00dc887538180864e029f2c1c322dd4c460249310a5e74be49799242a7c70e041bf804f09f600c42a6877910c54f863478664801b1ec400653df808a07e49eec53b016d4f6e1c0837b27b305e40964fb783ca3eda9ebc4a108654f5602a92a6a7a713e497a53d18b7207a42e453cf83ba103410d81b8a79b0cac78353cb8c4a18da9e4d1b1013945b60c9916ca78f482494c91ae919b233442c53c580123b9a9e1c4f50fdd3af642c8ed910b61fac75e53c1876a1fb276dcedb21293f6e09d802680df01bc7ed53bf8b56482e3bf88cb0e513f462658fd0a2ab14ec0fc81110b72455490551af838a46ba9dec3110ccd45d60e29174a777015483a53b9a5fa40c2140c07900120a029dbc5fb1dc54ed6340854ca44f20cc41e88371db21e2442e80bd00fa0d3c2a650d78a76489a0dbc1b721ad47ee8fd84d2a7670b2c027802f27554ec6165931ca75f13dc92753ad808a02da9d5c07d269f4d3c3c053a9820e3daa224c4492245297e29e80b694a7107452783a5075a0fb436f8a530846297a8fcc3ff23f14e9e08881b880df132403790a6a74b1b5c1ca53a38dca05147ee521f827e487a9d0c6c907d21bea9cfc3e90df94e7641588bd0df94e6e3828728a7331c843b2539782da08ba3ddc15907c61eec91151e38d9a478a9cac41b09120dda9c9c6c70df54e463698394a71f1b341c9538d87da4e2e36f8f20a71304fc0ff5387902a3dc29c2cdf507fe378a9c1c16304494e0617282a0a6ff122420d51e39e96478a7adcf5b21314df678082faa6f71bec9bcc72910fa22ea424c84921553d7601b80a91eba47ca3edc7db0505486e363921aa6ef1d142e3537587de1b8c14a83aaa6e717ec82e536f85da03da0adc15b26dd4dc622d85c8886f073c1ff80ad086e20843c8536f82b202ea9b6c6e5028e3d0a9b5c69105ed487e051809f243e07fa17bc74d0cc906861918eef017e00240d082f6a43f04fc296851d07e207d41d4921f0dca1702808c3f504b640429b4c5830b3d3dae1088f6b1daa03028b6c041058e45b29b3c18d26cb160c2d34133817e04cc1ad536386b20f841ad48b7916e02fa9b0c5e70a9d4d7e0fe933ca6bb079c05b535b8ace164a9acc0a926af001477353558c460b029a9c73d26714b5602892d4a6a301ac013534f9db23bba9a0c8b306564d029a6c421083e04d2870c62121c14d2e7778ed925354d2608391c4a68f0ffc8e8534586464d0e777934182660d6299ec04726794cfe111811123414cf618680b68aa3179c2a8533b87ee0bd299cc7310d854c6602a84f926314cde1e782f4a6334c6481853358cfe4a5e94b80a8a6670fc41d2533185964cc28f0c3cb23c14cc613383590fea1fac17c532f90c222943395327a64e02f2879d0f310b14cb608380830f86207409681a9047210ca995c529004d435686a807aa653125c1254ffb801e3fea993c79f114a19e284fd09f25e94c9633b93238fe2229a990c53f0a064c7e03384eca63b013c98dc54d263342ec03e4f0386563c0c05553178f924c563bb82fc842f045410b81baa6270fbc1d25311873e0a72987c2db04de0a7230ac6150c1a1b0a986c3351f1d158e28c8562a6170df423c8812a6130ab4983c5eb0c3d4c16340854e9faf028c2de84111fad40de3c787850f1620fc02a807b206e137a7ffc2a1053e09c41d086c28a270ffc289880d0f8e1ddc7ff4efb807a3bec41d87770826180c1338ef705fa19341c583fb0e4211a2981c4a106b94c060ea80aca5ff1a1c2a792fd8f5a192297dc03109f6134297cc03709a14bde29985568ca314e429586510b914bd602a84e0a5e7070c83752f18a663d52977c6110cc14bb63a186609d4b14e4752517980da45e2913c1e7244d4bae04b83f703394ba682b878aa5cf14fc2c952e58b0e05c42d052e38cfe4a5a772c4011dc94b861c88a4ea5bf075c0e88e869e6b13ec027878b0f1e3b643c280bd017601f4953815908fa0aac1f38f34a5bb073c82b5207a40e01ea96dc1930b4d4b6644f859ca5af015427b807aa5ab014c40452d385ce0a7a968c2d11e8a1bea919c0b306350e5e1cb87ff24654b3e2ad8578a46722ec91952cd9f06029a4fec39113f94b2e02790931f1a4a9a53ec06b0a8613aa53cca7714f2133c53e52c98ff23f3a7ebcfd7037d4b1e27d854aa577041c95d52c58a0a) (q (ReplayFast.packedGroup 6 0x44ba8aaceb509ee35da140d4c1299a455414084f729363c92140ce891ae639ac74e8031059647cc30185730502390c0fc86031d320ed444b94d58c9a4dc639085c4850305e48d787c90f8a1f743c28280a2ab535c27b94d51e493ff67fe81e10a7616e49ef937122a9535e74e94d5a97647caa66d4c1299a1fdc27b8d5729a6533c69e54d380761a0c9af81230942074c192835b0fea3ddc04187eb1dc6192c8e88ee7099e109ca68c00b02691fde7448d730d061fdc72194cf8b064d7c8aa47f782f24d7c3fb8122a99b532427b8d572997531c6a554c99d1239aca63c5af26be525c09154c5802e079c0618f16a98740b47db54c19ad213dc7545477a8ee1cc439e8f4121ad52fe2c19154a97b058c08a8f16a6bb14ec9ae54bb8ae6435aa5ccd1b09ee373252ec0cf14b952d672c8e77293e38c215cc5fb06360ae252ec4f3294a370c6e88db100c229746d2949d1b7600f430194b90b5e099c7b094b4a97337446d285af00c236c4a4e8dbb0c0647d2a4ec5af05da461ca4e8d9694bb52943e58a5d1ba252c46dd8dc328f63742a5bc573296552d63eb90b3069e3a62a59c1e9254152c66e18db100c201cc279804305da461c04e8d9702e2066ca5654af871604daa56c683182a3064a3c86190c3652a43fb81232957305460c920a8fef0c9425081d306b61fd43f987f7101e21c43e986790bba091a905c5b90d0610740f481bd07f647443bb8f01101a224c2d585ad0c92192c300920aa95340b406382c094bb033c6e642dd949e3d4c52e42a785ba0a9aa53c11503810ae689c82a10382009424482b89f8f3f1ca3654a589ea13ec3e59063288635d46b3868726c221843fc85e717a62f3ca378f1d8d0e0c94a3c92ff06b24d8c9848f1d1e6d528e0f394a18b721722831c0cf20c5520e7b08858a0c713d427d87cb1e9e373c6e0868726c221843fc885b0bce37043438c11181a4bfc40786010bfa16ac2d6887f11160c94a3c930906b11f2e83194830f960402a48c39d053951ee192947a9f8f3f1c86547cb8a8613cc03584ed0c42186427584c92922163c3e547c182f246bc0e281070f811f2e7468ead09e60c94a4487cb1cdd4d4e0e483ff23a2409c0d647cb8b5e3e2485087cb0cfe46bc723858326a5178610485af0bc1527e2d7949da1b246baa4dcd4b293337247b08892a6a7169c9a9853b28b21dac0fe81f9202152462a184f300d613b431084eb09920284a488e7f0b1e14ec8ee8e610b5e525c091874503fa5162a4bc1c90a255246279854300d613b431084eb0992163ca48549589420ffc1ad937d0fe5524e25083ff16d5524634186192912523c72783250b5e4282a47c683064a523c33b90a1114216bc7bb8dc91cb1523e1928677114e1fec9af835b0942048aa46c11103c2052aa45c1f702a1522605091dca90f079ca42c5b90379477629d91dca907418c27980cf29033744a3fc543019e370c60a8c1928fb01cc03584ed0c3251e2a3dd0cb1f8e3722a3cc3250d06428433b85ab0b5a22844538f770fd61fec6e486491dce4d8c1ac86010bfa09ac91e82d4a0c7418ca35546d8c061922a35c4fb0a8613cc03584ed0c4213ac26480a1020251ac6b58d510d02163c9b0885b10b2203c7b085a928f63512a35c4fb0a8613cc03584ed0c3251aca368d58a8d7150c03584ed0c42150c03584ed0c321a1ca3583250cee428445085af1eee3504a3c864aa8f714ec0f391d6a8f31c84a3bc53b03ce5162a38c73d0d85418e2798543019e01ac276861920c651c46e28dab28eb1a0497ec60325f951ce4309360a8e3099c3428325264a3b9aa37c6030bce4bfaa2fcf771b91418e2798543019e01ac27686230c32418c6e28db51b561a0402182ed013a179c0cd854f10c221644528f610cee517c6cf506389e6150c067806b09da18648318db328db1a14a35506389e6150c067806b09da1864343906328d636a2831c4f30a8601ac27686230c32010c176809d00861a1c0679063063651b4192819b236242842d485af1b3640b420681e9037951b6343946ba6c251a64309467914a51961928676a8bf0c84a2f50638d0e0c9433b88a11eee1fac77190631dcd518e24284c6836b122c0da8228a8c3010c6dd52fda5fa4d82a2fd02d1f715176a2c85c30e9640aaa2dd4590e7a40aaa2cc5c70b8a1604815533f8b724cfa8d2c5b92349515e0ea81d71c515156050806100863e82175c29b05d544e60089138a8a70e0c1c382a4a8a312ec235544f8a3214ac332544d8dea1bdc03584f0a89708640de46518a7219843288666a893073c0eb8d30a88f00dc0e783ff27d14bb618492eca88b00dc94b544389f613d46aa54418dea13c28a0c539228149762a183210cde01ac275925d211150fe29c865f0a561702675c53919d5502e28a940aa31f04448c7909c9f0f3e1c904543d9a7a46bc6a5543b82e20b0c04054299a7a50a46a5543982f241d4003812ca86f1a34977541985c650620d6c5af041206b2a1ac383070a11a2a19c389070a06faa18c16702c649ca7f1c7411fc54fa69f480aca85f13d42a653f383d24fcaa16c74d0a6a50ae0f48fe2a85304440f18049073e0542a13c573284b3d9c26b54238ae63a92a10c5190a56199a925c5e724954cfe0508fb703ca4cfaa0fc7f110c5507692580a6a8370054012829ca8330e6414f54178a2a) (ReplayFast.packedGroup 6 0x3ddc3258721106a4bec2b99043101d4f167bb864b101e1c842d49512a31348243428a5310b620d497d857310c61f5442e878510c21fe43f58859278a4d7c2f395172a1646229e2d3c520e9546e1929494aa330b0c15155179c823f8486b8e1eaa1f15cc95e4a7187fe0724538550d8e7a17028c4cffd1ec239a2529ca531ab24624a818d4ea6af2cd47a98b5ea3133564343935f1aa6153442d88611eee1fac3fc864b23a2108ca844bdf8d0e1532529d35714a6540c9048bdf1a6a540c904885910b620d43f5950d0ae6134400282fd07f646948c4550d9ffa46267b08d4297bf00eca81885b0f8620d42688573235e435c6a14a53a412358c01e885b106a134426986050bfe294c2b98d3f1ffa2f7c6a64be38ab646249674bdf97c62f7c8c6880e94a7358c01e885b106a13442b9881d0f8654346b1811b1ae20c5c25081d3072210cc1ff8a5303ce3532a86d1af296635329abd50d2412216c41a87eb2a1e15cc9ab84d0aa1f216c40785a90d0e216c7bb864b0e42543aa8ac53b03ce171aa88d5110545544e29d81f90b9154460108150aa1f14ec2e0550da58621843fc868526be35c4a85c4a12a130c941ad550782a2008415251a3823e1db20f0c1e1234554160da8100aa071a1ca6b50a3864a4744405864b06b64d8c33c870508461574851922c9677150c59d55018062216c41a84d30bfa4bec36a885d0f0a218445287f9106a4bec3f58f770d0e0c941be82f905f65194407864b26c60d6c63080090e0a11bc377855d254e21fc0bb87a2a9c30124a70547f8cf217ac2ae870721f91fde7429208836b06d43fb80cf28fd53fe18682a0a9fb1dfc45c547f836a0a046118c0514ba304c343942f10b620d43f78c011eee1bd432485fb05da144431c41b5836a51fc0678dc2a8ff033ca3f54fba93a39daa64c5af0a2552b6a37883a99e733cc8654f1da96220ea0c8c1911e39446e2d7911b0bc151fe0da947f1b7653ec140949d8fde532441d547f836a53eca4e850728fd52760da8dcd182e36c4a7d806100e641cc0b880970132066c0c98d97293a52b46d250738086144483954fb836a033c6e841b5819e06d244dc89b107553e6324903f1126001478082f8a9ef180c8db51f98b5e47e2765c5171d9553d62168f52a9e7098c17c54f19e8a0b52a77c383070e0a8aa76c5af292d538e14783ef08b20e920dac1b50502538c6de8dc529d74b0ca74c85b29cf1fac10354e58cfe4feaa71c2ed036a371414092c310c2229442d88350d0a01842888e3f1b3200ec2698a098bf65362174c2e905b60f520b0c10500ba05cc2c58160836b0a040da8dab141236d4a6fc603007a3e1a71fc511230d282634081b505da018428891871b2200ec5048dc10502537ca1741b5850206d4343942f10b6218442c883f064a38faa70c2a105460e7c18d54df90b6218442c8835114a20fc26985fb0c721864a6ec4dd0ce617644054e3f914a1fac17c8e3f101d536e2fd8648a9b318e49e4c61928c93c761ce9272836b1a1c5048281036a535c6dc4c0d8a224f220dac275141236bc6088c0d00e60a0496188610ff2179c78e416782ce06d27f0c2091fc151a63a28fa69c7f19e400485d909bd2b1e46887289413033c2a18061050228246e2850909da1a14961861928d1282656382811c7e36d450487eea9af00f48204e3f8a86018428484ed0c322b1c039828114121fbc5ff8bfb28f12b1e0678ac69c23142443d8e3f09d92b1e7088dc5050236ac340855110b23d846cf85e709925154021854300c2142417684ed013a1864311819b265e40b456394918bba202aa40c489068138467088db30a860184140850709da18649048861114a1a14a32546b80860ba4a48544d873e4ad27f0c1c91fc101be05081e51f6e04440a88221044601ba708c6870502384434384130992515402185070a860184276864b0e420bb4311809d23621f2e3e59089090a124c3b247cb8922120c3b2428185021f2c52e9063a0c62f7427b8cfaa0c713ec27a8bd494bb150ca2647cb85021f2c3fbc0cf18351f2e37b86f509e6018427784f5019e304a140c0a1050220ec2098a5d20c652043e58d0519be2f6427b8cf7099201ac7d08dc9008e33023e5d48120c62974140883310761f2ca6091550fee51aa9ebc39127ad534ea5284f71b923a72a35c7dd29a613dca358e9ca9a73584a64c03d2963180ca37c41328dd1fde8aa87f709ee52c23fbc7f7299152c66ab8f6126be352ca5f94d31a7951ae01882cb28d552966e48d60a9030404831c0cf20c551ae3018e98a0c729748318dcd1b863744140883b082651ac6dd803d0c0651bea3687770fba3a641a790caa8d7305c6d8806109e652c4a4e8da4a0c7033c279948114bb0a0441b885d09f613d48318a5d288635d4a378d6694bb418c52e946aa0c72974831546f8d0e4d82504c83710ba28246d5945f8d024d82504c83710ba20ec209868726c237246d4428181420a041e383b9078a1abc35f8a5d1a0a305c66f8ca7019e2f6427b8cf7099201ac7d08047008a330430b82f518d60674165860302f2282252ec0a109f613d452e8be117922f045d48bd10d0e13240358fa1008e4d845e2945f10b5297652e80cf181d297603080a1099251547d0803f183e300c5fa946f17f90a063e594a514ba52e41409154a99b0c9433c549b8d06))) (q (ReplayFast.packedGroup 6 0x3c762d78f19901e4a52786c21924a133c67bb93990c952f7e08781b51a3a343401d86870a9a216c41a84d30bfa4a0436a8861114a1fe43f58f7710b22eac11890a2959f0c642354a778a4214549d192210b81294e9d183a90dbe171224cc7450ed50a062e2938b02a506d606b810f850206d452995052996043c24c8ead1d2629dc5678e6096f700c40bc839103a644a477b4acf83ce16e429d8603006247dc1db4a778fde3d8441947d7839205e41c88fd88933043ca65935f024614ec73f8031298e39842dc94cf03ce38e40bc85c30ae6134424c883d000e1e2483a47cda9da048a24fc87f093e1e8a24cc4d11e3254821dbc4d3042b3c24326417584c63eb2087d4cb021e3a3478e81751c523a349af94cf0246393c2d787d7101e1fd4201842f293505d6746935f024632a46528031017229dc72794c517be4b543c1807b00fa05f40ba82c919e212647868353076e2024a7c87cd10f222e430082150bd21be45bd80c7159d33c674692d50fea100a5efc5b90a7632ac65380a100aa3a2426485430a0a14c427685f528ed29de09181cd0faf16bc28981228f0f0824a8a41ab83922f7a087d4cb00621f5c8cf8a77021e3f5409184a1008a160c0fc94bf1cb206ac3c187870f861f4c6784fd5a33e00c42c18ffd1cb216bc87a8fd502e201ec40787829fab4f7c2c181f7256a116c2e2410f94ee532c3eb810f1faa1e0a201c6832a11042e0e49197035a100c085918a9fab00c441a84d10ae61a0c9e24cf1841207246789196821f532c3eb8a7726be048c02280310b0607e4a6781ab1faa01ec0b8814b002e043c089913309b244b27eac04d00aa44ca0d5c4a1041216bc0e491c702e2054c0a5838b020606ac3e4882326e210e253bd4cb0fae467c0188fd5024612848cd8e3102f2074c7f48e5903ce29dc3c192d5906a523a53bce3102f241d402680551d3a150c28284eb14ee28042c883f50339466e09187d70062466c3c187810f0e1f0c41a883f0fa613442b9948925aa435c70e5489894205e40e991af049a091c2ea90d7248e39ac0359132a3371f5c09184a10062466c6378c6b25aa3874a6294891c86015403e82c321ae15cc268883b10661fe441f84e10c3251dc30586350cfe5422a47d4bb09a152266358c6f0992150c28284eb09da163c3109488a5ab4d4c09151c7841201ec12380070fa21f0c8cb519b82461284018817903a641d47f4804d00aa44cc86b857309a23c648e351339cd6150c282948f09d93f568cf8031083a4d7c65f8cc31c623f5472c90f520ea1e0c41a94b709a143d6004804d00aa3a742a1850509da1a0c77383250c324c927eac17900621f048d781c50aee1f147f487850f5e128c24d907528724b548cd47d7a1ea1f5c7504cf1848e040c7ea47d784ce1f5c67887828faf549472382670b060b2c018808102e244cc3eb8f011dcd549616581790102548ea738782a253002c09650f5a1ea44a47234bdf9fc21f443e18bdea253160c0fc935f299e048c73784a1041207241ff8bdf0f923b5c41187cf0866091c1c5817102a543d6018817926be048c25081d31fd239bc0f390d70ae643d43c1878701061f4ca908247020644a287ac17920ea471c00490f50f653fa61048fe9235d3c760188e771e3a1fbaa90c1d3025d54560e48246a4e70084939519f80621fbc30182cb233d532ea65883b082620cc6bb8d691ec2352c341864b10161c842d49514a99735a46bb8d5729961fbc01d8d3d1ac24d7c2c18ffd024653b46a554cb9aee1fbc6b08d5709a215cca65548f8c32523aa65cd7726be048c25094cb0d064fd444e87fb2a11215e6a58857287901be2c1806eaa27175492352bd80f601f40b882c3257951362c1944ca507012403751dda9da3692529c1b50502294ca8250418d024102822d2830fdd294e52991dd2a264114340854d10b621647bb88351ec24bec725951f8ae64fd2822d20923ba294ca89885b10b23ddc41a92fb0ae641129fac53b03ce16e49fa50458d0214ec32590451015544e6a886810aa221647b08d450aa2216c41a8f770fde356c29d85b9299e079c69b92810ae64fd69fa864aa3bb294c74095131d5648242a1806b0992028442c88550a0a13ac27685e70b0e163c31085e11cc6339467391dcaa27294c7408d6b2412540642d885910ba20d441f878525f6491c9ea90438ae64b92663c1c917bf0ffc0d64a53998e2f7c5299043198d44c692386f121470df485150438a76410c42d4cc7998e294c8988e79258621743c28031059601f4004808110b620d497d87d902e215cc1658031226638ac094827ca263331c52995012586136413a803110b6218441a87f9114a4bec26986d50d0a0c94a328359261217ac8985501a6be3a1c74592c300aa09d46568cb10062216c430885910ba20d43fc883f0f0a4bec269924725ea4f5403e86d50bd605741f382c90c0e1a144408809093254228c4c67f0ed1331e9048a532a0246246638a52a26707e48994cc7a41200c442d886110ba20d43fc88a50f0a4bec26985730daa1a1419294650cf2203c38385a90aba544c26c83590bd61bbc1659309198e42b2a89d52102e205e4a8f93df03f2544c18b845b02a554869ea808105963a7aa8fce331dd63912981c687260546268c49208aa3b09c42fc5189a31254045295517a48e4b949ea50438d0e) (q (ReplayFast.packedGroup 6 0x13d4504867d1ace35ac035854324bb13b430c919b8d0202a43c9878b20322294405885b0ce6173c2a7467d81ae043c15c84f314124f9401b867d20fe406442d8793114a1e2c2a1806109da1864340919aa13f41fc80c885b28bd19f62a1806109da186474085e7213e029c3c9878b0f22406445288550fa6216c9b0867f24ba202c33e874f0bba4ca43b453e594120ae427a810f1d56035c34084f5006e39f49b0885b10b240647b08f93014e397c9f28e3694131a1450452b58db6185a930c6132671318693d85a702da4d6a504c10f05723184504519b9016466c9824c6189e600dc5e9c54300d613b430c8bcf98c202a2504c10f057213d450480d709f635d401b80a92032216c3c988a508261e2c5e98bcf0a9e202c771864b0e0618042fe85cf0b5619e4339887f064e222c9834a09821e0294080810f006e02a480c885b0f2622943c582b909e60184504854309da18642a7880b2337173c339516183265132504c10f006e28240548793057213d48b0919b296239d28cdd19b021d45860878037141202a480c885b0f262294209878b057213cc176854f10163b8c2e785fb22c219ca8cdc0371a03492c0544cfd83264d92504c10f014a040408782b9006e02a450484f30a860184276861918c3519c3c94b238b064982504c10f006e02a43c98777057213d450482071d3d282615c84f5021e00dc0548d0119fa1e3c41b87930eee22943c5806120e6064c7228a0909ae15d42bb8ee728ca4744630880b04da187c38590ac94130bb43c988a509e6282215cc10f16460ae4a44919b256950ee2d3943b0c794ad66b594450cfe339467391331d5601ac2a192b4a26700dc05492790f161e3c2b99132a9132c8c0879461814a04028cdc68123354f160fa85c4a73307bc0a952d58a9a3e0486052b59fa6141431184eb0b224a567d1876b0ed21c343ab8e3d09224222905c4bf093147561f683d4a38f48246ac4b2381ae2c8a8cdd445021d2c8e08782b9225a2c8a8b7c2710c4944b601b91238152406442d93b4a14317ec4544b23806e3a04591909f8386071c0e88e6322de38ea7ecc03716470a9c05347538d0e4a5a15cd3eb021d0a9e80c86a2843f17ec31e41b58bce3e12087c10f01a20ae40da810f1ba2370c10f8da504321a0c06b94b900d63f4c84486190c460c8484f421f8d06087ca4c8dba843f306c60b84f301ae52e403585431fa613ac30c86230c4216442c785af1fb2203419088a5019a19cc10f940f04ae094c3a782a707f21d9436f93388ea320ec2098ee28b17063c0f581488573043c06881b5021e37446e182b900221d4419087530d06535c6dd80431a36162c89147538ea20c8410c8da50b5e162c8fe94611a351d4600887530ea2448a3a9c2191b4a1d4606b8d1b1646466c6e6458b8d0600c460a8c190b5e3d847ec8811101e42843c088331b9a210c450861d0c3613442698055248e19e42b986010b0e16242c587530ea21a942d0881302e20b3c03f42b9836a37446e18683021e035c68d82b900d62c8c19080c71fb236947e98619057a427e33b88a10682203c24485a903be06f27ecc06b0b5e428430c8fd2964700c4844821904a636947b0883309a215cc5ef42b9836a043c06b8d1b1b9a2c8c06380c5233636940da8dcd1ba2370c341810f01ae346c190909f0c36535c6dd8c1b182e028478681df0b720454a258489054e16e41908dd11b861a0ca6b8dbb1836305460c834129f2482c1de82b8964706d408780d71a3637347ec8b23002e448c06b919b1a352c8e0da8dcd036a043c6e88dc301ae346c8cd8da50d060c94a7c85fd29562c8c18d8b1e964706d46e183251ba2043ca55912d06361654591519b80aa00c42d78f61101e1e04419884100f6410c2684fd9806208641298da50b5e3d84407883310823f642685123a4a23692821d043248d3ece90082191e1a077c010811504c20f5415384b707da3eca851c2c322c13da62d492349e3307347b448518ae616820dac10f01a206d2224c267216506d608781b509f6214422484fb09e63c64035854309da186406b8ba7175651e278cc0d71e35214606b8d1c836b06d408788511b8a1a048cd8dc100d6153442d886110b220d44528f611fa64bec6cf86190ae619dc190912c90a3043c0da844981ae34520a5c1ef029506d60da810f10a21124026806b0d0e153442e8785254e05c442d883525f615cc42c883f1d76448a224c4492a062ffc34380310462153442d886110b23ddc3f588350ff2229497d84d30daa17f485144498d0e00c42a6885b10c220d445292fb09a615cc2fd8f19064219dc30c8fd3238e08640ef85b92866085ca2592510b8a1224224913905860a9c98c8c12a38f153442c8f612336368a78cc6870a9a216c41a92fb0ae621648968f612336368c2a18505211213ac2768253043a3c628cdd5010a9944ce3c2883f2a2d44b610c81df20b60332891cf772246192c0ef9370a24747546d14ebb9d76491a7e9c5431fa53c662c7926090a3214400b8f0d1b4e16bc3428f18a1eb20d441f92fb1fb3491c2b98eba90a31a144284fd582e22f7e28285a690a3153442d883525f615cc42c88511ec2369c0ef85b9289652cc89185c490a3216c41a92fb0ae621645ef80cd20b6077c4284bdf90b20864428cf611b4d06d60da8d1d0d0e043c5ef88511a1e) (ReplayFast.packedGroup 6 0x22942098ce319be08041238249092e46bc730902d295209bc30c85cf0b9a19cc26e867f18d2126e867876a82c3214c035810f006e126c054879308261fe4452868324b61c847e9861902c20c841ad8675092e4d920b0c85300d63f4c30c810f006e126c05487930826496c3908683114a05848448257289551862c18152a89719cc9b2c74f0ec94a2e0ef948483bb12fc0ee826089370ae442981610936391c898c5052147063c9b2449b821e00dc054878b0572214c0b0849b018e01ac7e986231ec2202c73785a903be52040de449ba112080410c849a82c3043c0b094609103160c2e24853821e220401b80a90f26104c15c88531dc64a2c89884f30bf61a0c45287f9064a51948518358a26300dc05487930826496c390878b24f215cc2e281df1ec239aa79bc55b02ba1ee60c087b910ce15e2429c881021e3cdc27b88a90bfa180401b9279251608c4054878b107e1e4c3bb88a50ff2104c341913087030e04429541583de171279bc2b902c22204087803701521e4c2098dc917b62f5c79b878aa517043c01b888101521e2c41f87930826058415c928b294a534ca7d88a924f2413430085fd1d3a32fc6618055248e202c92d8eaf27af156c381918aa517043c15c816111024a2c01b80a90f1e1ebc3c987770ff2104c05293d71d121a0c77183251dce17ec1ac80090016098c161941529c2390aa0ac03702f2074475784cf025d4f5e08782b902c2220494584f7006e02a43c5883f0f262294923880b0d064ede19285d90cf14a2e13a803701521e2c3c9841317b62f5c79bc80b1dc6496c38186010bfa1a0c45287f9064a51941ac93631e6e16ac91e51cf831e07bc2e28261271a054a8d1c1df0b72512a0a5c18f0b06052a8abc64d22ab17ec31950a989ee40ba7e4d1a300f53cf633f87210ed533160248fc898d317ec26794af05452b263908760918f186497a488182c20ae408791551aee3ad401b911d1a0e340c7d79279118e1e2c3c785750aee20fc41b92f509a617ac303880b1102232e2d6877e918f00dc88e8faf24f21e2c3c7883f106e4bd492384d3110f17ac36a84e58c0e3cf4443449b918e39ba0b0c0d70572058424d8e8d19523294283854328f9128e6778ee289370584283854300c213b430c80730572043c01b849b01521e4c27281610a86141c030810f0572126c465803701521e4c452841309da18643418ee30cee128c85448cb806e02a43c985070a860184276861900e641cc272d4b1197e330ca3c449b82c2141c2a1806109da188c0878a5d0572341427281710336064c72381d11f261e2c3c88ed70fa646bc737902d0935139615c810f00c241cca33420b838e4a2c33e41618572043c01b8161041602a434185110f26104c4528ee31b9217ec73b82ed29b1083e7e190c08417043c0b082b9006e02a43c98413041e082c0878037057205840548793041e13940c581930a22104c030804305da4edc05487910fa61e4c452878b014a18e450d880b0c7218640b888cb0c7a19fc08b85930ce617642e785dd159131860e891b29437028455886251d7e09bc50d4ab1899a09c401348cb8c7a19fc4658a759ec23872465c1d1101619cc2e785dd049113960878061057241cc01b80a90f26104c105cee3006e02a43c887d30f262294209878b014a180c30085fd197e330c341880b2912496c7b085ab0efe396443f88b911963edc71881d104161ca437c841d063e2ac2107c10f006e0584054879308263b8c08782b902c2083c01b80a90f221f4c100817103261e4c209878b0c0618042fe84a3197e330c718880b2912074492d85ab0efe091c46584a10e51128e2fd81930a22043c03982b905da18e430c84a303a229d2251c5fb0a220bb431c861900c2043c01b80a90f221f4c10081710316064c3c787af00e60ae40508247092e128409184a30446139453acc6918da51e2251c22909261d143b2414f8706053a107c51118c1082e107820b0bba174433c83270f46128c0bd824c943750547dc44e58bf6010c17694ef05da010c0b885110bf618e48d986f5236209bc15182a1004e0e2c22c8907099e04da194ccc1198a40a20b0c2b9021e455c15c810f1d1a018471f8e4703a23e4c3c9878b0f22208c76b87d3235e39bc0b0832902e2126e27285b90935139674684e5049a15662e8880a89cb16e474682470937125c25081230e8a07a43b2910703790ca62dc8e3f1c8e07442889073013a3a8400881c11e2e0fec0f493d70245058608782b91d6a3a340308e3f1c8e3e4c3c594890f223b5c8d78e6f0fa61e3c0e88d091a0a341c68182010446058419481712362091c15484970946128424d81230f5220243a281e9102e22e43b28f710dfa441c53a43298572018471f8e471d1a043c7c9878b1dae46bc737822104023ad4a448511239e1e443e9878f106e20fc3c987dd03a2341c681803720e649ec75080c70b0e164c2ac86ad0d7a185c31c861909ca0024003832909ae3b3c1418129048e0d3450d54898b5a202a8e7ce8d1f261e4c45281d120ba17ec31c91cf2791455e1769466a11f3afc8ab4329806e029c3c787af0f261fe43c584cf0c0a17fc097908f026a21fc0b9817b00be09ec3d1849b06520d52a33cea127cb43043c993298eee081a8cbc5930b3928262dc81c08cfb071c8cb42b9821e00dc15c84f309f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4422271c1d102f250e42718246aa5b0c04463552b873a06547d95529839e3b7aa93c5fb2a4b1414a8bc6970c793b7e1ff82fd001606a2463c4bd06ed0cde896833728ce34b219bd12d118e013c7d7878b1db2426c826849b069600dc6528ca9066d231e01b8edf05ce22a405485fb0f1620fca8b8e150d2e231c31a423390b6216442e90191db21e1484c90930466420a962c2c32589545e34b8edf05ce22a42fd92c4aa2b058c0ce449b81ba126aa87c5a90381541635d8756a9f71c847af54f98b5e073c289541986025062968c3e925a1538630183b6a9b3192478484d6a11b423432754d799de193aa6ac1990c7a512c37183f8a9a7001c09a474b8dc63f7200bc7390e9640ac361857b0b1e416c2b8801709d53c7e78f87eca99714cc2e350d5809e4352a63cded0396377aa62d0d3276949ce1cf9272a983008400981508503063c0f78583050149ce9399310a97700dc7d254b99f5e406c8414337866e3ebaa58c30123f552be2fd8efca9571bcc3b44337809e1e2c3c78ed90f0a02ec05e833700f5423601b8cee9dbf413470144e383ae04a420f807b00123b7a24dc0ef211a138ca55869701ea358430184c5006e02a43c98413093552ae34b84c5006e02a43c984130ed652a639094a58d02192aa50c6810c91523e67a876aa8fb15cc951508d81de423427184c50d2e0b9c07a946728f912463b4876b0e1a12443ab547d9a5a2ec45d792ad09e613d469587690ed618f4386860b0d8615ec2c7859ca223444405454798ae64916922854ca11b4234a33c03701521e2c76c87930eee0cd446a508d81ea138c01b80ef224634b267ad44b0db618f2271c4c501ea00dc05487930826138c27984fb19ea013c279803701521e3c3c2879308261a5c26292ad0c8a42343b4876b0e1a512c161807902e2169c2df8e3d04c1512e31e863b0bde185a846c4f30d2e0b9c3b5863d0e4217ec3264cf58d2e1dac390864d0bf6180c31e82e71c05138e01b80a9115249e42fd944b0f1e1e1401b804f00f601f42b9904d01ea1a5c1a584e289cf080413044e3858605c4027878b107e168431a85870c32138c273901910b64ed4027878f0f0a1e2c76c8cf519f202ec846833782b211f419b88b0a897413401b80a92032216c07a944b115217ec34b82e70c7a0b9c45485fb006e02a480c885b0f1620fc07a86970a0a18d430c93b525ea3852a25d3b51c054eee301864c9ec70ffc0e7937d1ec54bce80c883525e54d9608391f89e8316047a052bd80d613aa7afc0370b82171c2b981c31ebd4a8637686ef0ce546a634a863ca3131a54a1d50098a6640227f5c5331fd5433e0f294a0a11f072c0534ff78d0240fa7d9c03709a64be42fd950e99c3098ca234cdd83964152634ce8d0c0639da606cfb71cd519d61fd91a4891307942e242b983f617120b0c1cf038e3a1a087c1fb254101be037867505720584756810f006e029405487930f161e3c24484131ec220dc7498e6123e6180c0ef857329a912260358fd30c46338c66f878b1ec2202c73085a904323c340ef9089002206f42448fb280df0ae40b08e7f0cea01ac2648ead021e00dc05280a1181a38e40378e930c0641342798c6902012c8e0ca8b2298d301048c382c31d9e002c131820b004e0444730406f99c6337c01b804901521e2c7b0806f1cc1303615c81611cfe19d4756810f006e074405687930f161e3c2098ed7106e303474986030fde47cc2798573235e3984220864d0cfe1c843b594b30f963f342d34c0d806e39fc0e880ad0f163b5c3c988a5014a46bc730810100d63f4c311861919c6337c02182ed181a088c84483210922120c8c486768ceb19d415c81611d5a043c6348e93209a035ca604c69821e00dc054878f0f0a0ae40b08ead1d521e2c33a827501ae53046b488a924f2015485486010bfa01ec1f3883f19ba338440592f50aba187450dc2d10fc252243bf4675857205847568e7f021e00dc054878b0f1e202c41b8ff70cea38e48d48e39006e02a43c787851d521e2c41f82751f7253046b488a925ea491c93c902f00aa180430e92cf00f6214e434817f0fce0b4233ac10f057205847568e7f006e02a43c5880b1fee286c19087930eee19d48658e928ceb0ae40b0810f1d5a3aa473f803701521e3c3c28c690a221e2c4058ff714361ebc3c98413008641cc176867502e2214c2fd860b211e19227fbc03701521e3c3c28ce319be3374670801700d20184a608c691152413493c8e390c0217f47498573231a33147fb4a1b821e00dc054878f106e0ae40b08ead143638e486791a99d2641348f984f3298215cc96d50cf9c7200dc054878f0f0a3aa43c5880b107e338c66f8cdd19c23ee4a608d6911524bd493c902f00aa17ec30085fd0c3215cc16192bd231a0b041ce8ff7a98639827dcc19320e5286e15c81611d5a043c01b80a90f16202c2d487910fa61e3c41b87850f26104c73f80a503a231a42888a1b1d26180c8f9864d0c9215cc390867f0ed6169c2e0849702e214547fb824698d33aa4a6093bb1ad1286e15c81611d5a043c754803701521e2c40585a90f1e20dc3d78793082639fc0528511008641cc17681710cea3ee428a88530bf646a2429c0a50c72318450d4675857205840878ead20e6066c0b882ed0086074401b80a90f221f4c3c787af0f16202c41f8ed70f26) (q (ReplayFast.packedGroup 6 0x37ba0bfcfaf006e05fc79a41538dd2054c26e84e78d32416401b80a90f1654a40e181e520ae35320a9c6e920b2054c2738d77036a3562273c11b20b200dc7d7804f0f161e3c76c883709a6426c6568c6919623cd20a9d05928fa35dc1a59059142649e42b9803701521e2c76c87930fba358c11881ef031e473c0a982010716139c8f8800900b2015c6ba827d1e6214145004a13a4f215cc01b80a90f163b643c987dd252e19fc6b18231038649640c791cf02a608041c584e7271a47c4004805900ae35d413e8f310a0a0b0ca6a8a1308b60a02a3ec03729723ebc02792790ae605c40f7815309cf1e2c76c925901764e3427346e9a0b234bca3e952b006e02b43c7883709a215cc26985fb0f0a1ba2a95c03728fa02b480c885b20b23864a959533a41237eaa95c03728fa02b43c7883709a215cc052952b25460c72a95d0591c3200dca3e80ad2032216c697923d0f1e20dc268857309a61e2c41f92a303de2954a9582ef050154ae2fd86350c324f4c9f8547da8fa1a64a95547d806e416405481c328fa384c0e78def234a3edc245883124b151f605280f928fa49e2a95c1c32a53142c2c19507a0b64bdaa7bc5fb1f0d3f8e29c8fe2a2a715cc8a944eb8a1213aaa2bc6111ff63ee2a1ec741286d50a601b8233258e08dca0cc24121a94fc62828e16a6ab1d3429c8666a5b71d0c3b5523d8cfe15328eac07d0ae643aa8d4c74d0ca116ce92785d523e1127e5d28065203d080e76f83ff0b66080c24f8432a14f429ca6151a783a207546ed4fab8bf63eaa8c5c0671c7d4626a2b8122829f0e240a751538a224b6a82cc05f1f8322a42fd82f11f571a5c9fd4cf983c64272090c1210159322ea72929698c30e0c1c3829c974b1bd431d4499897a1262433c4d309a217ec2b988668b973b7433685ca90cf0124180839f03f6541a02fc8a90bf6219c173887700bd233e34c88b18a024fc243bc50b2351219e02f80e10d4a0d2c01b886710ee180c3f7826719e60edc41d883d29ee3bdc3bb8fc305560f6c17e80ad05ae11dc2148705038e4e1c3f048778d4a00dc692833522223492433c6a52a65209675f86348e173edc8d29153219d1ba628591888d4b017c26ec037071b02a43c787850a1649e42b988a90bf6462219dc38323a90cde280855685a748f4168417f8152406442d878b1db252e4849823b0a95017e24d8037066e44b40bf8d5717b62f5c1c6833b0d4a42246b986e91a7a0744056878b0f1e20fc40588370b5a16ac26986010bfa1dfc3f088b90bf63584173834b0cd21a5c31a861909c2137402f85db05a62a6a374c17f225a1a9424d8d57071a358417380372a6a048c0ea80ad0f163d847db8d4a8d4b0cec0bf912d0936355c1c68d61066e00dc3528d3d03a202b43c5878f1dae20fc41b943d09a215cc111822105ce1ba41de806920b24d540ce86191ae6469c2d046a5840205fc896849b1aae0e346b082e7066e00dca9a812303aa02b43c9878b0f1e1ddc76b88372a5213446a5857303ca16e48c785c4867705fc896849b1aae0e346b082e717ae2f6c19b803706420cec19e86a51a7a215c2dc81d1015a1e4c3c5878f0eee522440587af106e0bec17c85ab09a60fec136826b0bf6180443f86e9038206f400881e918c2048c0b9817b07fa1e8a374cbd917ba0884a9846a585ce2f645ee811b0d4a02b40ea81c70246352ca1494b1234a15fc2c2860b08221b0a352c7930f161ddc7b082fb09c719d46a5438d806e1fbc41d883d0eee3f0c05681c703a2352c69e91a507f6472a0bfc037066e209445480a90f1e1e14352912d09c60b9c0bf90890f5e1e4c3bb878b0bfa180493c904d0696202c2ae838d03a205e4757930128720204004805500a60f6c17e8cf905a21c2c91e438da4f200dc054878b101615743c787af0f0a1e4c3bb88a90bfa18042fd904d06fa52241c68c6d23150e367b0883f069652c40918c0d25ea1bbc1c6417f806e22a43009279209a05fc19080a90f261ddc4678eae82ff0c84054878f0f0a1e4c3bb878b06960be4004826b1f5601ec0bf82d10fc6219c40585ab0af1138e17388b110ee048c100803701521e443e9878f0f5e1e143c987770f1649e445485fd0c0241341a58c8b06fa138c41f8573209a0d2c01b838d0dd21bbc5d28c6d25064bd467c487785ce0c0443b48b1840200dc054878f106e1e143c98777115217f430085fb24f241341a5832106763f040918c8b06fa0be417d800904d60ff403d817711621ba45d2902d2a563abc6364c8b83aa02a43c787af0f0a1e2c76b87930eee0df476f8c8b07193f0619d832101521e4c3bb878b060252c4a0c829f05f20e0c0048eaf18de40b453a46a5904a41348968cc3197e00dc054878f0f5e1e143c588a90bfa180493c834b071a41346618cbf006e02a43c787af0f0a1e2c45485fd0c0249e440594890b561a943bf877d10ca15e40e8817928723f04040438d83aa202ca4485ab10fe1dfc3f188650af205e475794390102014c1c682d090ef1a5c4634825a25a126c41288771d114b96180931097331a5c31a487780aa00dc93c80a90ae61e2c3c7883f0f0a491c972807a904b44b401b849b01521e2c45485fd0c0249e4405855d19523294a4488250efe21dc45c85e90cd214145cc55379e161da2a9ad0a1296154ce24d904d1a9d54c634b952f9e16) (ReplayFast.packedGroup 6 0x215c006830900fe38a46d894050bf6134c41e82671f861de40908ef680ff1d3418480a100fe365c60b868d280a5024a0586090c1e14a48a0826700aa13dc01e81091b4a041c3b6878120e904263a685390af64f4203fc74d0a7213dc01e8eb324f202a42b9878b27a229d2006c05509ee00f4091800d1c52329c6528ca91b62075caa987930f161e3c3bb883f106e4bd426984d10c3618143dd90a51016047c72785a9021100361c08d97007a0154091826702f200340838da50b721a341c88c171832305427b8ef70bf618142ff81090fda1e14421807f244a4bd2084c3912396432c1fd83fd08020cbc084400d801a5522084c0d90206042408281c110fe088411187a305be0f5c16683a5033a281a1c0c12304ce015427b918906fe1eec938944720ba3e64759855f0f261e2c30285ff18da1ddc41f91cb248e10040af838090af3a346e88eaf1c8d017601e80d91aae35dc69e8d1b0a720174184874d1f261e3c41b94050bf6135c2b993d110ad017606c8d5703a22f5c5ed803d02460e44aa987930f161e3c3c887dd0eee1ebc3e98267288e472c865880b0fb609f46a583fb07fa100419785a90c0a17fc7d387bb2a9204d402e817b1f293e9e0818109020a070443f87a304020f841f3824698d315cc2f6c5b91d4905960b280e12ab90596070816484d30ffc8e5416582ca31a406980d920da180c01e811b17b6346c5eb80a90f261e2c209880b0c9a16a439082691f4e048a134c603007a075405687930f161e3c7e18413101620dc32691f30e461c942ae857910ca1dfc30d82690bd9558630c82c30c75557e67a876082cb05940708c6981b2355c27b8c6882cb03840b2955c85ff002c17f555d81b2358427b905901a636ea0b2c0d302c941b627b955c82cb0364aaf816509ee01543f7906d20e9557e6cb8d3d09ee017a0b2c6031a36074402f8f93088213cc3c9878f0cfe104c41b864d23e61c842b9876b0b3a169c26081650339087e34b821ea2c70fa41684c698c8a03646ab8e7718d2458a5bdc7ef10721ec43018b7aaabb180c8b1c7ef107620cc6798413107e458c97a555b8dbe0eb2aacd14926a9555e21382fcaaab071c82a5553806a02b2aa8c74d08c54c9699290caaa9f492c7c9554d92ae09ec4b155498072074caa4554b96622b7413d8b52aa930e440964ff38b5e07341ff8267262e3fca63bc39105051f6e0eb83910fb602b23d6c7ad294131ce63b8c7307a9410601e9040aa8f2fc45f783d4a3f3041c0e691f8aa8b010c63055438a2218eaaa0c83709ad102601e8408aa7f16842da8592aa7b160c752553b82c608a2863c273218d50ae3a6942aa9731d14a15544984f63d4a799c6b11e6529665d2901e94af296451285d514ad4fc6a248d47039634e20f6c1ed25bf1d34440416182c239a40ea8e50a58b4b7c71581d51c810b8e2bd857085b30b8c16c83d4881b086c206928aa2cf048c0ea8e8c9e6b14cc2dc919c98eb134c26885fb0ae61942638c03715b702a43c7883709a617ec8a94a5595b609ec5974a4186d621da00bd279006e02a43c7883709a617ec2b980170d1a33aa03ac27d000e01d4096438d8bf6054e34693da802f005c0798153002e0bc482c8a4114aa0e3474681d11f564172153c2a71f2529e62fd94e494ab416401b8e2b0f1a391a520c0ef002f054c82c80171482295469f8d591f261e2c80c8ed910b648246bb86991162459c6ba4a5582a6005c5209059006e0d2c02794b91f5e49e43c5878f1db21e1441b807d09a60f9c36a8c75009e426c7154a41a0b237846978dfb1d5e01547c98e172032216c90488cf1c31005e07a8153002e416401b834b015249e43c5878f0f0a20dc26986d5148235dc72394b9009e49d41f38c74948300dc054878f106e134c2fd92790ae608c482c834b0dd231c469f8d750a0a3cd452081df110a3532520ca5506da0d7c1b58a7914ca1c445204f358386075c2e287451ae131c601b80a924f21e3c41b84d30daa1e143c594b9009e49d41f38c7118eb302c7e44c7198e231d479a401782a641646f08d2f1c32005c91e803701521e3c3c2883709a617ec9f893d501024b1470b53f1a4f215cc0b885a722664fc2a9cc4c5221154d641a812709a1005e6298c51006e216c42e9019106a1e1495b80a709a2384c0e181270ae64f149ea92a71c2e013482d850509da188400b43378a7e0cdaa99c5352a5714fc7aa54d58a16169a5efc18f17bd52c6262876aa8fb134c2fd940682a7054c92cc037238f52bc3469153a4f215cc67550a584ce511a7d9c539234a3edc2458cac996308246f64cada5da105441886410cbd322e6228c470d85284e3a08766940314ac2e447e78c4245020a9c15322a649e2374c0370152139e80c885b0f1620fc76c84dd8b66152a1c6c03701521e3c41b84d30bf60bc4645415382a60e3426e84e709ba0b9c82c80371aee02a43c7901924f220dc42d84d30bf652c46b88573238e012401b818f214a50547d98d4d0e420e2c21b44dda0b20d2c01b94b924f23ebc3c5804f04ea1e3c3c29275106e134c1f386d5180e1db42af87930eee046c2bc83e7180e21a43f382d105560be21c6d059006e34bc1c6905902a60b9c01b8e1901521e3c80c883710b6134c2fd94b11c2654cc01b80a90f1e20dc93c8573009207bc0c788811f664294390838b086e))) (q (ReplayFast.packedGroup 6 0x219c41e8789006213dc02a807b02e25132084c0d302110656018839c82ef0a841388562821305dc3c6805f02ee04240ca87bb023608846368dca844300c427b811b18da36f460e8c210442369c1cec3ff23961fb43bb8837101a4bec2ff84d2844346941fd8856832b00c427b811b01b209d40ca86a50d4620d440792fb09a61b542ae857910d2220c30385eb0fee4f4a0cac0490236136406c834b18da06546e582e70d1a184429c86630542043431f826f2795065627b8195073a0882272c2e718c10e76a768bef17e20b6634686110ef1088608d84f7032a31b4a768da6832b00c47db91a50442122c1c284150d621aa416c91a5070a04447c38583198a17eca61826f20a105de27b805500be046c0918177032a07548878f99248641743c586d5107e202c97a92470aba1bbc30d92cf119621920cac05f1b7605940854177873a09d409184f700be046c0ca8ff902ee3e64921905d0f161b5441f92f5248e186c2724177832a048c0bb8da4832b048c27b8fb7234a07942458831032a075492b8f98873b13dc02f9059032a13dc82c87cd1b49065660b8c1b009202840888fb70186160c38590850a2e0654853410980be31bc084839d063a1eee01884f70d1a1eea1cec78d060a0e746d394ed1b9505de1ff81768f1b00c427b878c82ef16bc86c81ac8213048c63784f700be046c0bb8ff91a060c1468381091b76330c65f8cac82ef0dbc09184f700be042c1ce831d1b763ecc0ea93728213017c08d81770212306a683cda502123962681c4f71ba2340c6838e6f195b49c4a238f9920ba1e2c13686d5231a202a637c4f700be046c3229059063a31b409191dd073b012405081111f6e46940f280c30916105435485830e16054428b839d074d31b601884f70d023fdc9da86010bfa216c43088591eee1fac41a880f114a20fca52837d25f64a849eb924680bf034c02f4c198a621d1c8a448af802222ba5edc4f520812b2627c9040915f06fc78b848b115d294e320841a940f015481890bb20e917fe30285ff2319215e8e5941f2411211e2fd82c31731158e13784e38c4a2e620afc26702bd10de06c8d6117ba05da02fc05f01b210dc68d8d97005a01546d8817909ee138c2fd90bc85c7045c171443587f6441c564843489c7138c21b805f01b2346c27b85631b6120961f88a528ac70b9c06c8d1b1b2e05e401680551732186442392f485a70f6c169443780be138c26c80d905ce10dc5ee8d571a7a158c6bb88250bf6214e82c84f3006e1a5c80f83cf077a06742d38f930ae655043c7482590a641622b1c2e7104910de01b84e305ce017c06c84f700aa1a9442b83050c221a34a1b829f2272158c39087bf07160ddc19e80c7140e069c29c9405195a048c0e084371c39281e3468563006e14e4a028cad0246070421b8e4e90a713cc422c2e72a2d017e02f84e301b221146868bdb1a3a00ec17384f5276a216c4308859106a229426985fb10a618645cc4853907e1a04a6e484580be13d4271827506960154018884517b6281c34093b52632216c42c885d106a20fc3c292fb09a64f4c923907527aa1b5430e8853259d2f6e17384d9104b0c14308868d286e14e414f87bf0f4e0ddc31f8824908b138c02f877517b636ca339c6810d2e18d430c93d3108221147bb88a50c9619cc390874f0ec12f6e27a950127690a9e348877880bf13d406c805f09c6102415387751a7d0a9e27a82a7006e036402f91c71ab12b6e279951690db21748184775860a50f2271c0d909c61dd47188e771ac2069c6dd477581b213d43ba8d131b1e36a402a8ada8eeb1dc406c84091a9d138e06c84e302ee2f746558c6f034e306a271c77509c621b45ed4c158d2e12625edc4f501b2410468e8a0780aa13d456d8d9890db1a3427a803d01b2281c346803d10d92f5e02a84f515b7484483a4a0797522eb4a7b877890db13d43ddd20900aa13d442d885910ba20d441f878509a64f4c915807c8eeb138c27a90411b66099c3468bf91b1a2fd43ba8dad07223bdc3d2c5fb0ef31d0429c943f241a197a3bac68d17f22fd41c044e389c61dc627a81b489c7102406c84f500be3564346803d15b5102627a913287af1a5c3b5438186121d34a029409289e183c8a4857b1d49069e27b8eb282ef034c006415f820e0ffc3b887ed239501763bb8268801b00340b280a100ba042c0fd815f06121d34a1a807e82bf015401e8dd1024302a413387930f161ddc3b6880b2396069c1fd91a51cdd042e27b811b007a048c0858539024236c48528e4f0b7246940f283fb231e3bfc8e541218236048c0848c19182a015427b803d04ce04842698409236e20ec4198333065e0b343bb883f0eda202c8e59247034e15940af877482431a3408d81091832305427b803d0bf618142ff8fb31b4a0ffc8e587ed0eee20dc406918d09a1042602a84f7007a0dfc0ea8f99248641743c5878f0c0a17fc76b883f0f0a4bd4923807b00fa1bbc084410b8246015427b803d1d1a340c6838dd122ce554c3c5878f1f32417476b883f0f0a18142ff924700f601f4084c55b259e05dc13b886d0eda042c3d2405d801a059406c80a117b2355c6bb8d1b00ba048c03fc74d03f60c2429c868d280a5024a27940b0c12183c29485c90afe450202ec0d903aa554c3c98777214a138c8e5400d807a059402e84f700aa) (q (ReplayFast.packedGroup 6 0x42c01585830bfe08840e181d5038e048c1cd81091cb2180c6b7439b81523e943c98721082619242fd85b905c6469420883850b0601ac52e8fd30c461884a6186c307361b9a110c5ff0056029c35285050b06409411046a58b061a922ffc02b0bfe02a2110c5430a0a4af42c8806b1fa61a5c11046a583ca17143908f9e8bff160c28290250cfe01ac2a192bd09da16442a882218c461e443e9858314ba043c1108123092e3c2c3c38c888aa3160c32281e50b8a29742c191a5070a4a0c7db82230a864af42c882df19e90cf61b3908885df1ae48ac42738dc61b0a110d1090ed20cf42499088832b1f3478583bb2211042e085805f032a03641108d3b1a1a150c035803720b213cc92e42218d0203641108d1920b2074427984410bf6180ca8b82e71abd088613982ef01b22ea452e90410442344a177c0d9175201ac2a18a5d0d02191427992bd09da188c2c8949f1a1e1f34177936101b201ac2a184ed0c322ea452e932f0e9e1a5c339955e84e71a04aa741958216017c139868101b20d2c27d80310d4a41042a68c111b2a216c41a92fb09a615cc2bb85750bfa203c0ca81d3038a371ca598da2832b1a042a6885d0f0a216c0418f77032a1c0ca5242dd84f65282169c74f0d2e54da139c68101b213ec01886a52082153442d883509a617ec13982031b1d09ce01884fb0d02153442d883510ba1e140bc80810586549c2694195a0ea014c0bc808128724c04169410b80be036408581951ae6390c6e68e9d03a2180c2208f930cfe1e3c3d785510932048a0cac0d90216012c05084c914ba150c0358fa1032a34f468d8d6103a23e4c82c860308821e4c279867f08264af4276864d0c4617fa0cac4c901420364085804b00d63e841398d971b760b74091860300d6150c52e8fd30a0a188c95e8591293e36943e683bb032a19243c6889685bb36ec035854314ba19145bd84f3257a13b42c88623293e36943e682ef0d2e3c2ca47427381b2042c02582dd005609cc71880a90f161e3c53a878d906e52dc8f9427380d6150c06c86a509e613b431084c901424af42c785911f261e3c3d78623218e2974035854309e613b431084c901423e8495e858f0e6607440bc8623005607a413980270b8a040c86f42dd899202840358fa1005646240538793082601ac2a18a5d01b21a9427992bd09da188c16e86030c92193433f85ff8e4216448624551805605e42a842dd80d6150c52e859105ba1f34a5a45518c06552400587da85bb0eeca98410b81b2042c68d80d900be1e32085c10b00be15446e642218a0a19ca085c22100be036401580a90f1e1ebc2ff8e43021605e472181d119f60c0417382dd1cd6041c09784cf10a50b7620e827503d227eca5e819d07320b722ffc22101b21a9427986970e8a17fa110c05f01b2088468d878d9ae62f745ec905909e619ce035854309da1884311867325790b8e2c782e28aa314143c6422185ce017c06c82210aa213cc091878d24e21e4c34b87ba8f9b40b41ea833d01991eee20984f3108a17ec32687210bff01ac2a184ed0c42188c95e8a5d0b22163c2ff87610f9654123c6c06b0a8613b43108623257a297460b86738b22163c2ffc2e70d2e3c2ca8b86130b631da488487550d85158e10f86488aa313cc7218dcd19f6087c429422181b2017c085812301b200c43528d9703a6080c2fd84d3076e20ec41c883d0eee1ec43c4907528720024aab420385ce54920cacc170cfe54ba085c6a51b99017e069800d01b2017c0858d591a22355c26c944324b1042e06c800d00be34446ab84d92886416203fd4a508262184818405f8442042c006805f014206542048bf517f201fc6d941958442042c006805f09f244cc27c811b09b236b45fb8bf31b6614e41018da90aa206546cd4551a34a1c2c1fd857323961fa497d4221801a042c27c8437208208846d444378056448a110c2e70d0213e4018903f0bf619ca085c00d09ee36c482c8e8d1956329c02f84d9014201fc101810b1ced0036069822109ea08840da800c824315cc2fd8cea801b003406c805f175208840908bad0d1a0e763bc953d0667183c94942038a721a3402482e7060a1e9c308863f054209bc84b4121824203643b88d1c8243136406c86810242080c78d8f25006a3402101c0d920b241046894121824203641018d1709ea4162101c2e709b2036410184f31e360754055879308260cbe10f94a08407036421b8bab174e0b9c0248681073a343c0e483ff292e50bc2d8885b10b23ddc3e187eb103a4df4a5082fd065e0ccc2fd86010bfa098c7d68202886f1a040ea9034873b1a048d283fb0aa2216c42c8f770fd620fca5082fd0bf600248868b988443003402f80d91a3610dc02480d917b22f7405082e7044235dc346807f060a18440918fb3054233846a54221806e416427985830442048c0fd81088443160c17380d917ba136405081d5015a1e4c3c58413101616a434b9517203e169c2fd806904de193439085c11d9617120b2c68127710426024830105ce0e7c084412183f60e7c18080490b060b9c084c15100424c42006c0d30212017c00681211066202c2d4946882434bec2b9810e801b017c0848221001a00c427b81fb02420c243a68f6718e9003660d800d1b75048601884f700aa017c06c81650d4a0484750416582ca3742110c03109ee) (ReplayFast.packedGroup 6 0x13d400b4a3187860f1c1168a28908b21148828a6c908b430463e884506023ec46414857a8ce215a514c38507122822512c267142700e463b48579426215c3fb886518aa28943c08a2901ca2ee2515c26700720e4430182829453013c5154a258fee3b64106809f23e2424c64288f11771284e42b83c3078e0e141c48a1317dd23c601f880c90af0f0c1e3819f044a0f141dc885711e221946398a2501ca2f82512c4fb23791396181804709c923c610288f103fa4d7c18380e527be28940e28bb318b213ec77d48f181ca23c41ff8a28945705e495348f1840a0e144788a29979a23ce027869e91e3072451480b31541215e1e183c7033e0894102854710ae2cbc07c486790b24c1242bc54710ae03e40e2809317d9215e42b83c3078e067c11282050a8e23c447980f9011228ac512836f14621524517485783f6527c5f6417f82fa00342ff83c3078e0e141c1885702fe067c112886717d208145918a7b165f067c1c28c0907fe0724514809303fd2c8e2a380f890cf2c8c433885f175d219e0e38867187600d405387910f8e024c8d78c269647071c97480aa94f70c2425e955094eb08345f44a6d87860f1c1c2838914d708b40dc417f8bfe00340be885707860f1c1c2838902fe284e2dc8869845a07020bfc17f078a0f0c1dc83c72a8e30b47c987930f161ddc76c909121562ee463e8867860a21120bfc86710d20e148d28c2d17420f0c1e283c70772551c1bc809302fe2ee2434c385234a13ec0498bb890cf0e141c48bed184e31543e685b903860704100917c90af00340be85ff06160394434886707720f1c1c28857023605e40ce8a13237a1e3462183ff141d284e18580e510ce05e401887f7261a30b242bc85727be1fdc62a485787860f1c0cf822527be0e1461382050f1a215c6314867975e0e141c1878d27be2f345d981d31426219c5e24a13a7be2ecc01d878d179a074c1c38383008e420415281e70bf62ee42698205020e0ffc929883291970e44597486981ca0c2c1c2838309e613ec346878d27be44d45e68bb3178a074c433c391149e2cac0f383ff1771215e1ff8aa082fb215c2ff8867195e0c2c0be93df18ad05f642b85ff001a219c0728bc1186a013c834803109f6013c3cc879b106a1e1497d84d3254e49d42bb811f02fa414a433c86518ae219c0728bc109f6011c8208c8e90cf219c0fe8c9b016621a42728c8e90d3191435f86af070609d41c886030c2e2cca433c53b0c8a1afc3578383016e1f34183830318f2326c6478617039a0e443018a6c90cb01140fc822a90af00345fa9467186921161729544801b17fc006884501a62fd2422c0d9178200c427d9059195e49e405485730ce71e2c40585a91d490cf627d8f2884971d34a1a400d8bfe092c06983c3078e08a42f380d90142151c1c3838910ae00343398845099201ac0148026801b151c42f833d001a303a19ec5470d760f0c19e908906c61d5c0848a13183d217e015955490af03645dc8bef10a713ec7c24845aaaa2ea2339c0d9001a2f42125c5ff01b20ee41e38385071246942dc87cd033a07040e181e703d2080442284f310a6092c27d8bb28497070c2f38033014e1e443e98249049605e424b8bcd0ce616fc2d3485381b213ec5d448458bce21144298ba902f209243e9885f2411214e01992cc908b2ecc5f68f83213120361c38389099243223fbc1e70f991fa626483870712010486440938b06024a3ddc1e90f99024e0208193029d022604480931f411c0e369939a8bff17fc64a85e70e0607f43e68c7f0f76071462e858321b91f362dc94328f7732541e183c718fe08a41048a2e8f1b07f43a6831328691c0e64a85e70bfe151c1e183c718061a9429c942b18fe08a40e382090b5e28bc7d481fb18b917fe64a85e70bfd1a9603780fc8bff333c1e183b9098e151c1c283830bfe1c0c5c38b8d1356109453d86a516891c0e1c283830e062e0c4ce842b14e61a9459e47038706107c2108b3114d6262c352c0b3063e03f4a2a81008ce70e141c186730d4a2e3c20f8b8a8d4b0e141c18423085a2e0a339c38507062e1c5c68427172917fe66783c30772131c1c283830bfe2e1c5c684270e822e522ffc385070617fc5c1842d0e822e3a2ffc383083e108c3a08b8a8aa31a145e444358c1e45021cdc6110c790886860810b9da25282084c2210212042c02f909f01b23464340936110b620d47bb885925f63d842b98da3294a07949b842218216042484f839b01b2179c5d4806b0a8629747e985050c464af42c385910b1e446c1108d0e8737042c084909f28be1a0443088a500d63f4c30c8677064242242a18505257a164442d883514ba13ec018904109a617eca41839b03ca16e4111943305be545a1cdcbef0a0a29743398d9c85a713ec82c410980be04240858dcd01b235cc01582d30246160c054878b1ec252cc73542d381b235cc01581d5014e1e4c3c588231ec239ac60691a504461a5c21a84972211042608580d90212346c035854301b2416427984ed0c424af416981fb17b229742c785830e661712169c12301b2075482c803709e602b43c58f611a961a5c2a841098212042c035854314ba3f4c2828623257a161c2c882d307363692169cc17041216bc407887305a617921cdc5430a0a4af42c7859100d63f4c3118c1714ba088659194c28213)))) (q (q (ReplayFast.packedGroup 6 0x1e2c3fc87771db225c42798b1b064602f405f804d032e01cc04e82c306aa08e446c88db1f412cae8a78c7c92e300dc054901910b61e4c3bb92c31635232e465850912e2203258dd0ab196929461c18a50811328140448ae9870e0e0c30891e8919700344658c0f156f49e44aac57312a7065c85748cb807a003476e87990f3620d442184d1249e15cc2c3838f832e14442cf4089817229b41e283c307060c5419f838f014620344a984f512aa32d46678c5d2562232c4ab808892ab13d44aa4953878a02e41e1833f062a0e0c66b8cbb19d22adc633438f878a02e41e1833f14da0c545958ae912aa13d4191838507062c6458d8953071e20346744b2b862a0e141c18ccf18fe4ac41ff8b2a92ab0c8c4aa895301122c7a574ccb718b231f45fe832300763d8a55bc32307222c62536c0e3001928160068a0517c229b40718c1e94e303bc0064a6d8a8e28145f08a1d28ce314250ec0d900dd281650e8c1f140a003427d8a3781ba005a502c54719ca01bc50290ff18a128760068a1d01d23392125c38507060c1c12541b9870a0e240ed81b8943b00c427d8547070e0e0c1a5806f18a2013c19180bd0f321e6c41a878509a649d42fd82c30596408c6644a059f5e307a3ddc1df0f9911861c28383061255421c7c39107fe3152162c58702e21692125c4bb08c108ae02791c880eb002403a40b1870a0e0c3a681f508d1023e1928fbb06b100362a3800d0696023c0378547001a0d2c05880fc811f0b14047822b140a02ac86081c3038e1eec125830f18f90b16162924b14090b1611587430cfe1aec1e180958eae1d82048c0950116009a047c00d0d0a29c411580b1173e29b420e8a050c8a00341a5854706f20e141c187430d121eec5f78a3714ce25e45b4897b16da2e0459481fb0da6040407e84050e5a0c3c5f6806111a22ff41c78fa10122023c5748a1d058a05cc3d44a7187860f1c0588a6d140a00340e187cd17de08a42f38209064a2aea536c3c5001a0d2c1e18340940b02c45fa803701521e4c3bb822b001a0e0c5028a51040e323a528c30f0c224072502c0b117ea00dc054901910b600345e084fb258508ae006834b07860ee42639102834713d4a8140b1816223c400681a3019e08ac6478c9f186a232476c8a0510b232bc343942e845708ac3c6822b001a0d2c1e283c30162068c067833f11e21afc35d86af07721b042638a51064630ec6458c43062213d42508b3c94a323c404f8a05197632dc27a84a112de02245b74a05807e0e1c1c183110c220a92115c00d069602c40d180cf11e200fc1e183b9045628142638a5114d904ce2508323041a04ca536c34b078a0f0c19f8385188a33a419194930fee3212528c387070629446288c430d0e50bc42d88611eee1fe432493030bf65462115ccbb199230ec27a805b0455281601f838707060c347b941a38162033c00680b1007a23c40d18c9f186a13d446487990f3620d442184d1249e15cc2c385110b39068e006834b078a0f0c19f80b1140a00f413388f1013e0ee43c684c714e20c8c0d180b3163a2554250808919d213d458f41a386960f0c1dc84c7078e0e141c18a6d044a068c2508b6b16ca109453141a3870a33a4641820520922adc0d18a2694e300341a583c307722814058878d098e23c435f86bb0d5e1b046458c4309ea128459e80b3070a29b45388c2c967b027c5a1895b0111281605888f1001a0d2c2a3806f140a32bc67f8c5114a313d44648ed910b24822502c6872a063f1c27a8323188927e61918fc684571a1c9a5417d89f6540a062c65d0c2d02c604f800d0696151c1e183b9070a03fc4fc80b1016628140628bb9178201bc18984c717062f32062c547001a2e1c1a580ff13f202cc04f80b1140a29441dc83c505ea0f0c165822b0626131c0628c8318f212840be422b801a151c59e40c5801a151c5c3834b01fe27e4059809f0162281452882cb00620ee41e282f507860e1c1c484c7171608ac47b802700d6031451c8a3f19d20d4498c422b993607141158c6297170e141c183ff02fa28f4598c42b15dd29461a583c307720e146478c7d00de0c4c2638b83196d28161c28389037250cc06185271f4127e6006834b0a8e03fc04f838707122cc44fc8a05004e031400683250d1200343428b28946f0c940064a0587720f14006834b170e0bd41c184c9067a28145e08bc5007a24dc4ab827b1f0d281649b82cb165a323c1a583c30772131c65b84a112b527e6006834b0a8e03fc59883c307720e141c18045015e092c2638a0513f2294464d4a0586960f0c1dc83850706131c5288bcc93f300345c3834b07860ee41c2838313f20b2c3c684c714a232da4fcc00d170e13ec1e383b9033a0f141a582f5140a31640bc89f90fee071463e4a058706281413391b7146e17ec120954a970f00341a58547070e0e0c02380ff170e0a943088b30970f0d2c188806e970712845384b4580624c6259ec34b166701bc07f4b31801a2c8e1a58a078a8e01ba434c0b3144d215e76990ca908b13e450345ff8d0e4c620bfc4f920e905f61c2838315b202cc788400d8bfe00340be817f10ae2c8c42280e517d1211642b83c3078e0e141c488450f16202c2d48f6110d230b2422cb230156071c42248f1813e23c2591c85718a22c8c5f484e518762ebc597c4fb29bd2c8e1698bae94f7) (q (ReplayFast.packedGroup 6 0x233c0914e9b808203cc0914e419c2601040918e9b1d6239040738d7088930cd42244e4180b600c427b8f291d0e083484d90d50f3605c40bc88431c82493c7b1c58726d13ca602080eb02453bfe19a93a89d37010464281229cd303b4091408f811e081a420c7f306b1152e19a8f6a808301046b884fb0a96372c42081b51d0d21062a380411ae23bfc27d854b146e372a2d9c799108216ca2a5ce691d0e179c0208d711cd23a1c2a38eff09f6034c709854b10b23b64020917f1ae139a60208d710a8e03a477f40419cd2216c80c804120fe372a020c547143a384c0208ea71cd2216476c80e31d0e23361069078808301042a38a1d002e2332734c547143a01049048e870a9a038c6e580170d0a3a9a020c547143a384c0208ea71e523a1c1068e690f324572734c4f51d62010475382f1231639047948e8720323e4c466c0e51b9501062a38a1d1c261a140208e87031b08349b090e920f101062a38a1d1c2613d4758832b0d0a019c2798041032e39048398e9b01c6372c8608f07110a1e2c1618e691db2027483c801104024942020c547143a038c7b180411b96005c75880370a8e28744668e128083151c50e8dcb1ec6005c753818d0082019c284809d05da1a1496a8e9a9ec707bc27984f51d62019c4408b8b10f63ee49c54f5b809e44849634f2989f603bc6b84f25841a4352466cea71e4a233491b4f259e4a179c7434f258a2213d40cb927b0b4e161c2b990e5249d3bfe753812300de2e0c7094efba35e179c0e281791fcd3be634086769c23019c7084ed189ea1ba2765c03709ea4a5a6b7d3c91719341e01782cb00f910d630484349a07034c0374cff89f60cd48ef4ce98a9a42ec84143d7898a0f5a670c6871d7a1532664c2d300dd17fe16585fe998b13e49034cb79ef22322657c5230cbd32b624b8f9a993715cc9074c8fa00e1e72645c54125e1321629f85011fd5123e247940e98fb00dc87384d698ef14e4639c5b903be46b2236c20108d917d6264809f03ce16e41718531248247642fa84ec98df1e6c42187850f3220d427b93af25f240f48414c6d8b06319e2dc81e50b8531860e88f3b1f25315e27985a2984300b47e44c1f83ae110260ed44f0b8d30461919110981b01bc07d4bf181ba017a5f7c31316592f8676a81a88a9f1a142a74bcd8ae640da40dc3ff26fa206c2194803840a47c216ac39310060b525d5c1cf03ae374a5d3c049073e0a925d0c63f0bf108ce0158f5b046650642a54b9f8ade05a408c4b95808e43b243ac87527a52e3e2b98134971b01ac2a184ec971707bc0c79460967b013c19188571ddd02be30880ae940b010477c4089940a022400683c30d1a54e20f6c30505ce184414f408983da1a1404440af870e0e0c057455189f6454a044ca05011207b42a8867f17162cf46018bc909f618448a94b8b97920e1c1c186111716300c057c311210202bc1524b8b8c220b0c01884fb015249e47be878f0ae601543c28cd716df1414a1d4b2b809e4eaa2a8c55107720f1417a8b2b0d0a141433f803109f6003431e85fb09a620cc41e8ed91f8602a4601909101a230fa595c551006213ec1dc83c505ea19fc00686bf0c4a1a1466b86350bf6134c419883d1db220fc7e185cb015230fc0688c02916f1d349e241ed811228140068383116e07b42fd8b2b17162f1401e8b6f175202a40c7878f106e135c2b9939897172cac0f685fb09f600c45b784d317163d9c5fe4b2b8c2207b61c3838303da01245b582a505860c445958bc9175200dc05487930ff20c941ac4b2b89f600c498c8b2b288a303a595d31d11b22cac61f41ed801a07b400683b905012e2e94b8ba918060b2c595c32516552dbe006858b87060e24022858a96d70e1c1c1804905452cf61c38383008e0c4414e40b1861e02c2595d26d06b122de04488b7067a2cac5b78b3d181e2fa4879854c9657022445b8b6b16560cf45d48c03181e1534192885b10c2216440788a5107e19e42ec924696d7034400648b7801a2dac0688b3d09f62f245d783251716153c5c6880f0f32228445b4b8d971a1e7c45285cf0cf12e362e880be9717216c4308859101e229476c86790bba02fa59ecb3d001a2e1e2a6885b10b220d426885731ed2202a5b5cb6b16de2ea46018be9170713ec96190e911652dbe59e8b6f170313ec94b4b6fa8ce2eba5b5cb3d001a0f141e18341211208645b584fb17662ea466e8bb896d74a5c00682191e3a2fba5a1c04f26952cf6018803b17652cae19e944491b302841c3838909924d42044ca05011200a40218ae9167a2dac46c4b1b8a7217ec88948d9815229b446c8b4309e61e3c41b878b1db21e4c3bb87f9001a0f141e18383068e2c6c1918359017e0d6c100849716de15cc0cb84d704c228a40fa8b2b062a09ec58c4b6b808629b457488d916d62cf25b7c00d032e169a5b5c029008602a43c987770d0a2c6a5a1c0a90f1e20dc94b84d30bf619fc8a94b3d94da23645368bfd070a0e2419a8267109242cc100950f255d2ba606b800c94a3164c2d249718a423a92044ca0514da00340448ae901ae236661f8c3b27ca2fa2465c4f5156d0226044800d031a0e241c181ef0291022605c8a0514da0f141e18089067e294446c8bfd18060c8c05c88cb09ea303c40680a3255e212246cca51078a02e41e1833f083a003401b80a90f26) (ReplayFast.packedGroup 6 0x105260cc59909da164a0b3c48110aa09541168167098e01a406c80270092067242ac26f1e251a8e1759412856b050c7ed42b1856a0ac219cc3f725d6025c99b420b82f200c4792412189ea21ba02cc1211b7e0ce407180cf1c0e082c0918e7b0bce14ec02c8041260a216c42c880b1eee3d842d48e5d0ab3079ca5485c68673082c09181211b7e359435184fb00623a8c19c8e7b01a2381c2ac90d71cba08447ea90d48ab30ce473d8d65024236fc0688e07009e082c09183a38ae64bec41988371db2217405d8559258d0ce610586a31d46359409181211b7e08c407f8c650a86132427d853b013e334c667920910b620d497d8573200e39742dc81e705c630642e4420b824236fc07580e71cf635947ff820a824304841d18d65014a334c6678123020203ec05086a3181a13ec751887b0a8638d419c8e5d03963a6c7cc905d203215cc2fd885b247a33aa1d1cd65014a14cc1d187e781ee17862a08f548747037c76d4121824203c406d8e7b1c0e00dc6428ea322ca016c72e93f9223238d2090c1230bc23a8c09084f50745178609185e11c6a4fe46668e5d1e7639ea2f0c123014a334c6678507199a39ec07e85e71f2601bc53e878b0b0e163c42a85e10fce39742c085ec999b019c06b81971c0e0164020907304423a3a442c5191ed521ee3a088808747035c3748e06824313d42a380a501fa39ec080920910b640640678dbf24aa3e4c72e93f91c69016602c85111d4613d402d92131cf6038c9b38dbf024238d202cc0b90a8e13646668d65110a21ec02c87470b02183c3738e3507463cfc07e4ccd809e13ec9098e7b226238d4666857325f620cc76c909518ee3972666c4fb009e484c73d8539245239743d68fb11b7d21ee05c8ea30a0a151c033888500b238d40c985831f7221ec07e8f212571016673d80b919a2333402c8dbf293e39740f390811ecd221628280e326ce36fc71a8c77110a39723f3c4c9014201bc2a187e71675048609081c303963f8c72e412189ea40ec7cc905d0cfe048276dcdbf204a407476d8e5ca04b3ebc6df4edb9db6381a80ec5330f1e20dc80e50238a423d5280ed2290ae64be47ffc4f7190a3a8a7ecc5371ea93cfe07180cf1ecd08ce01b90612135082e1058dbf006208cc751850b1e7e03547034f3fa2fe08343cd90d5108605c40bc92471ec638d2119c20b1b7e00c406a8e07041a43540b881791c6a160c27f85a684173cfc751820b1e7e3a8c0918fd91c0e013c1198eaf040208147ff4fd98246132403785430a723f640e381d11cba4cfc71a4f3f9d6638d403986a3006214cc285858318ce397481b925484173cfc71a84ff006214cc2c18c671cba4954105878f000e1e148ca4f3f80623abc0e88f93000e3e643c58533116215cc76b867f0cfa39742dc85c11e7e1c847d280409fff38d47db8e5c8d471a8c0918d65203a40c433f8fff1b7e07cc09184f7006201546698ccf20461374703806f224a45a2811c67f09a2134c2b985fb21ae33ac72e806f0d3e381a80ecd651ffe36fc29d84f70062015426c885b10b2217441a883f0f0a1344923807b0ae6161c0b8810d0b3d3ffe20481228d47359473d8fff1c6a048c01884f70b0640746df86a32032029c92a94291cba381c2dc8ea500dd40767ff8e35024613dca5f8e5d200f520c9044fff97ae048a662c05502f2179c6624f3f8f1645c470385411e7d1dce01887731f5d3af675e925e89bb20cc41b8ed9107e217426e42b18562009a7f3c5f3004d3f4e34493fa9f931a241424fb38a6a4f827d8c1f31f5b1d042e24fa78666171a085c10b01553e6e28d92148cc71b3493e91c311750a1614291490e76183c33042858cc619943078609225509fe142800504fd3e563e187eb1dbd3e161ff8cc704ce4c5a7c1c04107fe39427bec03d29c13dce35486b70c2d2b062648f72957b0cd45608abd0cd62afa7b9c53f0a611cb60fb872c9ed73c3c20a81110b7a372a7b4c3c907760bd279fc50123b53cee01b955490cf202c4334c618412071c79d925496b3160c7fe486f80b6484a409d0191d351eb68a18ed52129178e3d693048b1b015466243398a7216e478692290046045c2c091808443180c11040599f261e443e981d10bce48e480c885b26c21e2c42a8ed92136083402c8c61017e05ec19c866f1026202c2f1886f0b561632396c53d06264eb2395c27b29e91a7635b86b90b260f3c31244ad87de4e2a247c2b3091d12a6395869d0e590ebe25683af09512d460bc9520969f1b34572cf3f24f92ad6238846f15c92aa65538b4f1552177c5ac4aa796a22a9c2e98ab496a317542eb8b509ecf3a3c73d88911c0d3ca60bc90829df742040f980fe9dd300bc1658ee89d63082477d4ea78a7246b2381c4270e053a6e019908e9a07160c8e747c1805a1f02632c0d51a05092e0f8824a8b7704446324461897a1182171c5bb05c522060f788809d0f0c14a1b4e4187d24e4a709c16321c5329e0068ca69a0b02246824dcb814646823efc03b0fbd35c60e9932c98df53bc7ff4c6d802246ca020c0410246322c02081230a16010409185331c2639046e58c6f1d4e35c4743820d18da421c9214c6da58a31b40b04d719b963a9c01b80a90082048c87f80f11ae131be7208dcb1c2601040918e9b1e523ac463780f51d0d31be6b8802b009e31bc84d4f298082))) (q (q (ReplayFast.packedGroup 6 0x1b8c1c182eb056a0a2c2cc46a381160fc40c98f2e8b331c7c7e845718d1a185a2b5c5170cca185a297ca0105ed0fa672083e91e99146e76c87aa895b1fe4a39447989f64352205c48504590d9627b905885b719a415ecff10bd10ad6297932a851714b4293802685132c9c2678b20823316e42da811884b700fc596408b80d2113c22883f10b8a0514045808d897e0672045c069089e11442e29289089a010c04582db07a1022e03484bf00d2113c22885c52512010c0a2844d0af6166c046852d0a4e16e42db811901160a22046c069089e11442e281450b3615ec6669289011a113421d85c70a3614cc38f825b037e06f40108485045a4e04037425b808601a4226811904b60a2673d8c6e84b7145c28e808b8086022c8a64161807e297a0a1cb9f023215ac2ce408d80d21144226813a80d30fc4034808d0792131c0a1818f0f7d050e1f88069011a0f24263825b1e25030e23c840a816b10a49cd4099920a241c013408d80d2050c3df80b5011a02640b080c3090a0f3466693a307063e8c3af8a2d032604042cc9506828702d404680991e2504ee34486608133096c9c4408d816a04ec0618485028633349d1809f0a760a2412d92211f2204fc54486ad0dc64ccc03982750b824bac53b8527011a0af414580990b3a164c60c8619056a0d9425685d716b912b61b285d7169a133c5a542b5964a2b745ab8b5305560fa4a7893a0811b019c0469196851314ec0b080c3090a050c6668069274620942e285c30b6a097c3af8a2d0b26064c84480ff0a6e0cda0b3c317016d02d6061848500d2059c9d182890a3206f40e08f91027e2a243719333016a3a9418d82b4816b02d415ac2ed22710a269d1828924420ad21b2caa51556133c55642b58b721702144c16701861214a4241618386030c242814300d2059c9d1816105124e9c15a85c50e821d7c18d833b06ca12b41b08d9f03aa392a256c1c9039e0d846d5436580b20d86341832516510cee455804085bf025c31c42b583864e8c2e2809f03860a24034816127460fc49c5875f21024f7c7a2828b056a021463280ff116201c2144c1c3104906de2f38ebc82c312d4061c3f100d2030a0a1c06907e2120c061c4c7146a0cea034c2890ae204ec28b851d07e201a435180c302c24ccc0a181b705622e620b0c0c3051215c409d80690a2e147413784c50579030e16f859902ce3b6c2b8813b018612b40b08912857b0fc415a80272666010c0ce42558bee141431240c3851215c4034851504aa030c06642558512145c28e83f10ae204ec03486a306ca0d8415e863481870954242822880d30b7c2cc81671db615c409d8069095a023412f93a30696058444286a704ea0fc40ce850500e20aa447d8a2d0eb6215436592d1148e29142ea8a2280d3058476d82df0b3201a406189128d4f22141f8838328263c843538f0b057e2e62442cedb27460b9c9c685c482770fc409d8884895b095466842898d2e0a249c6876107e23c8425986a90ead0a2613a8edb02c20d2c9d1890905120b9c488428991ea12b40c7816702763b6c66880a1122a0fc41c182b50d460a241378f0b0d2e503247ac915095a0b7c2cc890904ea3b6c0b0834b27460b9c488836311ea0ad41378912922b058476d8167095a064c0c782df0b3204ec75189150186334248ac50b01f201a4489cccd1459244647b890b12261b2c15e92d1055a2442489c8fd11ee2a344854909895a3b6c0b082df0b322a2c54388fb199a174c54748fb82c2059c76d82df122a244c2cc8a871516063c09d826f056a01a466885d5146521565408a4310aa2a0a47ac909122623d454688fa9db70b7c04c8a8987e22a22751cb9506da4ccc0a180b68ae3059c8d284ad85be0fc42628eda82c31a5c0b043d184de0a820b0c3f1095a3cfca0986e3075215c41e8813b0c223a8c0e182df09e6059c9d191a51b7e13147a282eb011a142c2828071150a41640b04f458a2e149c2e1457187060fc42568f3f2826182c371902b075204ec16f81c3274616642e28571267122ae0b088aa895b070c9d182e7095a171279fd40d07e20db40e193a30706171436f938b20a209bc7854f13a746171276dc51103393a8e296851d03864e8c2e142df85be4e8c28e921f0a5a170a546c2ab15193a6e02f8d549d1f017c6d74e7b8dea18e271ac6250c710b7e34b82de9403146c5004e079ff2048a6dfc36d27bd0b7e6df86e30d4e0e0c31e84b305bd36fe1f883a9031e0fc479082e727463e446df950707520db49ef80f927463e445d283f1075204ec79083830c7a18ec305902b0b86145c35181b700d6407a6dfc3f103260ea26b2c6f30ec1334e9cf8f4522c533462428c22999b1bcc243833a857b120c37a82bd067527b64f689ef05d5308e53582249513096c09f819c946b1a9c0c783a8941328240ff48ab9b4e07246d9488587521ab408c41b7857606da0b3c3f10902059c6668f20836f0afc15a4167890222ac1f88a35110a105479981b70036059a42ad1630d8e2a220dbc8ab07e2120420a8a35110a1aa41d48831036e21549d182b50a2e1722546c6cb25a12a267a286f8950b2fe40848c22946b33347c8488599a21204442909d1e1d22162908527110928be2408414945b28b45178a850bbe2a32517c5d70baa2a22516ca2f145a174c51a4cd187e212041d48ccd8d52) (ReplayFast.packedGroup 6 0x94604482510e020222085c08905da1914006806f01c602240858c0304a32fa45fe81a58e123722085c08902161a9c83f410b8112003465a8c5d06ba180c0e1810a812719fc0d2825101260a6c21b82dd15d2022494d8ed910e211dc47893b510b640640a686a317d111de044847700763fdc2fd851c88ef02248208c3b119232ea16ec00d01ae022432283c507860d1c16e889d1f861c2427a8c4511e2053423b4709912621c435142dd811252842fd851d14da0b74380c14d0d4f1e4c3c588a50eee1a8c1038c3a8d473b641959015292202fa16ec0890c8a0e0c5f4832b17fa0b7418c8b188a3b010ca7744378536024c12881a50d4610dc5d78e6711261e2c28e814d1751147604494a10bf61a9c28e8bc48d4f372404444378596022427d8437276a216c42c8f771db2528445985fb17d2147461d46a3853616f604484658c8a01ba14dc251034a19fc14d8bd905963304232847b8d1201ba232cbd9189622cc3cc90191eee3ebc60b80af0a3a536c682429b8536312c3448a1c85370944049867f070e0e0c19586891a0a0a6c6608043054600ec2fd84651dc632dc67b429b84ea0a6a232c8f12222305a049c251034a1194635847b01262f6223dc2cb19822dac2fd86111a0a01bc7718c4b116a224a232c2510cfe0e1c1c1800d01124a7c3dd847b038607bc0f98c6318aa2fb42328fbf021640642fd885b0a9a13ec5d9946d251a316223dc00d0cfe0694128929f07062e2c00680890c8a318c232864b0c921c842fd8b390636038c28e8bb305963162232c00d0f763154449889d1db23f0c7df8bed01c62ecc45980d1184d0d761c1838914090d5e2fd8b6a84a3094462e8cdf001a0e0c5c542518cfe337c12883570236022400687cd18fe041c0e6835d0a76038c5e4802d08ca529444b87af08f64ac464d813488f7022428e85fb09f60eda232c00d01c62f24016853b0f9a31fc0e681070236022439085c50b8e15cc2d4880b11261eac32481350bf61474958435d8f9a31fc0e6841d0112191460180331f3e1c8418d8b3886af337c00687bb03e631fc60182bd80663372128ccdf057a00320d2c1a519be003412882bda53e0162128c1a5083a0d5c1288cdf0112191400681f30635069633f82bd034a0d742324251870a0e0c56b8ad5083e109c1288ad886bb10740e180890c8a00341e283c306ba0c940f9847700de4d0c1a3804d15a624ec49c92851f410d7604480ab0f26104c3fc864b0b7a0d7223bc06f17d1119619281c3011219141e283c308ca01bc1a38c4315a63c0c0598c0888cb11940068231078a0f0c25f8341070a0e0c5738ad3156a2b8c1ec845f094e2bb441586d310020e4a232c0890c8a00341e283c304ea11940f8834106322b4a232cf07001a07cc60441a5834a0d5e1c283830e3e3c441288357084e10a451d4357870a0e0c5778431147906961c28383034a0d5c57d8aef0eba1d7c5818aff16021c04366937924f90d5e0d280890cfe1a9c35184650e1211dc23d83570fea1fac3928b070eba2c52392d0cb1ea5119633f87210ebe1d64325846516151c260d286a70d461c247a9867f064a081c7dd83568e1319fc5898705064a3dc41ab8f610fe51a8e40b8819117a234c93e8b070ebe1c0c58941a5801a08c41c28383034a1a8c57746a7878a0f0c1c1832506822b8a351c46f15ee0f94327d39d094d069624b800d0462022433f83d90c9e11bc253882b104e20a445e881510fa49f40d287210eb2192c58a846591263d8491841a581120e141c184650e061f345258c83034a526a327c497070a0034118864f07b21d6439242bd8cfe1a2415e86a30d4e1c2438f929f02451c965818aff23c648b238fc38507061c7c2108b308e3f0e141c18a3b083e28f2384cd05038607bc0f987088d4f1a8c15e86891a0a19fc65384a102461a9c0e181fd03f61c2660b8c6b00663e7a353c123092e0e141c1929c8d470af424b87210c9f1aec1e187570ec90af615e864f02460e141c186a315e22bec583927d117621f438146a3878e0e141c18389097e1d7465386a315aa2bd42298a3b046e2a4c66880c7064a2b8a351c3c7070a0e243518adf161e114c524823715363344063832515d51a8e369927d117621f43818b030e021ca2327c123070a0e0c32784bf0eba1d7c6538b1716022be45708b130e1211ec22983df24fa292c5a788b9038a4e1a327c1230e8a2c2215ec6891a0a0af41288b090eb22c1458585cf2935094620e83c307720e141c1875d0ebe131c58b8b0115f22c442128a4b04a2175c54e42bd883a0f0c1dc838507061c94327875d098e08c415e842708622c0c57e8a3d04a2175c54a42bd95ea2bdc15e86f88c9f0e141c18af1084e2bea2dec3850706108c2168aee8a3b011ca77447d8646114642b88c887e31e4c17584130ae64dc4327429b9a0a337c660806f1f8e0a361918c4a828b11f40ac8808822f13ec674408d809e4aa2045c5351ea9021627d84d280d30214034844f08a20fc42e28145011902160cb8069089e022c042851d0a5a4dda045c5170a4e4dda042c08500d21a8c1cf808b05360a3435384b1097a113c21d8027052a1b8c1c186110c16144438f8ba50286045c0dec0db1439045e08b86c30b7a06f238fc6950d491a9e034844d04b506f611681bc85d700dca1242b58a2e171a145c29b051a)) (q (ReplayFast.packedGroup 6 0x83445180930d7e1aec1e283c30a7e3bcc3128757157901c60dc80af01da06e4318833d015e053c82c8bf5050e2ea40388383181e0a645f48a7504963d942fd92d2853306e407080ae829f0cf40dc8287015e053c14c82dd17a203845e0803707860f1c1c28389175e459402d8bb922a229aa16ec4f701c2519c6224299975213dc607414f8c6206e2038c14f09e602bc35f86af0c8a0b7430b829903720a1c07085330126228c28f807086f30db43b5414f815e1afc357864505ba185c14c85fb03720a1c82c8ba90062134c1db883d0e421e240708be906f22fd4794908317da05c42c1814e86f3024ca58433d837203d405742dd83722904057424b97522ff45fa8c0f17d2180c53a8f6483730cf40dc812304960b7414380af08ca03e216ec33d0372048c12586450d7e1abc1c386171982180c0578307050e21946538bd907720f1c635819d02f22852125c0af04960b720dcc33d0c8a1afc357838507060de41c386171982180c0dc858b18d60e445c283ff0fee32221c3c4e5015d06e61bc80af09ca119419e8cc103720de6143833d17b200c405782dd182e329c054878b1db210dc6259093237208045148c8886af099c30187ef1efa3bdc41d842726290cf60578465015e003424d828701d21a041c3428786ae0a1c05780d906f20cf424d800d28ce312a1bcc0af06ae036414380891896519c60b435781ca02ba19ec287182e29c405742dd815e126c60b428781e602ba038c093078a0f1c19b855700e20a1a0dcc7f71896329c1e183c7070a0e0c6448225040a0ffc5618865072231aa085c05b0d3d02be0578cdf01121914085806f187d042e085833d017202bc66f8bc919ae13e402a808905ba06e460142dd89f21ba2085c33d179202bc66f82dd187e13ec08542dd815e16f466f410b821613240578cdf01120b7465a809f008e3e8446c804d03731a040578cdf187e0cf45e4800d0a9a216476c9095017631fc10081b8867b0de419e83570a124c7a19ec0af19be0224322806f05ba32d402180930d7e0f141e183470c4a1a04406833d12f10de61bc8bc9015e337c044864319ae150c61f804f0d020cf427d91de8c8702bc66f80890c8a01bc5e480af19be1364292851f001a0b7465a83c5078e30fc0388fa1008e01246018c5d0f5a1eec63f43798a4a0b7465a8043101a0d5e66b80af19be13d4044864500de30fc00686e901c6300a058c20d157902be0578bc905ba32d402180b1192a3db44068cd707860f1c1c2838901ce036c6018c3f006e459402d8c7f213629ac3cc81c3206502c605780f1179102be1ab8c9505ba32d41bc8ce5015e300c01880df0f7602c461f8c7f199e073c23bd2e901510d5e16e8cb506f233940578c03070a11dc62e91a518fe071c92a878f0f0a18c466b84f7205e417416183568c63024c458447785ba32d41bc8ce5015e300c049864286f30b7465a809308ee300c1bc804918ba18c464a8643834e22c466b463185ba32d41bc804918ba11dc60180df0f7630fc3d68c7e86f3142c23b8c03070a18c466b805509ee0de464a8eaf18ba469479d8c7e86f314cc3188cd709ee0b740398477180600c45d1837901be30fc91d92f3209d18c6299853f0126155a23bc2dd196a011c04f8073078a0f0c1e3847719ae13dc06a8347067a01c47d0850b12e511de29b82dd196a011c04f86450d7e1aec26488d91f4230fc19e804d0c862b042d490be85bb1a9c318847711e20b7223bc6a70c6223c423b82750d6a337a318c71f0c8a18c43cc8cd7078a1afc31286a704ea1abc30b87010126287428786328e3f18c43cc8cd70d4e022466f80db0e0343c461f463199ae20d43808cdf203243043188c028e034f0c04446b5a47e0222353c47704ea1a9c66f800d0112191494f83168d4f0f1413a83b905ea142c35393ef01260f1435a901e8d4f09d423b86a70a1609d41e283b905ea024c35f86af2a56189430b86368d4f14dc29a831888ef1a9c23b86450112337c38082dd81b60b72380c6a7180611dc5e48797187e19140448cdf0a82022a353c4770c8a022466f863181ce2f2406a8c3f067a14760278eec88ef11dc67282750d7e1abc1e283c30c2e180c037851c88ef339413a86bf0d5e11dc601861701aa180c1e283c30a3b0cfc19e8b2688ef339413382750d7e1abc30b86031d9e0b0c43b446581a6037421bc109194d0e1e5d48be9009e33fa049c69701250d7601584f7179a49e20a6c02b029a02a219ec325066a30fa049c69501250b7661f810ba8ce300a049c47b0216337c04982c30cfe312c195934306b20004027805b0fea2f6467b901911e202a460b414da03642a2085c093058619fc1e283b9011218a4318810b05ea053423282dd17922ebc1958e6710810b7601884fb05ba4c7402692a5184e13b42648049050f14947d0414d8cfe024c314862d0c62042c1e283b905ea022432282c3078e053404f804728a60d7419e828700de01c2143c047013e09d41c3838507060e241438985133226fc0598f53084a02621aec4c9171a3e84026835d005a0b721aecbc9268a2eba16ec4fb2635094642e854c829b09445c6814d17522fa4016829b89f64c720a6c033029a1e2c044912309f62f247338bae84a3022419e82510076448a128cba9181e00b498c410b821602241768a6d08ca094465a82211805) (ReplayFast.packedGroup 6 0x221600b8d7c8e9313246fb84f509ee37e40798d228e6f1cdc3a48fd090d741646be830310cb0d5c6f848578d0e3f1c6f8854d288a215a42ac34b0a8e1914037886510aa37da432c34b0a8e1914037947b1be20c94343942f1d96215e42d88611afa3ddc3f587f9008e192432591d11dce0d641ad85fb0846098c16194ff1be9215628288550c320d2c2a3864500de51ec6f883250d0e215c69182ed0c7217ec2f194a123ea224c2e788710cf1215e2a3807301fd21561a585470c8a01bca3d8df1064a1a1c77c88a1114e40647bb87eb0ff6192c9ac91d106b635f4211935f1be9210601891e6904f3bd413f48199ed2408240bc1fd2351203601b874d295e197a404c13f26651f9e155834d05a11f3641890710ec91eb6238921a8f570c2c52f476d8eda03a4739476d9cd2034c6ff80e51aba013c27d92128ea30cd48e047259dc6224c44e8ed91f863bbc00080a88e3f07942dc8fb70b7608b2380c0670a120272374c4fb0a9a1ad633f8c708d4f013c01884fb244d030e38280c28d43031c1a14643842242542d794028c63471484a4461a6924252089c11308c116f661c8a5d1945118602481fb073e15fc0a844378a56456c8d5429f864a4c92144c31127bd023e1448e4d053e350421b8e4b006213dc0478d9b0152406442d92c31c9e0a24726829f1a82023c6cd80310152142c1ae408f88c2378c63284611bc6023c72480470512393414f8d4109ee00c421b8e4b0c220c4406a8e4f0d0a4c6496182c310b60a843f5917288c3023c72480470512393414f8d4109ee00c402a84371c9611843cc879b1db21fac3c2885900fa0b0c2de8e510c220c448b982a08b7b0a7c6a082891c9a10dc72592191c9e142c318429f853e0a2472680e7086e392c72780cf09ea378c23084659db221649614461886e2324725429f811e392417682891c9a10dc7258d9b053e3944308803701521e2c76c88c91bc6036c72794e51d950a7e6cd82891c9a10dc725803701521e2c76c829f1c9e1a1c765429f8512393421b8e4b01b623246f1428988c211942308509086e392c72786850512378c0678b8d1b36186421b8e4b006e2f3a144ce4f08c2023c724804305da1424033809d086e392c05c832b01fa16f47288611062242041a1829f163e48841449417218516f6230808f1c92027c21b8e4b06561a1402182ed0a12019c04e84c90e1252943908e670fe60d6c24b8e3f0316050c3b280270e9e098c33c93231dcd118623085bd1a8210dc7258e4f1ca21a1c03784fb1686378a2dec5bd0c8603546f1464388c239442808d410c6310dc72586831166140c19587990f3e0b0c7bb88a51dc619dc2fd86190d2a18da2decd9b190a35042308e511f5e406442d8e4f09f64ed2230d5331c9e10dc72586851a8203fc27d92c310c2229428284371ade392a225c689223d023e21b8e4b011e0b2c6a082070eee1e4c2258de32182033c6cd444b886e392c10387770f3e112c4648e4c889710dc725808f0596350423086850896393a230c4371c96081c3f588a10eee218419293250cf218649908e4f1092175c2a7408f886e392c2308e4f0d0a023a2c5c4f529d511862308d4108cb036c6f1844b81ce112a230c4611ca2162c29a84652a563932232c4611ca2162c23284370a6a01cc3f344658b1613dc232458b9c9e10dc725857989f653aa281c683268111862bc8d410a0611846cd84fb09ee393c72685372a5515e62308d9b086e392c06781a51bc5140e21b949d1c9513963a887ee88cb015421b8e4b059600bc06a807d269e378a230c035086e392c6778dc8886f11846cd84371a820364a338de288c310dc0728d408897519c6cd44378896366c23084651ca210dc72784fb0062112c6cd804f066a02f43cc879b0fd620d43c287ef09a649d472485fb0586011c18194f3054111962258d9b01a6378c19a84371c9e112c6cd846501a6378c027864509f600c41a58f8f017a1e643cd87eb106a1e1497d84d324ea1b541f38c0705f111962258d9b045611860698de2889700ac05484371c9e13ec3c788370056134c2fd844b1ca21a3463d8c790ef1112e21b82d31c9d10de22588cf1c9a10dc72884f720b2118221bc437089703cc6a04437889614fc72684f70a82378c21b846181da366a225c693236a13cc07080ed002e366a21bc073014a02e400b80f6876f04940c08f4724f907b6218812b03d90e4e363937a87130e7c0249510870f1b4c2168392867b09142534299867209d47a9416f82de4a3a125c44b23fd07b63688395100a1df443588d30af21a8439441b9800a02b20a7c53f0a06155a058c5fb05d501c627b8016809701c40448287015e0e0c0a78031016234140f68cc104ce06e41258c170532048c19e8c6b0096075c46c80ad19ee1e2c02a81a70eda329c08387bb19110cf61c181ed19820e148d290a519110b7627b92f4853301c40588d0508c202ba125c1b901a602ba0dcc0b100e20224057814f1a0a312c027838303da472466040b1815e03d405780e1029e02bc0dc83c30a7e142c1e28ef3049602c40768be881631aec1e18757078a1afc31283c7045a024c05884f7066a2dd45b9866b16e102c635d83c30eae0f1435f8625012602c464f424b802e13dc3cb8c448373024c451414f80e2022414380af01260f0c1e38bd901c22ebc07a8bc1045a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x449431f865e86bb1484a6542f383a2072c047803303ae070c3cb82f306ba037c6f4435d8a66203406f8c31185a37bc3d8835d0936379a1aec6ab01521e4c2098c2d1862142c92d835d1dc61c846f585fb0c26532a406c74d299614849e2857324f213cc8ed42f38f2e0bcc0e881cb011e075c08d81c31912531c6468123101a1d349e28573107239ac93c84f30c5520e627b9278901b39bc24d806e8f635164a2e857b0e651d2681591d689d31bdc37a84e88e73126c020449d8a7214c40fb935485e7072c01981d7093a0bcc5c046e9a24a1a248b442f38dd20bcc02046e985a61a1c72e42f385e61ba239bc6870111127627d849c8c271484295902b0c42184c2fc462b8a721d3489294590b8e18842908ba10c270064276449d83a2072c047803303861274272c74d0a724f142e385730a56203433f9244893b12742a38073014a281c07d449d83a2072c04780330e8a12ec3b5867f09f651e49e24483a8a24aac346830928124bb432093752729094633f825082771d0c09d446382560e520fbc5b50a5a148421a416583ee4cf20a8c613093a17ec39b81511be6059424e85fb0c26118c6fd8483061a13946f8448382ca0054596415182ca12f40a84165893a17ec2318dfb099237dc24187491afa03940768d2302ca37e2241cdf302a2149c01184831be6127430984631bf60ef41dd833f0d060c944bd862b12e512762318dfb02a200540118739093a37c43d88df51072258c43584c71f9a0c7c1f6898d0722375405981488f631ce43d88df30e9235f418389628f63118c6fd8613093a37c43f7883b007a1ce4a37449d82a21ec424e844d061a24146be47b18f620054012815110aa20e426347b182a2009400a87b106e20a8242ac3ed07e60a8a41cc73902a2149c0118481090a267c0e093848e73118c6fd81510a4e009400a80230c0637c439c82a105461ec422683ed090637ca39cc4631bf6180c6f881510a4e008c1f982e71be61ce4241c4c70902121424181c1270a0c944b6473988c637ec3018df1093a0c344558d7c893b054428b8025002a0a9422780b70e7235f2231c61308c635f401b8efd10721a2c24e483988c635f401b8df910724cd424e483988c61cde4548d7c88c714a428b8c39186a118c18583111be637c4309873b007a1a2432f85fb09a64ca441d44638a2e132c61c8c351f910e86294851706261cdc33241519072184c1d08df1007a134c41d877704ce3bdc1c591b710aa054461c8c3521960bf41a683fb083e37cc6fa83090e6e118a42ac8390c260e846f88dfb0fde20ec20986490cfe184c1d08df11bf61fbc41d87dd107200f4a378e9919e637cc161835706421d246fa8377060e35f241cc3a11be2180c6fd8689074237c43018dfb093b17ec2948517187230d439d865e874305441d0849d107235f430990a090731ec46f982930bf60c341888df51bf621543098839207d21561a988b490730a4c01d8dd50062348c00d8e3e8f630c0c3a48d7c893b0e842fd849d1afa00dc77e8613899237dc28b851f11e912762648df7093a13d427b8df901ce348a24ec6111bf6127469180e701ca37e46f9868712ba18ac4b2449d802a145c05b81c30bf613246fb8025006201542698839107a1ec43c4807d05860a741c593df1baa12742b9813526ba041c047449d806213246fb80550bf6134c41e878900f605c4419883f1d750e860a8849d02a20e846be86131be637ec42b8d231bf6039c42a8df8916b149c01180b311ee10bc210894f127e47ac20c485782a20e846be86131be622d442b88771bf1215e2648df709ee00c43439319069a215a45ac3a11afa184c6f984c91bee0b0c3918df90d0e0bb45a28d228e47145c28f8f548c27009400a830320c912761d08d7d0a2e14a461c8c350e764ef21d0c025002a30cc61b86130d8a241c6fd87491be623644558dd505460e8436f86e51bea127445a8949129e25144a685fd0e4615d4a7e86fa920f184c2948517004a005445582a30dbe3dea309c5290a2e13342658c39186a1b0c309873b1ef523ee1878ba68c27184c6ea88d90e931d2400b48d9916a13246fb801b029a3ee469148b59be613246fb85170a3e0d4c76588d88c2737ec39c80a50c2637d4435831a915713244848df68e7313246fb8025002a24241504613860237cc48283010a52145c28f8459051e3f5c04781cb11ee0d341a188fc82a314a428b84cd0996147c61c8c35116a23ec6be81511baa22ac309890507421b0c4ad845912063f5c0e5808e8c2722ac45a85270a2e13342658c39186a184c48386c30ae61ce42e048ab915637ec2938517099a37c430189ad0c2e1b8436d85c082a322d420e811b02a2256c22c8983136224461ef8b4e920b13246fb8025002a24420a8c8fb1afa22d42648df7004a00540118905073e05442b9890712230a8c484c2c305da0534691490791f602c46be4905915637ec2668015004637c430189ad0c2e1b84371815091f722d44558dfb099a005401188fb1be2180c4d686170dc21b8c482948b1ba924164558dfb11f637c430189ad099a185c37189830dc226a445a812b03fa240a47dd35f116923d627a88d8916b37d44558dfb12b621ac45a48d99eaa37e2435c74910d522ae4ad88d91be61d2445548d9869622d239dc72f0e763f4245acdf306860c944b748ab8616) (q (ReplayFast.packedGroup 6 0x2bee149861695f30a4c0624af787061b7c3614af58d0e048a4c4c9950ba626224c3c5bf24fa1bec365898695e3133432b8616925b24b42ef89ce87830f041e684c695df1b74524412b825624321cbc9d713b6262c364839695db175c2e989331072274a574c4f715d12bae14b89c695d313d46b446cd8d9a0e5a519c9571ea6259a4e3c4cd138d09ce26684cb070609ca477cad514650a36146804a91cf0c9419a8e0a856f133426482b6872f0f7c1cb48e393ea174c4ed448f91ce23bc24788e491b70fac37d43e387d60f8c4d846718da61b1c4c8448f8bae235c33888db091e174c4714ae78c063ab2572c3e5095620ac45e86fb0d8e1b244f24ae385663da41a348398996132441c4ae189923a4c27a8e908c8f25a4323896495bf2484213891e95bb058c20549d58baa275256bc2750c8a185a56ac42d08462602561c46f08461292560c02d16a11f6e01c87da8b33121c2cc481780624b5a25dc64109751f9e0fa93768db30c4c40b44638db2118a350c3e10fcd0c26184936a86cf0d9c3504abd87ba3d6254ac54715292ad601b84d2955b182c89d40c38852030a12ac2bb04a92a96022948c8beb13fc2fa411d876a047203ac00100e92a76368918c8a331464a2d4a9b8b6a50421cec68907390ca61768328952b19146644a93805a4f62084c23102111f5e01787d6951f07147f44a8d8fee51da545d54d126d2a0e54189c4951308440474a8784ba24322ccc5290a4e0f34240859892c7258c267895e924f24b426789269507133c4eb412b931604ac4e249c78dc6185a3bdc92f11d227bc4e3898f02b21dea51ec025002a1b6c51e4a8185ce506a3f0d0710fc1191e323896294ef145c00a836d016d29d600a801b04be0272536c517002a29b2538c8610ff25422536c25d016d29ae26684c91d7d297e83889a29497005400d8f2c94931bcc3868fd0870f0f641c34a4793621d744fa494b929609ec4c74a4585e238fa521c803040a29067ca87988383149c0e045cb9db220fc2e542b7856e189251ec6df054528ee2888100946b1b941d64a339306109c4cb4a29a37626a2511c95b084625a250ac95b083e255a502c9570fc32564213896885a31a14a174145828a1f8416844e789ea139c921498d8d0a3b2a1fcd20107f125ee01b8da092f3240c4cb8429136513ae03384ea9293179c9828939a2f6216248ac1d72aa5070601181bb088e0702489c57b0b81119623288c8921313347f346d78d064d1419580011e0904a609486d68f2f0fac3cb490784be3f32402c70929490ec6a35802103210e560708bf0830304942158395100a1ffc793882907620602482c1b3083523de0d9848b049523d6147931286d30fcc1b484c691b311c425248b587da113426348ab855a0b5a435c25d04ae28b2426c3eb10991b5e1ee939085ab1b5c13d82d490af1bbc157814490ab0564985484d9e921bea3fec03d24891e5e366812515c91dfe7b794628d47079479a46138a664672297c8b3065646fa272c68927b512ee344872f0cbd128e1918c11000a000417c8ed31ddd120e01e8e9884671bdc2d2420f8906352c10780df28ce3482107c4831a962ef45dc81cb1a62070c04781d51a8e083c1198d4d061e1a3c3a684ba846708cc01b84a31a8a4164279942706020e7c02494c1053a0dcca8344a3806e128a119c58304650e261879558846717ec2998bbd17720e24a948f9b0f6218a4a8e420f9a62351c299808f177a2ee46a18233041e180c6a6868b0e9a197c21bc4371401083e10792df1a9a139427995070cfe00dc2e2872129ad13962b982ea8467351c6a185fb041e139469084f3006e2eec5db90c105d61e4c3c5878f1f861f7476c820d046647c4004804d1a923b3c141853f09da0f6c36c8619072a3e24a44884d0ffa16ac3bf44e589ca03846a244e58bf6350c86082eb0f2615cc20984e51b923532272c74d0b89083e01b84d3041e20f2241c1cb1a62120c04781d51a8e160c08744bb85ee10dc297449d8b6e1722241cbbd1772070c3748d4d0f2e151c05282f3869630320e5c1c3023607440e58033011e0bcc309849d27e2120c6a284bb182201bc69044bb977a2ee437444838e8a120c24d8d4c890712ec1848482893b184c0e881cb011e075c0e1849d024613947308c8d19121a8c29c874d224a171ca1085a9061e42c472c46a380de215224ec49d09cb07440e580ef011d127630981d10396023c0eb81c3093a139403786a3008221563a284bf032e14442d28f510eca124c9cb46a380661a1c0548ecb0f261e2c3c788a5106e065c28885a70ae647cc42a806720e61a8c6f24855982237aa41cc16d0b2514b60548f8124bd13960e5849d1cc61a040e881cb011e00cc24e8e6303ae01640cb80a90f1e406441b885b285e397c03392a320e615cc8f98e52893b07440e5808f03ae070c32280890066127402c84e509e613d441c8e5e816315cc058449d893a065c288852d1cca019c83993e51ca914b627a8fef24f1127632280890a7200cc3a6851109ca171c27a85210a5a149c29585a91072321c24e830f2162395a41cc5390e9a20362e3852109d218aa309c2f303a2072c04780330c2603c406f80a91e2a3482309c61303a2072c04782f301e21e5e24d8d448c2707440e5808f01e214cc0e582f30236070c5dc93f1177a35343a687b10d16) (ReplayFast.packedGroup 6 0x9640a8412b8126026409589b315de0d14514412b935602644d886eb01861c8436381b3135a133c33489a91176230c46287ff10fa3c9c112899702561b949cd895b083a25e40e08f91028e093c46f88f512460f8c0c1885505922502112c9ad099e26a426684cb0e323c8c24686e513060a449c781ed8c0612a20d9c6c70e421bcc26684cb0df222ec3ff887d044a1c64791848d04e61b844c189a907be07b448181b30523107420a41b386964e3c25482750c8a256c2238eb68187024c2938517099a132c06189b103660d144d986c70df222ec43e82251e46094e37085c0844b26cc3638997044a4e6c5808a22844b260c38189968367030c4d580991362024c26684cb135a133c36489a915de26cc33488bb118621f479381b30dca0894791899712b64e6c20e89792746093c0a394e311be248c4a0807707c6060a0d9c093099e26a4577866911761ffc0d9422581262bbc4d989b10d92133426586e51e46265c4ad939b0383008c20e89792746051c0598a09107216920d9c9b3220e04ae4c1899711de1c149c786030cc5031638c907126fe0d9c0e040c38132133426580c304621d6406289db13ba0f94363812b13ae1bec26788c5138a3ce4561899d1e461b944c5842d0e5623644a3897706e60acca40412b93b61d644ee86c707ca024c37982530df6271445d88c50ffe3ce4561899d0e321234139898b085a4e4491784a511b204ac472847312ee24ac06381b32705031606182310de6133411e8245018a24c4475849302c61a5c344869500de1a945468224818b030c122823d04620f9437e88c51e72257406283a105210ebe00a801b0d2e1a2434a862d00de03fc116816301390e8624986970d121a540378349845a058c2d2429187ca1d644998ac3220e2482062c8390b2e235a061c0930132030c4ed83e5018a094c4e286cb0df6231479c8290868b1b6c5244291875e12ac20e846f20e22672129c9db07ca13342658aef0dc2277479186c7133a1bec7a58ac2818b276c1f2809313ae133c36489c515de2b9437d83b308e611c445c892b12ee222441c8a6b139a0d144ec40c38eb2030c1f083e507c60f644a689f311d6264406289a30e0a108c1d7882910fa3b344e49289051e259a062c6f3099a132c38c8f2304e61b9457f40c38eb2030c1d78ec309561074238846f018a25fc48e896d085e1c6420b88fc818b030c255846f1d86441c49088391c261692061c0991056223445e87e50dfa030c04c89e3099a132406289e90c523b044a686970d121a544be86a10e2213ec57340c584a613dc98480c484a722ac062c94d06e61a2434a806f069225f4157930709ea2ba457382ed15c1030e41588bd0dfa20b443c87e50c4e27a4316894d055a0b5c27d85e8813326e406189a7018a094c4df83e505221d644e083a1273a009400a801b00462b0c1d78ec31332107421789250e32105c04c43a19382269c4df83e5004a005400d8023048608f404c892509261bf44628f391586266438c89048523269c4dc89bf07ca009400a801b00461d941d08243047a091404c892511c2488447b8985130e26647a582908743270c23a89b9137e0f9404984cd099612ac41588bd256626d41d08b050dee1ccc34b805887431c4c1d042538186031432789a7137226fc1f287591382236c4ae86fd118a3ce44a18253124a488c20e842d27462612129c0c3134e0314327875911b6257429385170b8e058c12981411169250e01280150036008c1188243047a0264492814102c622d69758943069a22d24aec4cb09924b6246dc5a7134e1d644e084cd0996236c2168423130a26643728f2291b726e44df89a70eb227044708245243a1eb449288b586ce25ca327c9a71372270c23a89bf0eca0f9445a88db11c2091432748db9372270c46d89b50b2e2c1246dc3e52566231479c922d047a24941928e1312e522d64e18093099613241d087131e8a48844c2841f133223dc492889f0bbe26da389c41d004a005400d80230b7e4e8c04c842b13090e862668025002a132c00d80230b4e1b7411986c30e26266421085bf013103160618769018a030c3b540c5818a030c4d389bf2956147c28b8557099a132c524873b0e661b7c4c28b0924fa231479c841f0522010409195031ea5031606189a7137a26fc26684c907060e14357804b130a26641a8841f12e625747608f5304ea031431940c381861d6c061875f074119ae28b801508ae11543a184bf07d302dc35243a1938626f41d084cd099219ac75f89ba8743270c4de866f12e5030e58783a113822c1c4df86c7090e0fa448388e111b622e440a80c30f2e131a061c527004a005400d802304ae097449280990376030c76289988f2f132c26483bf0b250fa658389bf090e12fc1f488e10f2e25721f4c3a10a2e149c2cb85c08743270458389bf0eba26f428f85170aae121c37984cd099222d44dd8ec112e6169412f8b0b12860d3c155804b07d201cc587810101fe3f341d0806e961f0db44ae4b09a0e2266245acb070eba147c28b8557090e2c2458585a48f2f107401280150036008c45a8453130a1e5c04c4b0b86e214a428b809704be3f3407f810100de0c4c3324b098c322c1c3ae863a960f26e44e18b05138626e42eb883912492c162e989b69607081c81391ae960319645754aff93922bf64df84cf13c5))) (q (ReplayFast.packedGroup 6 0x3d4a095c0c3025202d41a2804b0de61c3413986db0a2e133428f812b06a6155c39b814112ae2be449e41418132132467b84f717b233f426483c3078e0e1467b8c6b09ee2f6409f841f07220ca449f413f8db613347a9812304ea1d0c30b412b8256026406180b5068a0e14379870d04e6145c265851f0992260c4cb85571356152496c85bf0e8a240c212812282571d6c05a4129816a0d1402580c301320d141c289a30de61c34139899113de1b6c28b84cd0a3e1d6c2ab89db136215241a9841f024625344b3874315f5031604b933a816b02d406180990a4e145c28f85570ed603144f889dd0a9204a40a389688253121c09187e105220db4483801500360702062c0c30ed6121c28f85170aae02d404c8015003603144ed927d11761ffc095896106da241c47281290862243454381b2825317ec2648123025213d414882eb0166371a095c29108a62582062c0b501861dac28f85170aae03144f783df0dfa22ec43e812b097a12fc0a085290a2e005433286a5016e10fc38189a08257030c06289ef016a0f7c37e88c31e4e1dac0958965013213ec061848706da241c4748183125e095c26387970b490316061851f0a2e155c05a80990a92031409f8123084e297a09fc76b0a4e145c25e84bf027e051e22985c6827f14a428b80150cca2cb435240c581321524061876b0a3e145c2ab8529002a04ac25e84bf027e10f421f80c4827f02d4061809924fa22ec2a4812b10fa1dac09f814188a60a4209fc70312b104ae061876b090e147c28b8557016a005400d81230862109c3f0836d120e04ac0e08900825713342658f230dc2169a05ac0c30132145c28f813f0282121c2ab812b131e19c44c589910a921be445d88c310fa21e405a8957002a006c1b6890711ba051c47f81c184ba06ce0598369013a04020a3c2410bd102d64ab8453087a23fc05a89808257147c06185170282155c3798529002a09cc09583ed0dc61324790907d052a051c52c869d079e01a42d24151877a0fbc52c414181861daa09fc0c30de6133426489f113e6264c139813f13661d541f28141083a054476082b712fe253c1a888d91e964e7a0a8c9f10a52145c4f5814715d60c2431d8fed0cda25fa0a0c141028e41f41f7863a828f1b8c29484cd0ad60a5431d41418de609cc4d98719134a27c426684c91d82189415b897f077a0d4483e83771446016209fc3ed027e107483e8968827f030c4f880990a52145c00a851f13ba155c2a48123025712f425f844d089e031633283e881871d7404c8151025604fc2168423085e0504061841d018a441c56a40c5899613240d980c50dca051c9d181c083671bcc1398719044a0a5c4ac40c58132132c2648a8303661c6420b8927018a133c2ea889f139d031638c84171d8a0d2c00d851f12be02cc0628975019a0d344a294e3051e3ae40ec868f01f9050637984cd099623fc48087191e4609cc3728244827f0a640a8813f0ce204ac061834b0de61334265833d06e6276c4c883d906f6268c38c8f23091a1b844f1839302820acc1d0882b100207b41c34393891a1c64095847307250e86253823d07272414498437b88de0dec4f1814127360ace1ec88d111a6200479c8387094e0acc13a827b046223ac19c894c82830f6408d8141274a23ac3ff882905650dee04984cd09961b84361822504ea0e1c3be88d327350dce0a8813f0ce204ac1f286fb117604ac19e857302a204fc43e87ff0ce219fc39484a927361bfc1b38387130228cc22380c5082e25ac48f898b047a1eb21b3d1f31e1251b219ec5170a4e1d642e042258d123dca09fc1510132024c09580c3044a0a6409f8a8306e627241f286c70df622ec462887d1e720cf40d9871906cd0dce04c8afd0d960f9437d88bb118a21f479c833d1d9a06cc37f83678886105c493823d24450cf61a587050e4e19144b18459246506ce4cd84cf133d04fe37984cd09961b9479186c30dfe06cc37289db1346278c23786cf0e52234c79c82b3027e23aa159c3e306790a663ac82918a4e0ad2122c90b099e243a112c7590a4e145c2e3812b0de609cc38c86ff0dc605440618225048a04fe09f8fdd08b2259a122c9a308de276c1a584cb099223ac1f18245094e20a443e8ecd1392051c9ba85a5129a164c1a691e112f9089637982730dfe06ce1f2839282a30264095875901861bcc4f989dd07ca1bf445c88c11176231440a884b0ffe3ce40a8862713d6089414889a508de129c1188243047a091448b893311da124c41c89d309b60a644c982730dfe06ca14cc34b271e244413a811b0672253c165896909fa196405985470d490a461f2875906961bcc26684cb0e323c8c13986c50dc2264c4e5891108c62af408d891711da096414c894f069a25a4062897e844b1d6420e8225134a12343e64225883e288c580899282a30264049875913e627741f286fd118a3ce445d87ff1172205437984cd099613244f284cf139605444c986e51e461b0c4d286ff0eaa06cc20e84212746245c0a381c187520efc52841b388de3dc4253819f046208f412289332a7623b20a8c3e50eb20d2c4b48151271e244413d811b129e06cc253847108de25fc06289a4836708c4122829911d905461bd83e50036147c20e84a10856107c48b89a50e32031420b897f126603341a6894f0c5227ac42b88ed0656) (q (ReplayFast.packedGroup 6 0x102c0d9401b8a3e02d41b184c106da008c12e801b016e03640668839025216840aa816324420674540811b01862a2c1cb86cd1311055647189d0825316fc01140b78046097405b801e804702d400f84f30a4e008c26481290e8205543b481c103b229dc1b684bd23d623e4398833b1c0e1cf482c8fd1150a2fac609886f17f10766094801f0e82060a0e0c0b502aa1da409483c3009604fc1a5866a8307144459941558e8204a404c81478d2e2cca09fc3b900960d2c26341298252038c00a80e901a2008c7a2814b016a007c26485950ae613cc3988741027e051c0c184d102aa336c26e8c408307132467d8c4f09a211b40d941558992134441b885d02aa1a9c623921918a505562648bd509ba2ec20a3c03100762ed209fc4cd1e822a341e383c3045e06ca094c09902521d042628c0c825302d43b48741021b1a5c60640b78a2203e205ac759016a1d04379870d0252007c28b8025002a04fc04d862f054a051c086834b00de303407f8f69016e08c40ed8259049e29b412585bf0ef6055457a8040821b051c00a80b50de61c340948025003e04fc31782a501361d0428b810d00de016460680ff1ed202dc0ed8a6d04960552086c09b0a2e13241b89071021a055650a8958828f007c09f809b016a1d0437984cd0996051c1a5804b0e65051e28b801500de303407f81f1016d04fe09f87590eb64ab209fc0b5099213343ac87410de61c34094941b018618d47608a4900961d6c80740c3899a4ad205ac7590e821bcc38680b5018602cc04c8c0d06960dac0258fd1147a0c72061c73d0eb61d0400f85270a2e133426580231e4629240df83c70786012c2e1834b0b3601bc2888b33045e098205ac75b0e821bcc3868129003e133426587330e7e117c025834b00de0d2c1e283c30772107428b84cd0a2203ec99e861705ea0cfc05a873702aa0a3449d40b593de263c7a9894b13c10266288801e80d3184425d401f8a2e005400d806901861a5c00f86570c5a1a5405a8aeb0132027409f922107d102d605a8099027f030c034862d1495026606180690d2e007c26686db0d2a024c04c84cb0992060a05ac0c300d21a5c00f86570db618b45788025002a0a7434a806f0c4e1d7c05a85270036008c352813f016647ac1a18419058207040a384948383030c0348697003e195c316801500361a54599809d00de024c05a80232362062c37b8c230365007e28b851f1eaa030c34480b500d2007c0e081d9002a1a942938517099a00940f6829d04a6185a0f6c0b3052107060e08764803f076403480b50132005400f801b004613240f68aeb138e08941459063013a292c8c386a504b61d2a112c06903da271c57586e30186024c05a801b0eca166421d83ed120e131c8398a6d181907b634480c283b3030c3168068828f030c034852700460ebc8e68226818702d43b080c3044a01a436d827328360e6c0ec8147016a006c2648151075238fc0f64273844a18ec5d284cd099233d439d83c50c4909161e683c30e7508961128069016a13343b086db0e82185a112c1d9018601a405a861105da07b63b485170a3e155c0378c0d14da03fa0ecc34b0096145c061852903b2199439d8ba5016a0dc43b441d9818601a405a84cd099207b431d81d91d7e0dda0ecc069044a07641a584cd016a07b44e382750c76006c01184c906c618941548cd313da27d4337897c844b02d403481ed018624da0f6c4cd06e21d8c36d82e70c2d076606180b5004a0054161829d2abd05561a7835312dd030e03484cd01861b6c32e861705262e942648a59099a132c1e29338828f02d43b080b5028e1da209fc06f0a2e1a9407f933d061a0bb409f41478a2e147c25e85570cd504fe22e941a80d301a434a813e80d3257405a8099099a132c26480690dba05540a387690126060e831933882ab05544ae80690dba13342659339012618f404b83c70996132452841558dea0b7c119414780d21d7c09f4069828e02d44ae84cd09921d843b283750d1201bc0e0815500e6060c2cb80970c722b7431283cf055201a40ec822503da24b2112c98b0bae247a0f6c1ed128e175c48d41ed87b60b520ecc9f513ce2654a248950836706cc4ef89d5126906ce0d9892b0ba624a20d9c5d70bbe27320c1c0b50eca1d840e08183016a1d943b083750d1207040aa84cb099206cc17683cb090a12c418b8593154e25820e0c5270a2e3dfa0d9c0b50eca1d841ba868907e6149c35284c703fa0ad20c1c01500360274a8b8154828f051c20e80b512ba0054265801b09921d843b2809306ea05540c189070b0216620c1c09d07e6131c1e58a5082ab040407f868918c9051e05a87610eca051c4ee8aed13ed051e26484cb04ae097c2d28593079e125c0aa8147148e276c2eb893082ab149c011825d04ae06ec26184b506ea107405a84cd09921a24606862514da18e417a828f1e1e2b7c0aa8429086226020aac9190bae24320a3c4c3012601cc53a86290d8e132426580b504be16942c981550462213424741418dee167209fc1410c79030e3b080b5816a030c09f8141856e18ca09fc0b5018618f2095c12b09ee13d46bb412b9aea13ec75a4129899a132c57b40b5818602d409581290eb626ba094c0b5068a0e14061812b13421bcc3868273131e04a436d85170a3e107c0a08557027d0506266808915ae) (ReplayFast.packedGroup 6 0x162c6d5428f851e01ec19d834d868a0cb46ac434589ea0cf635a8eca86770a3c139807b066334446d480d90ea235f2196c4f51f810a3e139828f04e60cb42a380fd00de14e419d8331011d0cee00a933f01923eda198c2670b16511c6d5432d9b5a263402c428f9b5200dc27a828f252d0ade139807b001a2f0c6a78d591a2213d401e9297115219fc3d242958d0a4d2a139c07b052a03946aa82731a4613d4878833506121e646ac87eb0d1a432c1468d4e852b0adc1398df31cfa0a5474082b71cfa13d413983091be50ca6a2c85190e623d042e1430d89ea0c2687890e927690a563a88294856f09cc2a380ff007e0adc9af8bef061237dc73a8e8b0d0e27e2184c2b51be2068c6fd42d587fe16bc0d8c211229e1e643e187eb05fe06c215bc2b704e6151c16a80fe85bf0eb440485810b4d0b561398df706561a14741853b007e0d0c160808f03ce16e49ae93f921ae171c2c0872105aa201474542d59c4e3a0c8408e750cb60eb41c88b6885830cac9a387770f3e453a15bc2730a8e03fc15a82b6857f19fc58d42b784e60adc27a82bf055e37ea15fc2d110b61fac15b803f268e081c0478df106224d7215dc391075a2cd215bcdf5056b232487482d084e701ec2a3822504e63192157c3250d0a4b0c937885b1eee1fac7ef94a484e701ec0678d511aaa09cc2c58d4e854b1a2488a4273819e011c18882d110b61fac5f7935d1aa608b69a3808e83ef3b6441f951323e101ee03d8273159208b2042c307165901ee0fb8273005e01ec11684f9010a0a947d792970f16172c44242a580aa47246be41f784e601ec11681f705490aa6017885b10b2217441a878509a6134403e827718410a9602a854700be47246fd4291839a11820fbc07b06161a3429d8273005e08b427c808503ee0a442a685cb106644fc272429189f2216476c883f23e241ac92341f7802a003461c84e50e8207dc1424085810a01ea0a2c875055e13e498c8ce907ce0512139c2a5006201ec1a5822d09f2151c139805f002e35f46d98bf717e61a04148427384e61dd403d4273854a01ec11684f904e636a2152c07b054a0c0c023935d011e14ec5ca81c301a64d7c11680550d3e53246fa42a5854a01ec1168e790d020aa2150d0d7011d095617382a10c6a0954a8b42a9806213e443a93192802186442342a580f60a9433f82a9051b011c185913705ce184414682a085530054648853d0616003415387411f9207de0fb8912854b01ec322834b045a00c414cc4f928024914a178875263217ac36a885d055a1e143db83e7102d01ee03d80730a8e2cca14bc08f0386118203dc299045a01ec14b8015193200bc29c84f9001a0a9433f8741055217ec0fb84d31066171c0f382b39ec2023a154cc99001a1de2152c055005e13e4818887526325004922885910ba186c3028277107e1e149238c9719263084a448be2853301ec1169523022d01ee116807b052a0a5e2048daa852b39c4149c3110c22139203dc22d00621a1427c903110b220fc923805510ba1e1403d81710b0e2144922429189f2092c818428f8d0a39c2146c2550c690a2e1338f770fb21fac12dc64d2aae0a0a116c25b010a37dc027822d239239d212dc22d1cea15e473e422d84b613ec1168daf04e7021400b425b9cfa13ec11693eb1b5d09163978ef083b7169c0ed85a4845b00c427d822d048a0d2c7458275194232749da8085049637da129c69f011d092e027885910ba3b643c280bd017649d4841815986620cb40ac8806848b3a2c27d85471cfa01bc6708df6845b011c29e8611062208b417387a707a218fc271422d8c8a09d46508c9d1cfa4b0c342885b10c2500492288a50daa0c94a32947f101d021606985471d1e08b47d7878f106e0212116c54700be08b454a8e8a845b1a342a84085805617ec042422581b23a6a0f8c325266107b6838876883c3078454b8ab9069e2b120f0c1e115220d4454c41e1869a0d4c55f41db8dc2400a0a4c1f927be027c2dc814883b30e440e0d4d1142505ae01884d682930054088804503c206ec2dd822d080e058c0b5914b074e052209bcae91d5213ec6b341318d0614ba001c137000604c20d9d0e91199060e29c870b0e9a433a0aac3ef052a504a0a3c4cf20b104a600a82bb057e009a08bc4f91dd1043622a84c68187013c90940b78f0a2174961409b83fa4dda00dc4f91e35005600d8014813348dc74284e0803f00c408b401b8036007c2aa86890a22043434b809b0a4e145c0f985c6804b00c4922401580361dac04c8015003e1d741ba86890b2a026c12b81b2802b026400d85290a2e007c3b0812904ba4db400a865f016e191c061809a802b026400f812926da097400d801506da02cc28b851f1eaa28ea00ac6e10a52133401280150ad618bc14e41298a4e006c15a40c386e20d8c463804120e2281205bc36d08a648ca05ac3eb04820eda04dc5170a3e3d540c140998036149c28b85c080470efc7fa401b8e4602d400d876900461a2404c810d03e6051a00dc01b0046115c12e801f01360dc41f98b33048a131a00dc02308ae097400d834b078202dc122813f0e7502de011825d00360d2c0c1801e8037008c22b825d003e012c00d83c10e76060a00dc74106da02d4011825d099a006c63280b70db6185ca0d8dbf0f7d02de26684cb09922e6431283cf0b26)))) (q (q (ReplayFast.packedGroup 6 0x34c69444e39bca348421e8dee89931e6401c91d2896b520c9da44798c8a042c2a3806f1c3633846e9419388ca37820b2c1070062152c26e821125f6049c23c410b89ea2d6408584b503260344074810b02ca379c02a85af1ec220443c0883310864a9c82192fa82cb05940a2810a88b74f7c5c5888108b612a20b2c10b02ca12d603984e282cb042c0c984b501d2398c02280d1032612d40748e0d00aa00c4108909509ba43545a0879925f6134c1f3814b0daa302c81c410b89ca039406784d9021601ec0c9853b014a13240b2805909fa53b46f344fd82161364437807a89cb042c271c4b503f214ec052854709b22ccc5ca812089b70724521410b8326038c07480d11a4e042c6a244cd89b210a2265c6871e39132626c81208327064c01884c91ffa15cc34292448993046c0c984b50696151c0398b330462068c63284651bde12ee2d790d305a1068e01880550d0e486498c92452802216442e82cf0daa20fc3c292471e6e4a9a0c9c4b518ca068c07181490a76068c25d816501c6136403d84b503f2064c2648687285e216c7bb880f242e192a264cc65008206ac6f7419391921e6c421924f0b0e14442c181930b3d12ee26c80e30851068e0d184b518ca0d2c0fc853b0a8e2ccc25d8165099216e408890d11f6d132625a8c65099234842468d2e899312d429d8c65034612ec0b28ce10646010416a8d4c8977358c6708d248347136413a842903463bac3c18781106a20fc97d92470ae6161c0c785a0834709d426c842901c6068c25a8c6508fa34ba25ac1f9008a42045f794bf09b210a406884a889571d046b286e88953340c7c58280822f383469781171c0912960378d2684ab068c69241779b8a0ad46c44099801a118a046d35f008e14ec03d84a50606034c5ca93df26ba070c146808d061a14ec06984f5172a070c023830326ba4f7c9af80991a4234a468f8681276a00ec1ff940110b635c42fd838b25a5026602a8099108a05e412a4099806230a46128ddb1ba61a042898875248a01fc30d8a9c811b01ec02084a9011a353469f90f107fe08140838be0811b0b9c13a8099011a17ec0bb44a9869609d46978de100aa00c40bc829904ab4aa433f8254851b1a3414644a7817203fa252c5470526128e50380fe892b34a44228dda891f0c3c8fd402784c6009a246c687290650ba12ac5fb04a911d6a2584478d5a160496c4121885201ec090844688bf15cc0014121824213d43228547087641046bf4447888e117a237c68908b1117e03d842908be003427a803d08de3e1c2fd847188c63622237c547087601ec214845f007a13d40068f8708db17ec231c6890885117e00685471afe017c6da8dbd09ea0b4442d87c3106a117c6c791af250231a46ce445f98020e7222ec51105e233d222cc77906663a9222bcf411d4911562f3809883b31ebc1da81d8828b0ad434084f5276a218445292a1208200c49f18144889f53a49b0443d805e17fa214c43d00f6048427a86450a8e1a049da904110b621647bb87c3106a113c21d8dd7250215cc9fa8428889f160c7fe8c65089b3d846f24447824201ea21ec07b024210f204dc53b0135110e3a08d650ef110f6142843d00f510fe0fc916c887b151c21e843f087634bc2c580e51c1910fe27a8443087e37842c18ffd200e37ba221c547087510fe01e8cc4887b381421dc05f00dd10de27a803d280110d6192881a8357179c0d544318caa10da214d1af1bc90a1600687410a761a243b587611aca1de424391250eae1ae40598284882f1d0429d830b0d22513c3328d65241a1702205c63f1e810fce27a92370b1a216c42c817121e9057e01c815e80531d341898bef03fa00a463a409980aa13e401892370132163442d885902f220d441f92fb09a6221c26f43ef8f8646ba1f5c3ed07490fa650e8de487cb287470243e38c0650020ecc03903b10f7e27a921283b3074c0ec423b80be34ba046cf65047602320a2c05b276a1a0442c91df1db205148f842c780220b1a1ecc0311f0d0ede0bc930c8767539c3cc43af8bf604ea139c179102d01ee11283af04e636bc03d8d5501b2519c6fb43af844a0ebc6fb82731b5e128c73e43af80f608946aa8547143a09cc1128daf194600341d4c6890ef217ec199942305d50e9e0e6808e87430bb473d4015802a1d220b7c01502dd024600a8090856300541584397802a10d21c9c01528a90e1e00a933e86f700548a04375802a3e821b9c0150e1d0dae00a8dca851f00542984027802a009a112c225051e13d4896428f84e608942a38f4f00f634442a38645143a0c246be4225844a0a3a19dc30f25dd0a3e147827300f6151c6888f4f1b660cec06c8d7d27fa501c6d485fb007a50042e5883328f90cee139833b1b520c3c308813a86c7216c1a9d0190fd64d621a8c6111fa50a3e147822586a213d403d8547044a005a1a8c547068a01bc7688dfa869f151c198c2b701f90a3e14782731b660cc4139807b27fa3442198c2730662363403d8d111b5a36ac01d82b50d0a0b446be885b10c2018404187eb0ff241cc0b8832523a2542417c841f084244a2198c33100f609cc68882e5060a515a1a6d34723a219d4047433184e6151c07e807b04e6344415bc0611f710a3e147827300f60d34198428f851e09cc2a3834f056e0d1450e92c509ce37ea1a7cda90677) (q (ReplayFast.packedGroup 6 0x941848d0a8037051426c807b004a281c0bb868100360a341868d80851b13d42a688591db220fc464808d05da010c01281970a2241cc163804d0296137c6bc858724fe15cc1c7401b804a0a342a384d900350a362a69501051905de0128176851b009468584651a290a1604481a3811a055e3088462828b023430886450112118a090c5390b06319c254408d804a0a140ab828d1afe068c26c8121011a05143de8dbc84ef041c0e6813483ef13e43c087850b9621b20abc1a309b20a140908231056a13e40ab8ed9107e07dc8f89247246e176c869415789f200bc26e84d325f61b5402a878110b24f5403e9237059a09dc2d9876f02ae047c2af87b885a316dc14742b5851a068c04684d9050a048401284f920820abe3de8d88851b023414284d901ba04820d1c4d9050a04840468025034603bc68941a389b20a14090808d034600945ed87bd1a39068e26c828503460482142c77109b201ec27a8a37011909560fa87b0834703bc0464193849a05c4931417faa920102085c39103ae000a046c08d02fe136409080251b6a064c01e8c05015e13d4085867f0dd2070c0f781df03ea36446cf80590722041c23184590bf615cc87784d2821700946da819309ea10dc3fe85fb0ae6042a0c9c4f5004a151c6e2806f0fde13746c0417f868a05fc046854700de3b446fe417f868a13d4826808d0a8e045e76881bc811b02342c58117004a05fc689803100aa19145fd8bff09ea1a141688875248a500442c861b0daa20fc30384df11061624a44884e82ff13640908025056a035c6bf41178b160234012854700de35fc27a802519c236f2085c68919d50236768808d09ea00dc3a98547067a01bc702408d821613d401b875321821e3c94b8ed10f0a19fc638808c821713d426c907f2032216c465920900f502362a3806f022d01fe1618638804b0094046804706064d7403f408d814a136409080e9004901fe27a808c804b13d408580a50a8e136404681e702fe009403f80e3019e37640c981bd210204820c9d3b50d02064a03fc08d03ce3f8c012854702fe129403f81bc804b00940718285011a079c01284d901c601ec067817f0b7214ec08584cd26be068c02084a1064a1a1493741a3851a0952012c08d03ce151c0129081094614ec04681e7004a42040bf85b9046203440d1828d8b8615cc342927e804b023410580a509b20094068812084ab0abc6ed41a3821637840d18d1e804b05fc04681e70b7214ec085828d20de0954343802484ab045c01d90ea804b009412a428d9bc2347c21e8dd682ff05fc046820b83ce3f8a0d5d2c90f3d064e42d803b248a3ddca8f417f81720c240bf810b032638ea03fc08d03ce14ec2dc85c70e4201fa0bfc08d03ce16e429d85c30ae613749404165a6b6169205bc7dd04fd023608584d9016e05940bf820b00f6023406980e51ba62f5c690408d816e05940bf81ab0119082e07480d11bcd06ae322854700de379a0bfc309011b05940bf808d0356034c1468dee835705fc05284d901d20482046c4d9035601ec046816502fe082c08583d11c3d06ae074817f811a01540b280b70216136470d81ab00f648440bf41ab82ca02dc73181f3190205d604486e8811b06ac05b816502ea10a4072808c885302dc0b28175099906ae05b816502ea06ac731417581c603a46a2407f8d0201fa0b2c4b502ca042c0ba80d301ca10a41e88de11d6234ba214c53b04621364052812101ca2e540e1935f100608143cc87c307a2010495d823109b2029409082750216115469f43d189b208c4052828d024105d605b854702ea06f40b28231035713640528293024105d605b816504621364052812126be136c02c416589b201ec04480b70a8e05d407483d102ca06f40f980b701a23104374416581c602dc0d581651ad506ae0f980e3011202dc0b281aa87a302dc074810b07a203446ec43d1816e042c71d805909ba00a20bad1f902e906f60378e0c83572f2c374417589b201ec08580b701d207cc0448e3b18be1ba205bc0b70d0e153442c8ed910c21fe442d881d0fd63ddc25d83d1035601cc0ba80b70d0e136425d807b035621141a5847882eb4d7c023868709b201ec1a5810b100610a42509303039205d20d5c3d126be02dc343854d10b23b6443087f910b620743f58f770c8a12ec2a381ab037a10cc50e8ce11bd110ce05b86870a9a21843fc84d90976542c03d41bd891a02da0d5d35f0d0e191426c807b0696042c2a381ab037a351c0379005064634820ded35f0d0e136403d834b0216071440181bd085319142a3806f092906f6023868709424c0c0bac2c30c920ffc2fd82fd02ea10ca0d5cd31100601bc68f40b787a206ac25d8293016e0f441498b22816f015426c807b032602dc0bf41938216064a0d5c3d10356136425d807b052635340de886f1bdd0f4626c84bb085106ae25d84cd0356033c046c4d9011906ae25d84cd26be136403d83d1035601021e8c4bb0a8e0d2c07f84d90622011c04f82ed0c2214441e891391ff62ac471a44cb90060fbc3cc44bb8976038c265851309c64d7c0688517055e37a228bc0550529138e02a86450696151c037829509c5144e26584bb0c8a038c1a5854700de338469044cb899612ee25d834b0a8e144c03782b51bdd144e06881f3097602242328c310dd113f61ff82fc89cb) (ReplayFast.packedGroup 6 0x182c1a181998d062dfc5bc82db16f904762b485550332047428281312ac2140a08cc3b9078a1abc17a944a818b14140f9809f0d561884a2586330bf6055426b8b8b0ae648d482d85a7023213b4062800f05610476018920b024604748cf88b30f3220d4268857321ae0bda08ec04f0062482c27b8e9d023a07aa0ccd20b024615a40f9853b0aaa2f745ec8d610652180c35e86ab03321414310944b0c660b0c0aa8b8b1a7a139e1c8827f076a225c6e441999ac20664279949c83333584301920b02460664a25828105860bd469e83cf0722164c13f84e70b3915a660685558aaa157e17680430876018a2aac0e300de15546c381a51b75155634180e324160c7c5aa823112a62d7c2b982db05d515465c18d58836706cc2a7454b8f0a2dba0b7c5a702de16922a4c82f116507ae04f8d731c86467c02281eb09e6063c86d85a50afa10f40cc91468a630714932452f905e2332243c76b090e1d8228fc5a50b4e076c2b3851e82df159c0b745299026216a249c7692212124c130452782f22a3a28fc5f302dd0dce2a18a7d171a165c2f7837303b514669ae8437044e2aba28bc1d313f9144e39093f683330efc0cc8a5089f33da4764443d804210f200ac5850afe00520c4c505031216442d244b98dae0b0c19587250bf618dc30c8ef91142229c80c87a120f512c602182ed0875066e04c850904ea0e4427885090e02550ca258cf50336062c31192ad0ec2121c1ea44338136148421944558a1218ea1b9c3730ec21c5422a828e88ff1d14229c4530ed510ce28284e909d64c7c2c786230c421ccc3b584b1097210ca156c68306561c9436b8eef202a232483c93630cee0ab4984805708fe1ed2278c60304ea0b0c19c827f0b4e139e3ee8573107647ca0ecc4a1072210e40ec881e89c720bc83c44dd864a0d4c7de436b86164f7c3a6940925da4d7c0fe83f90812294a111c03109f650020b0c1e70b7214e40b08f9701fe3c5c11180c906d50d8e1b1936089b7027c29c82850e9a07f4189852315360e5c33044d3839e02b43c98777268d13361038db88013002450944b5896a081a25dc03d09f64ec2132c1f30a7a1d341898c1c82b70e440eb90c10f1e1ebc3c58ed90f261f7401e8107025a04d40ad84cf04fe1f6c1328f30896f07d425144b5a64619e2214cb9d159a177c5cd442594b62cd42128b3e881f1414207842887a30f4478780a3051d12be28a8cae87b313ec1ec4181847e060221ec0110879068e2db81a2889714e422544a5864a012a112c4d904490ae62c182b88947141431544958a72405a246c6f117c50f7629f85f483030f740c0448182de168223cc0431ff63cac07e446580f63a2222ac6f30e2e1b0c2b685690b4510f62b7816f82de164a21dc0670a0e3caa21bc23b196237e2219c067081e141c214d17923de0f52207c6f728810f7e03583df171910361fc841b08130fe41dd84811e5e11aa1fcc46908ce0fb479743f3809e49d47c680bc87cf482494c8cc687bf165427843d18e3a10521ccc059072237621cac7bd00f50d3e1a78fe0871f02cc555434f8fa21f3c3e18ed9208d0d1618a8660867b072c5d58dda867715cc196c5fb09a90c368398e3f1fb90c2629c83ad0dca1d1c2e442f785823962142c31305ed04fe1e1813e8477083454440b18a72197c05885c0823b0b2c777934f023a1e6a0d5c5750aee21fa08ec11d00f105160d58eee804b19047a0401b8036102400d8ed1003613d40128547028a0a1482c8a7b01ba08ea142c0370a8e0a143a984a4850b01bc69740998a2233f2046c7330d860f542078468804b0094196801a804b009404684d900c500960468099004a0d3a032c2ed032e019416393ce822f04a4312409981323b4400d4099850a045c322801b011a151c26c84f5006e01bc3a980af1bb231040e581d703a2026402c428d832e01940fa84af04c10a1627a801b011a0bb4146411780360cb4142801b0a8e045c19e81c3011a0bb4184833b06190c2614280890036023426c833d061238ec67381cb03ae07440208099813201ea19ec2850036151c81d84e70d0a06f219dc4f322d90c369f5801a8613263400d42b58d120cea146d03b14f241720fbc30103ed0266206806585da010c288819720e6498c03284b707320fe200dc09900b60f7c00d41a38e62170204cc025034602641468d0a8133068c012801b09ea482442c80991ec235ec340885d0f0a216c41a808d27aa211497d81711af215cc8c8428d8346009404c82b5003613d490488591ec235ec9fc828d1af10ad60d182b4813300940d18d89011a184400d82310131068e2a3801b046210ec00681a2859b14e49f6428d89ea1a0414642b5803608c42a3802501f90a662c291aa851b009400d803b011a0b9c42294011f56342a0fbd31103f60e7ca6041778e9a07ec187839f08d211ac240841a82cb0c3c9aa406380860bb40cb8511013a018c08fc511032e05944a9401b828a136403d80250a8e006c1ca811f09f203bc78d411f823e1a049da8861114a4a8442e878510b2216c41a834b01de05dc184883f248e21d430e861b011a09d40128be700624bec9ea940126321b542ad83e71435047e0128d8909ea0094046805b069609d40778d1d006207dc14c92752106172c1f3883307e64bec26985b30daa302c3b78103023e3664024814a82ef))) (q (ReplayFast.packedGroup 6 0x5a6018829a824b02d4048806f024a05a46fd85e70d0a153c42d88610fd61fe4352818b26be542c020418b840e0f920b4cd0500de006c70b811980ce065c8398118824b02d4682809100de05a40c5853b05da0ac42888ba5024a0ca20c5c1690abe1a920b4c091016a34140b4806f03161a940aa81258d0a02cc092418b812202d46828169003601ec2f386a50316021e288808708e9062e10681fd03ce01040f68e6c8303179c0d941698232038c00d8dcf006e02a43c581972416047c93d804102da05a496e92511cd90466284819712a60624119858128960b848148fa3090e16fc24940b5812202d40c081dd02322ccc343818b006213ec5c34213955a40aa0c5c53b03e6006c0378baf176234ac0bec50505e904660c08b33016a01bc048818103ba006c0be81f30d0e14ec90581b70a0a062c18b81191692066427d8f69262634a4787842482fb34ac0be8e0083bb02d40488181166607cc109853b267a01bc13a868703ba14141a182db045e0ca41c18385064a2da45b68a671dc22dfa117c3cd0466241ca5541dd8d0e483c2b981dd003635b440282c10e424fdc6a4421383022ccc04880b5030201bc0f9853b0d0e482c0db82130312141408c818b03323da4989822f062e3c3c5a48aaf084a13ec1088d468333141431d8cf5174a1884a2c418ba41606dc0f9853b27ee066439e8731075a0c5c0c5842526ad084e0f9801b0d0e084c67084f309f6111c1d68d5f1ada34ec5378d48842707cc00d853b0d0e48a42b981991abe077635392fa8333180c0cc41b7a97e12a20c0c181012202d4071800d0d0e01bc0db82130bce0bb429d82b10a222e940ee83288427038c006935f01c637d461c853b05622a3419481d9811e070ca6441b78302024405a868700de06dc2f393610036216c7bb81d902aa07760598b5483b351b470041b781c61a1c0d0cdf11b920d9c44985731ec20a820c0c06f012202d40d081b701c6003429d868700f6141c17682b1174a2a340c08328824b00fc071935d02490686071803f0a761a1c0d085e7041a2b3411385b903ce4d749bb83168343038c343807b02aa079c0c0c0b3024b089c11d8aae816b1a949058c0d016a0244037855f063e1a1c0928d7f1b06180c5ad895301321b8415d8d78824b00dc05487930ff21d4c2798687063e2d540398197142e0494254833d14b6093c12e82df155e2d1c59a85d70472107c5b18ec5167d04960cb82330d0e0c7c3dd81df0b72085c9fc81250436296c12b8b4703b20b546ff40b5981a157c05a412583be49441308cad058d02d6048806f181a068405a81f50e8a12fc3b383191d8e119a05ac31f0d0e065c50b80b5155e3e2c12782570502296c5a383a505aa2cd409281811b261804369908c816b065c50b8b5500e6080410985d71a062d8c7628b3f016a09745a382390846107c0ee40b5832e285c5aa8a5b1ea2130c1d28b5f016a2cd20d0d20b03be16e410b87bb0d0e0c7c0d08aaf0436095c18f8687168e296ca5581d900361a1c9fc82d51b6e3a5c28384b885ab10bc21581dd96c2556c59a41d98d0e0c7c3018b5b250e185c2f790292a850686100928b16aa175c8838b62812302440d08b3303b239bc0378e191d1a0c8c8a787990f8646bc04c8e4683b31a946848b3305ee1a940f385b9007e4f7404d8316834301bc0488e190342038c6bb81d91cde16bc10890950f321f0c0ee935f06460b5409141dd9cde482c25481231e32391a0ecc091034214ec2dc93f70fce076410d825722110766398818b251506860378e191ba200dc0ec8e6f042202a4924878b0eee3b640d0905683b330340ef85b9042e37440378e191a12341408e81d90402086c174804312f6016c21d8eb483b3077c0ec8041097e3d420ecd251020600847db8e47008600dc0eb92b70f1e1ebc176895505d633b409a411d9ba201bc70c8ea121821e2c76c811d040241e208ecea103be028c6e88fb724a2391c08e92a30e8a12fc0ee9289159d04760088123063e075c9708a57262610ec21e4091823a024459941678b5e138a048c11d00de02440ec84371bda0cfc1a7853b007e059c6278c4b05620ca21a7c09100de380c0ec94991bd90cfe2d7806f1bf2361c7d480991bbd076603780911bf21a940a48ddf03b2380c62782f7951a0ac628882ed0c1618f20ecc60303ce14ec2dc809b21ae171c09185730e42074c0ec41ed8b5e07241a741eb85da1c020f0c603295a47ca048c06f0122010c352851105da4fec5d2860b151a089c21b816726be14ec19483c3078a04fc19f81e0831728bc0f6409180de1a9401f809102aa059e05986830a310556478843302a9024601f809f0a220264223944b010e070c0f3809102ce180c74e8e311dfe3962048cf730c2e1acc35f85f30a3e02440c58142810f14ec01f809f0a22025c043823324f605bc1ba843d065224242fb8632833314ec2dc90d70b8e15cc390889b23e5059e0f38227086e0e3a0aac03f0a76059a08ec555023a01bc6278c4b04620554606853b03e60ca43058343064a06620aad20b024601bc6968c4f1896380c301919f059647b42798e15181a14ec0f983290d561884a25863302aa2e2c2738dde823b15a40f9853b0aaa08c4037811d056207aa17ac32905b7182c89e42b1809e0d0c341854906564c9c2e78b7883d72f745ec83290646) (q (ReplayFast.packedGroup 6 0x37247bc907880cb0e7c1d88cf90b764c3ca1883d480c72c740598a6280af14443448fd314b219741de83c9098e1daa026c1550d122874071823900c6035c02b801b009a3704258810a809b018c06b801b0a22065c119815500ae024c01b811d20e6458414684b100ca013471b82010396442c117411d83ea055433f810b1d2206f4755410b8632047a06bc1550d12035c031805702aa065c55b8dc5021636d40218216821719fc82240d780c613d4279815500ae19fc0cb80d71b8a370403390731b6a169c01e86030ae6536206bc05709e6042c18d80d682170c7c83f878f106e13cc0cb8059046201cc2d380990ae616041d6810b1c1a3a5471d839102b6075c52781df1cc5042e8f994671bf9018e02b8dc300ae519c705405780ae010c176843b00c6015a06bc2ed032e11e42fd8fef05d5015e08e80e302aa035c02b810b068606246bf824f0d12038c18c8dbd023e399c38494a51b6e1fcc20182c1085e36740ef8a4c8313055407180d7031251ec3448d888313055434480d701c60c8c1a18319216221242e88b24821719fc6dd8d8713f21a246e8405782aa1a240858037023a038c0aa867f063202a43c984130eee047c02b946707ca37fca5284dd0846474208fc50903ea047c95184bf0e8a13ac98f8567255611ac31086e51e461d92085c0d7021504760aa847b023a038c0aa867f03121a2400d8d851b7227e46e74189823a038c6c38dbb1b9a016c0c4411d84c2042c11c81e082170554344811c820b0e440eb812c80af00dc054878f106e1ebc1188073032e254c04c85810ae60eb417591f30c0a010402b825d0722075c0858b37026a0414426405781521e2c76c8231279a3bbc13d8057141a213459b41e1803600dc054878b0f1e3b6441b827f03c207d495184bf0ae647cc70b81ed20f1078600d8037015209fc3c788370f5e1e2c76c8953013215cc0f0825684ff32f465c8e0103ba3a7a0f0c03723e6385c0208eef0722075ca69411d8a22254c851857301c641fc3c58ed703c2047470c8e47228639ba130c23900dd09766eb82211bc1095e00d8e2f04423912127c32b1afd07763c981dd0f15092e2fd8c7c83c31e3c41b91f303c2380a11cc68902a9085e0f58216845f2874021819703d6006c70441ed84023d420f0c78b1db21e4c45287f9197e330c15641bd8c0607b20dbc03d03c1066e2d7844882fb4fdc0e54155810e14e43a0876b090e1d843ab87171efd02de2438094810f024404380b71d5a066c740804b02fa35ac00d8eab033238ec0aa949f1cc5055600d81551d55066e756804b037a038c6b581f30a76339c194920b00b2066c71d81b70522398a0dbc04f0746435a0cdc01b1d5602e40f98583036e3e6c556417d9d5a179c11c81bc810f031403780ff00de024405b80c5010e092c0cd804b033205f46ec8155293e379a0bec5e7041a0554113868115990556219853b0a0e079c0aa822f02f9066e037804b01fe14ec64c803f0332388c2198059033639c4158817d151a0762125c08700de03fc73f81991c7214ec671804b293e39840f3817d02a906662838cfc810f01bc0cc807b0bce006c66d8e09041a3d6c6b380870496093c15885af151a397a043d35f03fa021a127ccdb00b2092c1588a8d292e397a125c059013238dc28884471d22512c1c884f0833301bc07f806f1c163aa473f820d23e21e6402d8ce3007e203c34f85a91cc2026c546935d05620c5a062c24f012202dc12580c50096482c0cc825700621a049da8223248a21742fd85730a95095e5e5853b03e641040be8d5a8333016427984fb179614ec0f990a302fa34dc6ad81990722180c161827f076a225ca50424ba416031409b825704ea01bc00d8d6719aa3364704803104964ed212bc0c5026e095c00d8e9084af0d5c02c424f81c602da0c4c8e71dd90316905806f1c16038c6b48ce30096093c29d81f306521aac062817d1d262b9c42082c30a0a512a062cce3009614ec0f983290d5601646b4803109e6428c0c4817d289638e474980c505862b9c1c88826849f35a4671804b1d5204dc29d81f30652093c76c883f23e241ac9d7424f8d7a3aa4018809f0f0220cc40b87ef09a205c47498573008e09c424040c38186360211cc20d1eb5085e00d8dc0816f1a9490580b6823f145429087e682331bd427740b78d4a024411c804b003602dc6e08119181902de037804b181a006c02c811f0232382405b8e5e823f077c2dc82170232047a11cc09100de382ca338dc283db0fc483f41dd8ff2229476c82ac831716e404d412b8b5e049610884e2816f4b743c58fbe812304940488b32816b179c4294091812201bc05a8125016e006c70b8c531a0a303429d81f302fa07cc29d86851a5e381427d801b1c2e088c3fe85fb0ae604aa05bc125016e024405a818b036706046ac418b89f6013c9098550816f062c04880b5024a1a1405b412b8312141427c8198816f07cc68280b7025606cc01884fb02d2088c92282c30bf615cca0692351f3617142db85b5155a51c20d9c1f30a762f940be412b803604ac5a18d74816f006c0d981dd241602da0eec03109f605a42a69245059621642b98ed921ae425472d40b780de34146b1803d17ca01040f9853b031214140cc81b706520b0c69f8621018a0e44319883b0bf602da0d9cd7509763a7a0c5c1251819) (ReplayFast.packedGroup 6 0x540098bcb0a8e012c00f81fd005204dc0ac84a3166505660098547009600a400a8137179616bc00f935f1ab6067c06884b71a4e35ac108845b0fbe34da014c01f002a004c2a380291aa22ccc9e3872d1a6d00a6009801526be356c01e80291ad606241f14029802a00a4132883704a1007e0098159002a027c5e5854700962ccc07f801b1ace150c00f8159002635441f3805882b300540f98059033e14ec0098bcb0096034400d8d271ace08440ac8d37039a09e20acc8811716160c25486df1f36084c2e140b5802600540f98bcb00961ba204ac8930c9100560098d15006e00546a880950312340204ac013002a006c6b38d511a2a00dc5e5804b2aaa35142dc82e300a714e43a08fc908c61a24028c653016100560098d15002a004c2a3806f00a100560098d15002a0146a338d26802b004c00d8d671a2a2f2c02580a10a86005400fc4f3045d0056009801b1ace14e401b804b0e8231c400a93f70cfe34dc6a285290a99004e2a3805300a22ccc028854700a601bc01884fb009602540f980870cfe49142a682230ae621642fd92a321ae48d47cd85c51db21cf40ac902b003e188405a85f900264f720accc41212a320205acaad062d0256028854700a6021c33f803109f64a5c04a401f8a8e01bc00d8eab003e382204ac54700de371400f8d8080a7014402980950a8e02d407f40c388863a946b28332816b1d0401884fb009607cc2e28573248a19fc255409580a60254344804b016a01ec1ec85fb088502d63a0809f009629742a180b50b0215ec3e5876106f61adc3ab40b58e823eb429c85c10166513a04ac0d100a7014427d809500a602d40618daa80a721ec29c874127ee02d46c88d8100a6367a05ac159038605fa04ac051003602546e08169016a01ea0b4c01b02fa05a471b417d83de056601884fb0e8205642e2867f28f102560288547012a04020b4c5390e8205f40bf409580a205a42a18a5d014200c427d804b0e8206ac2b9857b0b0249143e5837b0cfe1adc04a41ab8a721d049fb92a31f5a01640e1817f1b3e4d946c8417f89f60564971924282d300c427d804b002b07bc2a18a5d014214e43a08ea7282a14ac1ef8573002a49142f7867f2229054e0fc843127bd014e01884fb212a041c10887990c6254d496540258d221d040a98665289e35942e085f10049014602880d300a2012c02981690102006c348815918260f642fd82a682d302041ca415989f631c2040c68d14ba14e4050850504f60a9a029c05109f6012c029801b010205640da8dce82b3151c0844081809601440408052824f09240e9804081030f6427d80312412216c41a84d10ae621743c285fb0d2e2dba029c05301ba01ea029c053006213ec0408a5d16761414311862114fa16442c792970cfe3c2c085d2ad0b61020606e8db280a7014c17385050d02087c111405385a613ec06e90411b510146025815902160144029830b071a0f62029c0e9061614ec61c868d08b215ec7e440518216056401884fb024e006c028830706060f64904885b10ba020c41a878509a21b540b481d902f23ac483a8081000e014c0bf4169846205240f0804107ce37ba028c1590216049c29d803109f64f7c0b4804726be2e549ae81c3037e05e41ec92090bce3ac442d885d10c637bc6178c2b106a417c3c287d50bfa134483a8081049a09240d5805300a20f8423987a2837f13ec6ed83e71ba505a69ef8127003614ec01884fb02d205e41ec92091d62216c42e8083106a1e142689075010215cc36a800700a60b0c0bf808503fa00441018e171c0a37bc2dc93d1037e14142228a548407180ca598de482ff080c301817e84071db46f28e0125a2074c0f3850514fd05a66f08b2f1bad049e27d8127060e0c0c074816883c34ed4820844d10b107661508de0824f14ec0748127008e4d7c5ca935d03b237d2093c0e909f60a6a085c15909f6013c08592130616049c9f98256824f03a4185822700f613ec282823b1545042e02784fb2426013c0ac8127060603a400f810a824f056429d93df01d2080c0938047172a4d7414b412782b24f7c0748203009e13ec093801f1cf20aa40f0854c8407007c715412782b203a49ef820304ae023c09381071f06190a12bc53b0b72079c457935c824f00c427d808f04764b2c8498799106a13443f7812704ad080e27d8e2b1c4a0d5c71041699bf621946fa415989f6005c025815902d235f41ec85fb08e235f41ec85fb0036361430182031afd05a60b482ae855b16bc92641698d0200c427d93b5248a216c42c85731eee3d846bd81df295217120acc159009e13ec025801f02d2013c27d921317f20b641158da882d3484c6d941598f7a007c0de8505098a0f5c34b87692416428c39891070082366471e928b0522369a00fc68109f64ed443088a52542216476c9041009e05a400f93e323be056484942a19bae0d5c6ed429b9bf641046f8428d84ce43e483f42818d12136a13fc20d129109ee22c860f06e505560aa8d0a84c3013c0e48205148245da02ec05d0fad0976346836a80bb01743d9425788c2388211cc691070108be53e82178b1e0e5c23141ed83863a9a0f0c67f093106f600d8dce832f144c7d241198dee04620c4c5470cfe021a0adc08f021235320aacd1d0212344208fd4671a51047620a871b07a1042e8e48e7881af))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc0098d2f03660054009811d1a9a007c0298547069601bc00d8d751a5e1a140ba8573000213cc1a5806f1a5e2f9454692410c4213b42918aad0336358a0bac013002a04746a692c1003d0476009801500a6151c1a5806f025634ba000c685052a00049224051901e16a404d4013803e00542a38013069601445994081845a37d2028c4fb00621a1492285732586151c42c8b8300a248d42d494c480a315cc1a5806f1ec24b046f7401f80a2007c00a854700a60d2c342806f0102342c0c68d10810300542a38053069601bc3428051003e00dc04080a90a5a1e4c3c587f9114a3b64950811d0656077483c835b047a2efa08ec5e71a45020600a854700a60d2c03781ab00a3007c2a380130696040200fc0150a8e0bcc0284015803e4fcc00f8081002a006c5ea864501120a04040801b002a352468c811d1e7601ea08ec01b002a020400f8bd5023905860fa86e8803f05d42dc816102ea007c1a5854718ee04020bac01f002a006c0408d6d1a92065468c8175003e1a1400d8d6d01a2546c03d41958102006c00a8d49003e35b401b84d282eb0b04695416183ce3a9a0aac411081500560b093f302aa05840ba935f0102005434281b5064a16bc8588f891a4a1e848a7401584ba00520bac16127e605540b080d3002a03449af872d0102073c6a78d43293e34d20b0c547003e0d2c0ca80ff0a8629740ca801f0696055429e809f0c8a02242a381750b72058414786550c7e19047a094a282eb065400f81550102076484081f9064a05d41568d39293e354a0bac01f0d0a05d4256808e83b30654040801f0d0a0c940e78d4f1a8652546ae41cf8d0a0a7c10386190eee2e3443093fe832b05540f99081003e1a1404081951fc6073c6ae91271a8d073e19282ad036b34846a1819b864a42c425a85dd10910656068815482fb1284538936082eb351ca85808e82ab014c1a5854702aa04020acc1c7041d05560408645011205540fa8159175a128a0acc15503ea1d3429c80530c8a02249f584f310190556029808102b20554685832b02ea13cc8518c770053343468b8d0f005249aa0aac645011205d42798a7d02aa2e320bac08102b2014c68b85392586216c3f5874127ee4d1c687415980a60d2c2a3815901f5056e3a084630d12183c3048d65205602c20acc05327d613cc01b868517a505562c88a5d0c461a2494a40c38e82030a08fc57308dd04760fa864502e9025633f87410689020627d8013258621844528685044600c4922885b0c8a1fac10386d50102157440740818fd60c941be8081101e19e433b87070bd643f2040c6ed0dde19ea029c01f182a0052028c015003e1d141eb401f80a214ec00a815903ce2e5400f8013010213946ae8053066a010486586810c063c0404a408181a614ec0f38b95297e014c040811d28ea09fc692411d9ac6224469740819a46353c6998d5921564f0451540538a76079c5ca85b906163e5c0dd91eb2406122c20a811d0d521adca0b8571281501460ac85b90036007c00a80130096014403d8d1917aa519c69581b51d4a15ec029405182b216e4051801f002a004c2a3804b02b6014468b811f002605642dc801500960204694820d22ba1e6480c81ed248501462a3804b0026005400f8159014616e40ad805101f2151c05c815503aa490c80c885b00d6150c52e8697241213cc53e8b8d0b22188c0ca4051814616e40ad819b00a22eb4685820d22ba1e643f590ab02f9014629c85b903aa490c80c885b26c219fc3a0844300a200920cdc5390a860e1c2dc80a3051e190431f8a5d05c63d041bd87471d0e1a3428283970c7a4c4c373415b9a222f0c0ad8d590a7207842a1817f851e18fc320845682b74164110868109e6353c83f82e70f26104c2b1411f8082042408f41598096004c00a801f02b2056c6a98d47293e179c2d78d3910ce01140fc87ab0081056e069822702b6023c690823b0bce105c6a686810d2e2b320adc0d3044e05fc0e4819b0352056a0cdc1c90a7607e49ef8b9506be066c1028335144d066e7c28d2482ff05fc691415ba93e347a0acc01f02b60054009804b02b2073c0ec819b1e76351a0e7cd0f1a2234742d785e710cd066e0ec80b52486406442d8f3b28be35320acc159039e354a0acc203060a05646898d0f0336342a101c539004906a61ff820503510786a338d2282b7007c00a80130096006c0ad807b1a923cec68c415b8172151c040815502b607666a994f9011d073e6a38f3b1a2d06fe106893926c106d62a381091ae906a619a915d0f321f0c3f582ff0351056e2a38f3b02b5007e00a801f0363077c26286972a721da410d9107290906aea338d2e803f0054074801e82ff0ffc0bf4169a16e528200fc015002605a43de801e82d3005400981691a1e0ffc06e8d0b02ff16bc19a81b082fb0b646894169806e126c05a80dd02d2353423b8d2e82d303743ba8159816a00dc0ac80ad0f261ddc85290ab1a41056605a94c91a8502d60e7820e80534fc468781cd1a19007e39c8d16802b151c0148b330026005400f93f31a8900562a380291666004c00a801f1a8a079c2a3802902c216e429d809f1796012c07f801b1ace150c147863f0c8219547a08a008053004c00a801f1a8a0344693853b27ee1c8405a8d6b03120cd4a52889308263b64438886122ba19e42eb9304803f) (q (ReplayFast.packedGroup 6 0x3640268025044a00342de80c48013009405285470002049c004868d00020bc4012801709e62e94062402580ce02ec012406780020094067800d0a8e0004004802501ca013403d801b1c121a1401f8bef00fd009600085110226009400486450112019c08c8543014208ba012c547000200941a58127809a03f2089c547000200941a5804d00f61a1400d80090c8a02249b0885b0fd6055c2664025801219140448001004a028406c8c05003637042a1821709d500960048539001a19140448d810d1a1d041bc8024801b000400682ed06a20022061c74308a500564348a9e801b049c33f800d0172002432280890a8e044c7b687410886359400a80bb018615142bd8396802b044c00682310029044e00481270cfe1d041bc811282cf336c0624127837e0032089c0090c8a0224101400d8002069403d8067001a1424085c119018b002432280890751003600681a500f602ee00080090a7a019c28481190c8a0224231846f0af644940598fc8801b069400680158172151c07e400d834a00040728da900020024072807b0c8a0224178918b1b1a118c60a85fb032636b2004c0010a8e00341a5804d001202943524009801200042a38a1d017600546c48113001a00240008547143a00541a5804d0d0a05f46fd401581760314093935f001a0054004810b0081049e2a38001001a0d2c0ee410b82660032062c0010176010c0048547001a0d2c0268cb300f636cc03382ed03d63ee49af80410582023c0f38a8d104a09c430582a2817702ec00480010a8e03141f2800d002a113a062c0bb001a00540c6800c817700342a38001069601340048a1d1bf639e4342819a801b031405d854704621a940008009018a006c7558067001a042c7dc8e3a82170024006810b02274d7c020410b8002151c50e8009018a383405d801b1d5608342f3800d0086074c0f58171049245ac8ae40c58002003402180bb0a8e2874004808905ca031401b801714f613cc0898c531c2e07ac8c581711bc2179c6308f9303a237bc3c8941d0fa619fc0ba82b105c6042a089d467018902361cf811303f60232062c0010a8e287400481670176000400682e50086002407281bd03d6462c0b88d99066a179c10680bf0f3a30543e98126801b02ec1188547018a029435280c50002151c50e801709e60032062c0bb0002151c50e8009018a05a4706416781ca3622062c0c501ca0002062c001001206f4283800d8d2e003205dc0010a8e287400480bb018a0764a338dfa80070e4401b8003025a133c00587da818b02ec00080e5001202ec00080ef1b6502ee00480010a8e0134740409186960242004c009213e002405d8547014a1a940008009017601ec01b82f12336186434b8454817700042a3849b0099003600082f12a2e11747b980b6801302ec00481e10312151c000804d018a00340b38001007e07ac9af81810bce4d8442d88611eee1fac3fc88a52542542c97f880f0c960df430085fd0b5a4efa0c0c001019e37d419282ad011e000428480670232435c8708a8c82cf0034062800926be02ec00081e10312151c026807b143a006c03fc17d1c1d003606281e1017600342a385e700124d7c02c800105da062401f8a1d00364d84704885b10b2218c288843f03d63ddc0418f610faa37640b88de703a64fd4126807f294902ee05d8181018a02ec0f081890a8e00040268e671126192c39081a10476059c04741a18a763f9205dc1e1017605a60c481be817700240f0854700020134062853b26be016419a82ad036a023c44985b90ab100362a38001009a033c6f94009818a07840c48009001a02ec29d854700024d8442d88591eee3d846e483e90b72079c8fb864a817703140f081890012003405d81e103124bf205dc0010a8e28746fe400d8a8e000402680cf034237ca004c1e1031206fc000854703c2013403d850900ce0464062853b001207f400681e2801307840c481bf03c2151c000804d0012073c75e8e708013000406281e10a8e0134004809902d202ec739416981ae17448fe40bb865614ec710880524d21c840f64009800207842a38189009a0164738860328da02640b48893112e388c2e88ed9076a002405d41ed9fca023a0f1c7b10c424c7c290809a83c3000407280c58002151c06281dd809a1a920e7c6030bc503160e785e70002144417880c480cb078c03241cf8002151c50e81d91afa000403d82f10a12073a0ecc0ef0001073e19a81b511260cba0daced91e0223520d9c5812a1906ae13793810e964c3a0d2c0010a8e0656077804c832742ac9e08a2482eb125c25984c103250476059940a818b087c2f1407f885a117a029c2ef051d007e2e794cc802b0d2c2a3867f0121000600a854700a60d2c0008b328027399c449400180a60004009801f0a764fdc390880502e9004e02981750026007c03f80c526be04ac6a340c5832a014c009812b1a8501fe0ba8195003e07cc29d811d09e6014c00d832b000200542a3834b0d0a004c9078583034a03141568e6701262ef46a487f306520d64310860b00fd069669a92691a85065602981a5000105d600a854700a60d2c037801300021a1400f853b02ea34849fb8721225e192c449841310e22184a6685cf260905d61a5806f0b5e47f47c48d250fe24d7c9a38d28823b00046708052800300542a380530696) (ReplayFast.packedGroup 6 0xcac2858d590082128400a8d3f11921e743e987990f864d7c02081d309422f9426c8047013e08347da82471a9a05c4546827102dd0b1634a824f01da03ac28582b105890b7e0fc952885631e6c421805b09ee13849d786190b0e0ac2162d17f1dba0cac74042b180621e643cd88350f0a420c03e81710659093ea33824f056237144678dcf0a1603d40798db31a3a00c427b917f087e3c943cd8d9902e2210c20793688563093ca338533056254ac6e742b1849e519c1a584d90a1623243cd87851086050c68e8817058a4eba0a1c6951eae142c02182ed01320ac42178a59022e0f3c1e482c7028644241ab890685231af4355860d0711093e3a08424849b519c05c824f024e093416f81f301c605d419d816705223f8c0f142918a760a4408381230c861d3418983fb0b8e0fe4a10433b8466116a16fd467024e05a416f817d119a1e643e1833b088a059a19dc169235e082c0f142df8232519c20b8126849f519c19d8dbd067e36a4127869301e622c46898db922fe1e6c3c288430a1610fc40b93af1b1e05c47b1424fa8ce0cfc6d4820d017236d412788cd0f321e7c3e187f906e2363c8d78d9d285a36dc25081d305be05e43a095330d1e344c1c3840b28150dc61b8833fa8ce02e407a8db5067e0ae4090433fa8ce03c4689833f1b1e30045fe88b30f36210c285868b2a6607ec6dc8db709ee0b741488b2b0c323674161863703be449219dc0ed06760fbc0758e7887df03b419d83ef01ce358a1f7c0ed06763a5446687990f860fbc719844983f21a54a9443ef999646bc21f8e5b05fe3a7a19dc33b07de0fce0758e7087df0cec073832b01d6353c01888b30f321e6c285868b2a6620d43c288431cea205c16e93af09ee05c430c858707e60cb62cf82c30ae60cb431b433b81ce0fbc19d8e2d03f2160c9ef85c520b6196c451433b919a1e6441a844518b6316469a80312a661a3c717844308de13dc19d444583f2160c7d643ef888a0fbc8bf87990f8654cc8d7820b1cad0fbe6ad8bc71abe233417f879907de350a222c20d087e47c43cc87c3235e082c6a1443f807613dc1db443d8d2a18ea097c179025d10ee34a8b7885df0b2c1774437a3fa15246a744338d16142c8ed887721f63da41898369221110c618883b0885f1a54aa1440f8b0e4eba036c3bf079601b420743b18a160ec2215d5331b811096285868b0c2212bc8ed4415865622cc83c914f03ba013411d44119f960bea205c3550586015a1f8c67f03e10fa6027832b264d0d1611880f682a305449c5941306890f9e2868cfc86e302e42c183d486bb44241b88a5883f707d43a6835d23b505de29c81fb02ee1d3424e43e583be16e48d28b8b110216ec222883087c7142c85142b98e9a0ae21f0c1b30d850f7e46780f687bb19fc1be43d98a6617021ebc55d0aca04ba1eac68f1d4a14841c343d1a6de21da1d8c53523b61a2c308888e8753017c12443a784f6042414f43a381b2042412841bd81b2017c0de439f840e05a21cad0f703c50e3e04187eb23ca04ba1c6d085030e1c7a145c0f1009904960c0812503b909868bf879901da00c403993df06060984301828a870b13dc01890931eca2d043cd85fb0586210c1c28636870f14cc7ba4185830a048a1c2c61905b90e064588d9486fb143497b437581e236321b9c107038a4afa1b5d1f903c50d9e60a812286c7074c1d3435f809a060214cc0a30b720a3a0c1c5b901460a3c14c818286af14cca5c41f787fe048a0c2c1751f0a0772046c1fb03ee0e7c18092730b0a0ec4987818501190d3e0b38f85041d0cfe017802d1b1d0cf60e381e2802b4d7c02080b90686005407381a9029207aa00ac0410172052400a8d4c82671a0c0994333800202fa198c50f1fd50aee15d80ac865f3de405e43239daa02fa10ac603042a47ca048c67f01210c6e3c684da85ff1fdc17f42338e5a52fa00ec01d0879076e11981da8633013419843178d1212aa17fc53b07b90bde1008fb704750bd685281dc85e7126c1284003922a22b40014105806a0412177c4a106a90ba60f381230a2e0b8629d83ad0dbe1b94a514015883a08c410281c9002a1dfc03142df991e41e2130c1e304c205d20d4c1c903510b5616581688003000447342d38002225215dc00123110abe0008bd8855300045ee41238002048a150c001182d0a7e0008dd08537000463542978002313214ac00119490a060008ca884ff000468d427b800236c2137c0011b4909760008caa84af00046274251800235da126c0011d4109260008eb4845f0004746422d8002391a112c0011d59088e0008ce28443000469e421f8002365a10dc0011c51085e0008e388427000473f420f800238720f6c0011bd907ae0008e6e83c7000472c41e1800232220eec0011a9507660008e6a839f000473041bf8002390a0dec0011ae506d60008e9c834b00046e6419b80023aa20c6c00119f506260008d56830300046b4417d80023a4a0bac0011ac105a60008e7682cf00047184127800236ea08cc0011981044e0008dc28217000460d40c58002377a05dc0011bf102260008e0280ff0004625407b80023122033c0011a5900960008d868037000470c400d8002382a004c001009a39fa000c00100120184012851102160094006801b0d0a0d8a00dc0250036000400480d902cd00362a380010012))) (q (ReplayFast.packedGroup 6 0x15cc39082148137013c00a803b00a605e41db917f09e61e643cd879d101e1e143e985a900f20b0c04d820d002a014c0e98247092e14ec00286450d2e06cca25849106060dda060c4a7017b014c0608125009e02f40d581b18d3e073a0d5c0e900a5049607180e9030103060028645012202f4029853b03e602fc2a485a923ee004a05fc34b051607742d78124817b014c05e8005017203a40d0872100260d7c0278001065e192a009c0050026192a05ec0050c8a19fc074808680a7014c05e80bf036202e407d40bfa8ce09bc05f88f304fd02fe077828a817b519c029801504f602f4a4f826e817b519c02980bd0226005413d820d1092049c60a8335014602fc0d2805b087e433413f82630d2e0b9c021851102de29641e481ab06da442205fd46700a602f4089827b041a2124093810b05420b8c34b82e70a0a545c16d92610ec21dac26084b30b7202e4883875d0eae0b9c282863b0c463ccc2c88349294d02f6a33827b000a0cac34188cd0f3e1fe44529005202a048c3a787450eca125c0604053990a00bc0299467066a0a2c94880bd017e370468a850b0d2a0ac205fd467066a00141459291017a1e7c45287f9202a1d3c00286830382125c7e74053990a00bc00a800528ce0cd4102868300a636bc02d9267044a4c9a029c005002a00bc64282050d0602fc2dc80a3066a02e41a18533041a15843cf88a5202a14bc00286450bb2173c5bb8abb16f205b42a980530b250816a3383351b5637048e08db5087e050c68a40bf866a02e41a1822704762aec11d800528ce02fc3cf87a1114a3e242d785cf202a367a08ec1070a6100be34d88b101e614cc28580f51eaa00bc01494d50b4a15ec973402f87960f3c1ae4029833a4bac1de8a58802b0054a33802928ce001400a8d910d06087c0178497023a0dd4686824d07d10476a338015043e00bc250852f023a364a00ac22b040a03b400a42058456081410b422b805e125c00286450456093c04888b307d21e643a78cf0849f08ac027802f092e00141958683264e09363a781c084570d2c017822b04420a2c10d852f094216a404dc09b024508ae075822b01ce34ca115c02f000a23343cf88a5202a08963a7849703831a543b4402fa8ce00bc11281c1040b08140b380e504560882102c0e5040a013c11041c18382089607680c1002b0054106850b0d2a039c4588d37070a38da102c53b172a079c34f820e8383030410b41a98b5e14ba08ec5af06ae362a017c02f1b22030600286831f9e399c3f9402fa8ce00a610f8029041a03cc686850b0d320e141c04029a8ce087c07a8d8c802b03b40758e22800b00540148537000a08142a987410a4204742e34005800a321400a4005802a06a40148005005e039c6b5402f81820014014801501ce35d2002c1a9000a00bc59e8eaa805f00140178015005206a40e084f7040a14840fa8e3b076e3a0401480eb002908160148fd9002907d60fc86128383001427b93b2835300540768029802a519c014850b035203d434c88cf01e636cc6e78d1d25220ac484d41a98052519c00a81a9190a373a0d4d46700523714060c32b08a20012014c015005203d400a80c100521a4c05c8a3103271d041bc820281830054285801500521a4c07a91b50a42148ca0480c10b0607fc75340c1802a00a43498971236900a600a8535018200a40fa874d0b8e148404540298326005406080f1000a09d4a3380b9024206a41958029002a519c078953325223bbc3cf87f9000a0b2c195868b06aa125c88041a98182005429a8c728327005406080f128ce3454345850b2a66370415890f0818300540029467018236aca99847d1b5d03060c9800528ce02e400a803d041a030402c80af0d1e110c1ea842b0bf615cc2c18d9103a60e448f8879901061f640e0405780ae112a060c01528ce06a46d580c12a6636ba060c01528ce50b404782b91b1a041c195800500b608ec26480c083530054a338193057250b46c88d9f2a66132c6e041938656001410683b3017d00560029467002a0a7c05c80fb28ce224413d810b05421d041538239110217ec0918193043d005600280150352051405c8001040a14741af42058352051429e874127ee539c3cc8414835306a41028ca704ba1ba20d4c2051fc608c40d4420583ce07cc0d4c23b10910516185834b0096080a00ac005222e00548488250802b038c117820d109200161268015049e00141179467053e4d7c0918047066a05149ef935d045a07ac1ff820506460dca0a2c015049a093c19a8005045e519c14f935f024602e41818343044a12840d488cd03d61e643cf81e7299e1fac3fc822d01fe47441aa81d307f60b0c5319487240614442428907058d001600a824d28ce093c14f935f024614ec07180e904a2089402788b30f32020c3f59077268e3b9c1fd81eb000a002c8d29229045a02442b9934d0289093e14980b90eea03ee07e828b01f5040e05c8332802b09341278431002a093c0768537020654ac75541038582040c02042c1a6be093a081c2c1058a005412780eb065a12840818d4d1cda013c458867f0289040e1278015058203ac196841d058a079ca6785b90342435c8f5857302060bfc6ba8e451582146c45942ff85fe14fc27f84e8865b023c65982ff1d150b16073824e802b093c073824f01da0b146b580eb26be) (q (ReplayFast.packedGroup 6 0x14404480e5004a015c11881710146460a04bc005004e0314072802500a2022403284410826193404687210cfe025c1b68f3c814713cc00b409780860b949c0829d0dc63d0c3b5408d800a015c0728025004e03147c9878f0f5e1c8433f80330eee0144044806500860b9414b807b083a0c04a9684bd06420be417d800b04c609ac1fd8705053a119c1c581e9025a04d40f6817302f61b4420287a9158d009e0028777004e07b4028808900ca0b94072802500ae0234972812307fe01040d6408d800a0b9412b807f04c609c417e808d03ed009e00280510112010c12b807f014616e40f291a5022216ec1fd81912096009c17e4065800a0394012805704ae01fc0e881c703aa03140f681230b720c040324051812e1ddc0284097800a039401287932181014600280e5004a00d43ee84130c06021c00280e5004a00d41a580730fba104c301826709060be417e864d05060f6c15587050da6014416b408784ce096a02bc00501de02ea029c05f03b101063e487c70eee1e440dc82fc804700b4097401f8a66155c29080f3003e1d042e380f100ad007e02080530a66155c29080e7029e03c4011808707b215cc04b85330aae14841ec80f101ce008c0e1814f01561e4c3c588a51016007c5aa80b1276e2e6a058c5670b260efc1e5876b08fe131a04bc0051b1206dc0a18d7e810f14cc0a785bf0286535404b8cf4804714cc2e385c30e621d143908533029e02c404380b9004608dc12080bd201638f45cb8a1f0ba6165c5c840bd958a280c3ad859715a2174c565402397261d6c805802326b610a205cc0050942090c11a823f1b062b3451091a7044e058c38f4087800a021c6be40b18e8a14cc0a78a5b02860c7a043c005297637ea020c00500a614cc33f868301e2155c07385210162171c3a08dfb1b121d1402081d5010d02c633f853300a6155c07886830386015c043c0050a66039c0a78d89028643dc70240578a4614cc0a787411f661dac24380c306d2015a02dc74100b5014e06d8053000a03c46f9867f06fa001429f85210162416c1ec80e71b02021c3a08e0c810f00140e192430f26104c39093bb010d02c600282310cfe14cc2b983dd0a4214fc0738d810162171c02d81c31c1a31f47ae85fb07a237f2058c0050e8238347ae8087828637f202dc5230a4202c2029c0530e9e0cc404c86950a7e039c22387610e8a016a029c53300a6039c2dc83570d4606cc02dc0051b020a1c19886950a4614fc0a1815b1bfa0eb418f83991669014e07880051bce37cc00282090b5e0f9c6ec803b235e1f143e187af10e617942c3859d0b4a15cc0b8917480a322fc3f1402989e63faa00ac1e705c2293a009c3ff08210016009800500a2005401481f50b521522028c02906960054009800500e602e4022858301fe063c5ef804f829600742d04005802a00a41a58073000a1914606801300520d2c00a8073017215242d4861303de03da014c015009e1a7c028805b00a600a400a801328ce1a8c17b8699119e142c1c28da280b700a400a8013000a519c05c826f0b060bdc849871f1f6e0e343cc818702da012441a812718ae1fba028c0290026519c028805b07ca09ba02dc0f500a700a400a804f0026519c08986a30d3e367a014c0130892005402780130b063ff40d88013008a0214091801301d2160c7fe8015009e00141308252802b014c0098029008a005405c81f9024a052404380e5039e1a7c02d81990335021e29d8181031202145ca818480a700a400a8013000a14dc07681f90d46160c0738d450d3e483c93b867f116100a60098029002a519c35180531a2a343c34d88b125221a7a029c3e7002501462d78f890f420cd48a740298026519c04c827e802b004ca33801500a21a8c014812b1a1d014600a834b0026519c13f93f9051609bc0d4827a802b0d2c00980b9002a00a407f8583031e2a9405f40298132004a00ac4490027014c028808701da0d5c009805905fe005401d90d70ae6039c0148d6701d639f48bf817903a60cd41c78798805300a40028053010e014407680130356039c00a8d5b087e0fca014c05100a6021c17f8357034216e407381e7013e011c07591eb0042045405e867f0a1600a40b740bd80a6021c02880eb01ce0bfc076801324ee005401d81a10e42435c2b980050136192c27b8893216a3542009c053010e00143418012810f014402980e700a6014407580bd00a6001411d808f010e040c06b80c11a864d7c6a34103802a00b4027817922fe1e6c3c2807905860edc2798051000a10f430c8130810f02f40298051010e14dc00a8d45087e54ac72f40bd80a60144043801511e603ac05e949f1aa102f600a805300a216bc47980eb04220014195811d086e4d7c1028d528137192c78484d0810f014c0768051800a014c05e80150c8a026c02880870246085407280090122004e00987210341021e01f935f010a05a4a3d800880a3014c04d803f041a021c042810300a21e62043c0150246074c1068053013602f4a4f80c101ca001409186450172073c0f383430002040c513879920163ddc3f5806305f6021c211867f0c95030609980048137014c05e80150182026c0c4820d293e077429d81e7172a21240ba409b81360d9c029853b017a0054002821503ce06ac5ca8168842b08ec102c08f06c609e20d5d0d70342) (ReplayFast.packedGroup 6 0x2740b8838f0fea0d6c33f839a820f01e4026801903aa15cc63e85fb0726118a082c0cb007e01342b98105043e00ec043801900c2107478f8ee704c6010c30882ed05464e8c839410583aa3e62065c5830099025652e818c810f01342c1801901b2085c01f801901b2044c20e8083006614e40ea822300860e4c0268573014201847cc8c7d293e13cc2fd8f93039e1e3c3d7857b0b02452414c854320e60bb48af830d02e20a8c636812922dd020e50e801880f30064067801901b205f4250841d024e0754093801901b205f40268573143a31f42fd809509b9001e11880070b0601341578067055201e413f8083010e14e40de854303060bd2043c0070b06013403c827f03aa094401a80ad0f261ddc3ee84130c06021a041c0070b060134033806f0b06013415482af073901e60038583009a019c0fc80d31f5a160c026806f00cd001e00380830302128403c82210722074c03380cb086a0772065c1e70b723a9c037408380f2001c069806680f3001c110839104fe01e4118841d010600e415d87931046074c21c872101960db41b7876a8197001c03c8067055e032a041c00700f2019c15780830197080c1d14083892e107403c827506de1dac3a0831c80f3001c1188100800f09d420e82310032013406c8a35000e0f0c1e2804b0536129409f84a107220d045b240078032033c00381d503a6087a003c019143a01342c0857b01b2020c03c80068107452411190f70215001e02680070b7e107411881ff0032036450e853904ea28d42b9829901960c543338b190bf631f41928112800f006420e827501b20c540034079803228741c8815b043d001e00c8a1d083a09d40268a350ae6293c1c8821f08da31f2001c179000601e448a8eaf0f1e001c3d7810480f305e41c8803d034a205c3c180830fb2017caa4811300163e72001c4f700060692011c01901f2031401181d3038a048c0c581728047008c13a801900ce03140bc807903ce16e4083812305d20b841c894bd033a0fd41fb8a690942003475381b30d2e435c2cd944a820f079c00c8067018a05e407f8085060e00444fd8f17080e545203cc0230032019c062817300f21f143d787d70246006460a80fe80f346bc062402381120314011814726be01e40628173020e048c1b1801900ce05e411391af04121f1476b87af0f9e2a4c3c384a1085a107c00683031566106455041478ae600940e892430f163b5c0a3801b0bda08ea0a3c02503a2490c3c58ed70f26104c2b9823b0b7208dc0a3800d230a496a11dc173020e19f211bc5b92325008e044801900ce008c03c87c102e501e6023801926ba0c0c07f40238032019c0bc803b004a07449218c7d1f321e4c3c785fb09e61ddc3c287af0046002c00380790586545c773800c846b081c1928f010fe60bba040ca0f201a2842002c005010108ae0028398845300146284225800a35e210ac0051af908460028d2e841f001414b420d800a095a102c0051c2d08060028e0c83ef00146fd41ed800a349a0f4c005188107960028de08373001461341b1800a374a0d6c0051ba906ae0028dd8835300146ed4199800a37a20c8c0051af5061e0028de6830b0014690417b800a37aa0b9c00503d905be0028c2c82db00146f24165800a360a0b1c0051b09053e0028ddc829700146224135800a37f2099c0051a5104c60028bb0825f001461d412d800a37fa095c0051a4904960028dd6823b001461e4115800a348a088c0051be5040e0028d0a81df00146c040e5800a2faa06dc0051bdd031600280c481af00146c440c3800a37d205dc005017503060028e08817f00146fb40bd800a347a044c005011102e60028d7e816300146f840ab800a3802051c005188501fe002807e80f7001403d4067800a019a012c0050049025e0028be88037001400d400d800a0032046c21f03ca09ba032c27525c20c24aad91452841013601f801901b201340048113143a00dc03282cd2aaa073a032c04d0032036450e803f022600dc004812303aa19cc056404d803228742f6804c80af41fc3c9877700ca081c19e404d8032287402b85391d4a3eb40d181c3009a0196921878b1ec20e52026c5b50a56006406c804d0726019400c80d9007e013418c81fe80cb0c3c0b286150dee0f4c1e686f304522aa202bc03f0032287408582a108dd01467f981ce807f033c00c4027804e09ec0e5821a804f008413781c5043d00860e581c7041d0066002803f004e0094010801b003200349af947b011100fe0028021003600640068027004a1a0c091804d0176000401f8721034252540f6403f800a00640068683009a02ec250864b113a1fec20140278032029407d4021800a006402680bb001a008409184a1004e00940ea800121ee02241a987f506aa0b0c1a84027800a0064006804d017600840919353041607b2010c01901f600fc5f74019800a006400d82f1004217ec7e94021800a0394012801709e6006400d868d05e200840628a452316127a010c0050032006c072802500ae095c03f81d1023e31f200cc00500a2022400c879300ca0394055802480330014028808905ca039401280190bf62b6c82c4019800a009c06280e5004a014404480650882104c326808d0246015c7c987910fa61ddc11880970042098c00c84fd05fa07b41fd8423240628241008247000a)))) (q (q (ReplayFast.packedGroup 6 0x2f49a98233030900f602282070fda0ed401e831100460b2c74c85fb086501de188843300450116059834306220c4c0118135064a04ac02295330155011609680b1025e047427b850b14ca074c1ce8124804700b400d853d008a03a418593df00450116016801b00ee3f8c016801b001a011403b807906760004044801900ce05cc04283f104c90216062800d0032019c02280890596048c1c881cd00ca0d0c51c88f514c101e600c80fe80ef00b400d80450112006403381e703e607f40fc81730176048c02e80c4808b006477d402d800a0114044802d0a7607e49af8b9502460004a6782ad02e500b60028079001a1a0c02b8067018a00b4022808900f6083c9af81230002021486b81a10ae61c84325809b1126225c44e84f71e0221c43d788370ff60be417d946502d654241ac912f04da10049848601084201dc1eb90ac810b048c03ed1f902e501e6002807c808b00140228079001a01f629d80e90047008c05d4045800a01e40068045010a03a409194bf01763e140b940798d06015c00281f100cd0016076800503ce07cc0fc8079030e0444a4f81aa80f300140fc81fd03e6079c0e18079018606b49b2808e80f300140fc81fd03ce01e40cc949f035101e60438683000a07e40fe81e701da015c250951b036205e4059809720220d0c1928b1c800b021c0768031000a19fc34182df114622c40d5905b018203ac2b9805509ee01e40884005810e01f40768537000a04d49af80eb022202e43258893112e226476b8f010f0a208404e80bf05fe1a8c0608273035502fe02c8419030e07241ff8edf1f8a08f4539409d83423d840c34005810e00c429b809d017e4d7c07580050c9602e639080b8800b030c4498897113a3c043d787fb1dce4744002834d0806002c86b81ad083e10845c740bf80fa03ac058409d81da0d0c04e8325017e1c84325889d0ff60d6c121843a817f14dc05cd0230b8d027607680b8810f01f40768057025607b49af80eb0d0604cc08a8087017a074c04e80b986860c9434a8a66813b03b402b807d02564d7c075811503da1a0c0f381852a3604ca04bc6952001021e9af813304620524a8d818480fb03b402b807d010e228c33f80eb022a04448f6946d017e224c17f82b2810f01f402b8521010e04540f692350ae606da043c53f00fa021c075811080fb3f64290853f03ea01f404380c1035613dca4f8b7b030e0d5c02c40878d0606dca4e946d0ae613dc44990d71ec205ea03ec05703da02f40db949f0ae6435c0c2406181e2006202bc0e700310096012850b0a6601f4081803100c203d44678699042a058c97b805509ee148402b90090b8208942b98079a1d641d202bc02500ae018428586991eae233c03c82c3012e00bc21e88770e620124a948a590bde076c09c812880c3009403e80790586025c07b8061010e142c21e88770e62097c2f781da810f00942998f550a423dfa030c07d01ee01e401282c3012e03942858695087a21dc030876b0e6217bc7a0407d803e009203cc02500f2040c00fc50f0d2a007a03cc0250a16009402b803100e601e407b82e7119e058c02a84f700fa2c343c18781107e203c2e684de80f3009429980792a56058a03cc03100aa13dc8ea802500c314cc7aa94d504b2416a02bc02500c2015c079810280af021c06b802500f2085402b81630172015427b87ef106620f47b08789032241d43518224810f0094030809701071a4c0c9407980c203d4012406180c203bc02b81630172009403c80d7293a13dc078810280f3015c0b18061004a03c408184f70d1602e4077802501e2040c165805702c6015428581fb1a0e059409081510f02089441f839125ea2bcc5c4866d15c62d9a030c0250a160184345801f01ed018607780610171015e05c8057004a14fc28080f523b603bc030d47b01ad015e02b83df0049015e012853f0662009201fc5fb07a1008601f8019019e00fc00c8021000e048c9f98a1c8043008401f801901b201342c180570226049c1378b03043d015e01f804d0b06006406c8057039e466410b4021807e006450e803f00c201342b98007024645849f9802100f23e6463e84f30bf60e8203cc03f000e048c8b093f3004201342c0857b00320e4c2b9824b0711018601f8019072601340038123021601842bd85810c220e22030c083007f010c033803f01a60e8a021c06700de00fe00381230e9a14e402193d1007e4d7c0fe872d06261b642e483f9081216dc20d403f8a72001c091874d00864f440ee803f030209fc0e385390e9a4f440ee90f702ea05dc15e82208087001c091803f00861d3403082b502e901860c082070eee1e4c09d831320fe09fa021c573008617ec003812300c20bac13f40618a461a2414240438bf615cc01f8539000e048c3a682a9055e010c110806104fe4d7c0fe831307f2102403c81c503ba055414c407997de004418981fd0302019c1928079149a031c78b407980ce028415482af08361ae41cb406183a231f2021c5730a720aa4157800702461cb40c1827f03ba071c63e403f8552001c09182af0471001e003803f02ea010c0c080610eea0942030c03f00ce010c0c080d30c8a0e8a021c03f00ce0d2c037800702ea0abc0ab403f800e006450e8079010e128401f8043003201342b98061019604142798107043e074c01d832505da) (q (ReplayFast.packedGroup 6 0xec002820500aa13dc83a87830f02142c3e18835107e46bc97a80db0c32435c2b9805109a9006600f8000801b003400080190a1a004c01a80248033004c1a2400d802600940008693116203cc01981a70015000601180250002003403f820d0af616048a4815a801b003400c80c4801b000402088b7001a01fc10682d9024100660208001116e048c29c922900f9003601180fa8003010400c8023004a00ac00d849b001a02440548fa50f161c847b0817303be171403d8023004a006c00c802b0082126c00680a90f16522440585ab0f26104c77185fd041e02447d286cf10fe222c3fc80290f1e20dc45285732172187c00093e68083008c02340358a661a3c02d85568067052c0414029864e0b241ac400b80ae01640218025006a00cc099800b017a4adc3c5853300523d840c2922901ed002e02b853300b200cc0998043004a00a43858185016a16bc1ff8041035e00dc00593e8806700cc02e804d00524a8a02ec04300b2009402b8029021e0d5c05e919903090166645805680a31a548aa402980ae01640288029006600dc2998c8b0d06160c05e82bd030a01740cb804c80bb322c01a8043068900a602c8033006e15cc108854100ba00a4268405d8066160c69f8211107a3f0c02c80331f26037c0264059808609fc29985e10049014601a80431a2a00dc02e805100ce056482a805880cf019c2798035006635ac0218d15006e06040f685410b724bdc33f8fa50e420112033c573006a010c93c8d1480bb00d40f680df0301015e01a803300de006201ac0350066010c070827f00420bcc0264035803203d402880570086009401a83570f16495402c4057808600940998033006e01d402881d5015a1e2c01ac0191ec20164351802e806700cc0288057004100ce021803500ae09fc09185390e824fdc0ee806700ba00cc440822080cf015c06e8018806b015c29c82a9055e00d40ba829104a900d602b82a900420abc028816100ae0abc15486e900ae048c021827f0042014401a82af0552070c0ef81ef015a0774110878f07221ebc08f827680af1a2c28591db0a82016c02b405d83da322c0c0404380ba0354033804300620942033c05d0c8a3192021c05d06960354068804280bb017400c40438086014200cc01900cd01d624d821080cb03c41084063a9f63e92023c0fd008e03e202ec0050026084202cc059004206142a08fea80b3142c01040338066134a02bc013020501460288189022a15048ed804d809a3562028c50b031101360c4811501c2354406a8d110d06150401b907f1f4a1e2c390880b0b5201162998feb09e63d7a01ec04b012600f42a088a2807b00f41a583c3078a0d1c35d875701260ee40e080b7021a131c3a18361045100f61e186bb0eae024c36083c707061eec5c588b1253e05bc0dc85930146073443581c08073001c018c145002603441098015800e0044105800f002607e40699081039e3e140be400780260044068820b000e023c00793470fda0ed4653825d03f2054c8408015019e062200ac169069600c400a81f1057e3a62003c00f0022082c0038039046a0a240f14039a6a6003a008c2930416003c008803d0072023c0b48363007609a41c8815f0fda1ebc1da827700ea15cc0268188807300f4105800f06d600f401c800f0722082c0f980e301d201441338ee70fda0ed413e82cb055e0c5a01ec01104360a6c0f983168023003c105803d008a0c2c118800700e600441014045800e05f40e7805d042d00f6007820b0462107429e8057000e01cc008834b0942011401e83c120261d0402c80b3141a286421380810d723f2202cc3290c7e1824152403d801e001c250834b041608c402b82d300b202cc4ff8339007a28fa02cc34b0462284419c8ad9007b0b2c01e4057800e05e41a74045801e12841a5820b083a0b4c1f583a5077a0eec1a0832500c500f60b3852703c5005616a82128023078408c829b055e0174653400f801e1adc35486bb0d721ac4009853d013e16dc39a837b0a82048c0fe85c6801f004c29e809f007a048c189872d165a4d7c0fe874d0022003c2908523282e0054206400f807a048c1898b2d001e004c0fe935f0e5a062c091874d008a194402b846908ce1b941f683aa80af4dfc20d848b01990116091874d081900f606a8012802b0a3c06481ba8027008c07680230686011403b805700b2004c075812503fa50b4058822702da071490240138026005402b803d059600c410387ed076a0ebc74c4057804600f400a801300ae011403b80eb06860194061812d03520b2c0bc832515a60ce4505406586860c9403281ad01620b2c1c88ad326262c62032c4a1163a20648098ad314160b2c0bc812480b30c9400a404781b20062009c03d27be015c011801301d60452009c015007a015c02c8133094202f40e980230d16019402392ef26ba1c840c283250025019600a803d00ae016409984a1017a074c095839100ca079c21a818480b3015c09880230d160c6a022c03d0762008a00ac023002a04d401e83b0802b008c345801503d20c6a00ac045022209d401e805703da016403b81ab045601740e98015030d01de01e93de808b03ac011403d804603ac01180e7004600f41888432807b00f401181e9015e02cc29b865d1f4d00f60228313040e1fb41da803d022a04cc03b85fb144a) (ReplayFast.packedGroup 5 0x13600287e8808f468c000404594fa0002021c001000601ba020cf0d000100fe59d8000807b000c080403b8006088a01bc003042d00d600182128067000c0e7402f80060c52016c003033500a610c8000804b087400040238006044a00fc0cf0001006e2a1800080271504000400d80d60002001c00101ba00040098003001a023c06c800b002f1e547d7400d8002003400980a502120364005802b0006005caaa81ea802f005c83f8012802f003400b801b0f16001400085430696012c40585a90a7205fa00dc0010026003400d80d910be002a009c00101c2000406980128037000400180528027000406e83a7000203740094019800a1d5c38a82d080270d2c018827b000609bc085804b04720b640918f85024d000e000801301ba000a009c0d30001000e00d873d0e62000c1a5800d0096004c13d825d045e006400f84648027000c006801b0e7a1cc41a5804b002e007c00081090025007e00082e320ce2cea00dc697001a0d2c0258017003600042a18b3b0c4601b4862401b801a000c00d827b045e0064232401b8002003400f800301b2002c00d8023034e04241244023845a00640df401f8b06122200dc001000600341d34003800216e41a5800d0096067c06c800b27e600c4348853904063a943a084431d4e048c9fb83050ae617ec32981c318fa0a64046827b024e150c0014019800203641b2800a802f000402f809480270ea4000400d81c20002002c0a10003001400083e3001a001400085830a66142c00980371fd6068c34a94d50a4a14fc82d80b70b3a04e409e81c30e42227c05386bd0f26045c20991568027001404c8001000a160c2858141007a11bc000800d0016142c0528feb0a7e03dc0388204801b001400085830a6600940fc905b1ea9001600f80010026005c10080050026005c10081ab0076000400681110a660af40c3922927ee15cc390806100163e9493c867f09ee0cdc0604017801a004c00b8019003606b415e808f0d060294000802300163ebc3c984131b92192401f80b080471a0c000833106ae14fc0618143183e180c058401b800203c400580010a6600dc3418fa50e424fdc7d7878b1ec2202c2d4806309ee05ec29f8044803307dc00080370a6600647d7878f211620dc2d780db245215cc85c8c85040900660328000802f00340098001004a00b407581f68027004c01280010d16016c045400d8462003400b80190036079400980f68037006400082310036001600280248037029407b4017800203cc005800d0036053c27b8001002e03b4012400d801a007e01780008037233c000400d801a000429980192a56002c11880f70002))) (q (q (ReplayFast.packedGroup 4 0xc40118001006e01440168eb3006a00a4023804103be441c00e93f3145a075c09140078026022a002c533001100060028007000200542328021034a00ac0168043001a06d430880a90f261ddc77391d104c60fec47d8123268e46940ec400d8002005400281a527ca00b2003c195001600540008005034a0f9400b81d8800b010c00a8001000e00b2000c043000200e400240018a0a01142c8858f007e1884021800d00360054000800b009a38fc7088629048a121a002c01f008607bc00d8015000200fc5c588810b0618847cd83830009007e039803c802b012400a80230062010a00ac025003e005401095231dd50056021801500860124144810b05420e7200ac049004a007c00a81268093009408d801f004200ac27b837f009e1e2c3c7883f106e0b7492390b9156a17ac36a8048809f3ebc0104049a9121232012c025009213642c1818f009d009626c80430a7207bc2c1818f1a06170c012953e803f00d4021801f000e09ea00fc01f001613dc0218281006a0a5488e87731f5e053493c81690bf61b543c9878b0f1e0b0c16782c90eee20fc3c2848f248e0b7440b812323a20ff42ad815d0c363b9200fc035003e09ec83f87930eee014c1cf400980263d52000c0950001000e001800880a70adc0004051800604da002c0050929) (ReplayFast.packedGroup 2 0x243a68d650a72513c33286610b82190431f85fb0ae63d0463e82a08003001c29c800100221d042438761016e0064034802f2815002600080268007002403980210005002600480430062008c00080370396490c00487950065002600480430a72006c14c86410c7e16e401d804b05c60f82004c00b0086)) (q (ReplayFast.packedGroup 1 0x6344800700024b6c00084bf0016000c0b4830f0011000e0008003064a1074007828d04f5002e00084bf083a003c00f80208013000420e800f27e6) (ReplayFast.packedGroup 0 0x80050085)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42476 : (runProg 6 (evenMask 217) (s42476,get4 s42476 0) p42476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h38 h46 h47 h52 h55 h72 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u55 (R u47 (R u37 Z1972 37) 47) 55)
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s42476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,Z4911,Z724,Z724⟩,⟨(R u21 Z1456 21),Z6048,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u34 Z2558 34),Z7086,(R u34 Z2558 34),(R u34 Z2558 34)⟩⟩,⟨⟨(R Z166 u8 8),Z3775,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z906 u22 22),(R Z5162 u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1580 91),Z6248,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u55 Z2862 55),Z7431,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨(R u72 Z405 72),Z4144,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1132,Z5361,Z1132,Z1132⟩,⟨(R u116 Z1850 116),Z6591,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z588 u44 44),Z4424,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5582,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6889,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z761,(R Z5038 u112 112),Z761,Z761⟩,⟨Z1503,Z6091,Z1503,Z1503⟩,⟨(R u116 Z2623 116),Z7188,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3820,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z932,(R Z5210 u22 22),Z932,Z932⟩,⟨Z1620,Z6315,Z1620,Z1620⟩,⟨(R u57 Z2924 57),Z7543,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z465,Z4208,Z465,Z465⟩,⟨Z1148,(R Z5422 u22 22),Z1148,Z1148⟩,⟨(R u101 Z1895 101),Z6732,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z3158⟩,⟨⟨Z621,Z4500,Z621,Z621⟩,⟨Z1351,Z5891,Z1351,Z1351⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6921,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z790,Z5078,Z790,Z790⟩,⟨Z1531,Z6124,Z1531,Z1531⟩,⟨(R u101 Z2734 101),Z7245,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3862,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z985,Z5234,Z985,Z985⟩,⟨(R u128 Z1650 128),Z6370,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z2944 121)⟩,⟨⟨Z498,Z4272,Z498,Z498⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5452 u22 22),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1988 101),Z6764,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 (R u110 Z3198 110) 128)⟩,⟨⟨Z670,Z4584,Z670,Z670⟩,⟨(R u91 Z1382 91),Z5970,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u110 Z2376 110) u112 112),Z6973,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z826 u112 112),Z5102,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1547,Z6189,Z1547,Z1547⟩,⟨Z2801,Z7335,Z2801,Z2801⟩⟩,⟨⟨(R u72 Z389 72),Z4084,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u116 Z1025 116),(R Z5325 u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6463,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u121 Z2980 121)⟩,⟨⟨Z534,(R (R Z4344 u22 22) u112 112),Z534,Z534⟩,⟨Z1232,(R Z5504 u22 22),Z1232,Z1232⟩,⟨(R u57 Z2076 57),Z6798,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨Z702,Z4680,Z702,Z702⟩,⟨(R u27 Z1399 27),Z6018,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 (R Z2404 u39 39) 47),Z7050,(R u47 (R Z2404 u39 39) 47),(R u47 (R Z2404 u39 39) 47)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u47 Z728 47),Z4946,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u21 Z1467 21),Z6058,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u116 Z2568 116),Z7109,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u72 Z174 72),Z3784,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z911,Z5171,Z911,Z911⟩,⟨(R u91 Z1590 91),Z6262,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7453,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R u1 Z415 1),Z4154,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1136,Z5371,Z1136,Z1136⟩,⟨(R u116 Z1854 116),Z6620,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z598 108),Z4440,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5613,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u47 Z2181 47),Z6898,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R Z773 u111 111),Z5061,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1510,Z6103,Z1510,Z1510⟩,⟨(R u116 Z2680 116),Z7194,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3830,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z936,(R (R Z5215 u22 22) u112 112),Z936,Z936⟩,⟨(R Z1630 u64 64),Z6319,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2931 121),Z7652,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z475,Z4224,Z475,Z475⟩,⟨(R u55 Z1157 55),(R Z5427 u22 22),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1899 101),Z6737,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z639 u5 5),Z4520,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1356,Z5954,Z1356,Z1356⟩,⟨Z2276,Z6932,Z2276,Z2276⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z799 u8 8),(R Z5085 u124 124),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z6137,Z1535,Z1535⟩,⟨(R (R (R Z2776 u22 22) u38 38) u53 53),Z7293,(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z2776 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R u72 Z335 72),Z3868,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z995,(R Z5285 u112 112),Z995,Z995⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6390,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z506,Z4292,Z506,Z506⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z5469 u22 22),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2028,Z6770,Z2028,Z2028⟩,Z3202⟩,⟨⟨Z674,(R Z4612 u124 124),Z674,Z674⟩,⟨(R u91 Z1387 91),Z5982,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2380 110),Z6984,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u1 Z840 1),Z5116,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1551,Z6201,Z1551,Z1551⟩,⟨Z2805,Z7350,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z393 72),Z4108,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1029,Z5336,Z1029,Z1029⟩,⟨Z1812,Z6498,Z1812,Z1812⟩,Z2999⟩,⟨⟨(R u91 Z554 91),(R Z4364 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,Z5517,Z1238,Z1238⟩,⟨(R u121 Z2096 121),Z6821,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R u110 Z707 110),(R Z4700 u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u27 Z1403 27),Z6030,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z7057,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u47 Z739 47),(R Z4955 u22 22),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1483,Z6067,Z1483,Z1483⟩,⟨(R u116 Z2580 116),Z7120,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u72 Z179 72),Z3792,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z921,Z5194,Z921,Z921⟩,⟨(R u91 Z1597 91),Z6296,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2900 128),Z7503,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4172,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1140,(R Z5401 u112 112),Z1140,Z1140⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6716,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z3137 121)⟩,⟨⟨Z605,(R Z4460 u124 124),Z605,Z605⟩,⟨Z1324,Z5728,Z1324,Z1324⟩,⟨(R u108 Z2205 108),Z6905,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3620,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z777,Z5069,Z777,Z777⟩,⟨Z1519,Z6108,Z1519,Z1519⟩,⟨(R u116 Z2692 116),Z7207,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u72 Z285 72),Z3839,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z964 91),(R (R Z5219 u22 22) u124 124),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1636 128),Z6339,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u121 Z2935 121),Z7702,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z482,(R Z4244 u124 124),Z482,Z482⟩,⟨(R u21 Z1162 21),(R (R Z5436 u22 22) u112 112),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1904 101),Z6748,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u128 (R u110 Z3187 110) 128)⟩,⟨⟨(R Z644 u5 5),(R Z4544 u124 124),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1365 27),Z5960,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2294 37),Z6938,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z806,(R Z5090 u22 22),Z806,Z806⟩,⟨Z1539,Z6158,Z1539,Z1539⟩,⟨Z2781,Z7304,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z381 72),Z3876,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1011 u52 52),Z5309,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z6451,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,(R u57 Z2952 57)⟩,⟨⟨Z510,Z4312,Z510,Z510⟩,⟨Z1210,(R Z5487 u22 22),Z1210,Z1210⟩,⟨(R (R Z2037 u8 8) u38 38),Z6781,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u55 (R u47 Z3225 47) 55)⟩,⟨⟨Z682,(R Z4640 u124 124),Z682,Z682⟩,⟨(R u91 Z1391 91),Z5994,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2386 47),Z7013,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3470⟩⟩,⟨⟨⟨Z139,Z3750,Z139,Z139⟩,⟨(R u65 Z866 65),Z5127,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z6221,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u55 Z2824 55),Z7399,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R u72 Z397 72),Z4122,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u116 Z1034 116),Z5341,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1817,Z6503,Z1817,Z1817⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z565,Z4382,Z565,Z565⟩,⟨(R u72 Z1244 72),Z5546,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2112,Z6836,Z2112,Z2112⟩,Z3321⟩,⟨⟨Z711,Z4716,Z711,Z711⟩,⟨(R u91 Z1423 91),Z6040,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2519 121),Z7068,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z752,(R Z4964 u22 22),Z752,Z752⟩,⟨(R Z1498 u85 85),Z6071,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2594,Z7149,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z185 72),Z3814,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z928,Z5204,Z928,Z928⟩,⟨Z1608,Z6304,Z1608,Z1608⟩,⟨(R u116 Z2904 116),Z7514,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z455,Z4188,Z455,Z455⟩,⟨(R Z1144 u85 85),(R Z5418 u22 22),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1891 101),Z6722,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z610 108),Z4476,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1344,(R (R Z5771 u112 112) u124 124),Z1344,Z1344⟩,⟨(R u108 Z2258 108),Z6914,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z783,Z5074,Z783,Z783⟩,⟨(R Z1526 u22 22),Z6112,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7230,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R u91 Z973 91),Z5224,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1645 128),Z6365,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u121 Z2940 121)⟩,⟨⟨Z486,Z4258,Z486,Z486⟩,⟨(R u55 Z1168 55),(R Z5441 u22 22),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6753,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,(R u110 Z3194 110)⟩,⟨⟨Z665,(R Z4564 u112 112),Z665,Z665⟩,⟨(R u91 Z1378 91),Z5966,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6950,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u72 Z814 72),(R (R Z5095 u22 22) u112 112),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1543,Z6178,Z1543,Z1543⟩,⟨Z2792,Z7312,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z385 72),Z4066,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1016,(R Z5316 u22 22),Z1016,Z1016⟩,⟨Z1765,Z6459,Z1765,Z1765⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z518 27),(R Z4324 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z5493 u22 22) u112 112),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2064,Z6790,Z2064,Z2064⟩,(R u128 Z3292 128)⟩,⟨⟨Z698,(R Z4656 u112 112),Z698,Z698⟩,⟨(R u27 Z1395 27),Z5998,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2394 47),Z7041,(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3489⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3762,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z892,Z5139,Z892,Z892⟩,⟨(R u27 Z1565 27),Z6234,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u55 (R (R Z2830 u39 39) u53 53) 55),Z7408,(R u55 (R (R Z2830 u39 39) u53 53) 55),(R u55 (R (R Z2830 u39 39) u53 53) 55)⟩⟩,⟨⟨(R u72 Z401 72),(R Z4132 u22 22),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z5350,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z1825,Z6571,Z1825,Z1825⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z576,Z4406,Z576,Z576⟩,⟨Z1254,(R Z5568 u112 112),Z1254,Z1254⟩,⟨(R (R Z2140 u44 44) u46 46),Z6884,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3327⟩,⟨⟨(R u110 Z715 110),Z4905,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1446 u124 124),Z6044,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2537,Z7074,Z2537,Z2537⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z725,Z4933,Z725,Z725⟩,⟨Z1457,Z6054,Z1457,Z1457⟩,⟨(R u34 Z2560 34),Z7087,(R u34 Z2560 34),(R u34 Z2560 34)⟩⟩,⟨⟨(R Z167 u8 8),Z3776,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z908 u22 22),Z5163,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1584 91),Z6250,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u55 Z2863 55),Z7435,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,⟨Z1133,Z5362,Z1133,Z1133⟩,⟨Z1851,Z6617,Z1851,Z1851⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z590 u44 44),Z4428,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5591 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6890,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z764,Z5057,Z764,Z764⟩,⟨Z1504,Z6092,Z1504,Z1504⟩,⟨(R u116 Z2630 116),Z7190,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z933,(R Z5212 u22 22),Z933,Z933⟩,⟨Z1623,Z6316,Z1623,Z1623⟩,⟨(R u57 Z2928 57),Z7634,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z469,Z4212,Z469,Z469⟩,⟨(R u21 Z1151 21),(R Z5423 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1896 101),Z6733,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3167⟩,⟨⟨Z624,(R Z4504 u124 124),Z624,Z624⟩,⟨Z1353,Z5907,Z1353,Z1353⟩,⟨(R (R u108 Z2273 108) u124 124),Z6923,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z793,Z5079,Z793,Z793⟩,⟨Z1532,Z6126,Z1532,Z1532⟩,⟨(R (R Z2748 u85 85) u119 119),Z7257,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨(R u72 Z331 72),Z3863,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z989,Z5235,Z989,Z989⟩,⟨(R u128 Z1651 128),Z6371,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u121 Z2945 121)⟩,⟨⟨Z499,Z4276,Z499,Z499⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z5454 u22 22),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1997 101),Z6765,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 Z3199 128)⟩,⟨⟨Z671,Z4588,Z671,Z671⟩,⟨(R u91 Z1383 91),Z5972,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u110 Z2377 110) u112 112),Z6974,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z830,Z5104,Z830,Z830⟩,⟨Z1548,Z6190,Z1548,Z1548⟩,⟨Z2802,Z7340,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z390 72),Z4092,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1026,Z5327,Z1026,Z1026⟩,⟨(R Z1789 u33 33),Z6464,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z544 91),(R Z4348 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u72 Z1235 72),(R Z5505 u22 22),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u57 Z2080 57),Z6803,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z703,(R Z4684 u124 124),Z703,Z703⟩,⟨(R u27 Z1400 27),Z6019,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 (R Z2407 u39 39) 47),Z7053,(R u47 (R Z2407 u39 39) 47),(R u47 (R Z2407 u39 39) 47)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u47 Z731 47),(R Z4952 u22 22),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1470,Z6059,Z1470,Z1470⟩,⟨(R u116 Z2571 116),Z7110,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z175,Z3786,Z175,Z175⟩,⟨Z914,(R (R Z5175 u112 112) u124 124),Z914,Z914⟩,⟨(R u91 Z1591 91),Z6263,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2897 116),Z7458,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4156,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1137,Z5372,Z1137,Z1137⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6713,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u108 Z600 108),(R Z4444 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1307,(R Z5636 u112 112),Z1307,Z1307⟩,⟨(R u47 Z2188 47),Z6901,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u111 111),Z5063,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1512,Z6105,Z1512,Z1512⟩,⟨(R u116 Z2685 116),Z7199,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3833,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u27 Z941 27),(R Z5216 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1631 u64 64),Z6320,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u121 Z2932 121),Z7657,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z478,(R Z4228 u112 112),Z478,Z478⟩,⟨(R u55 Z1158 55),(R Z5431 u22 22),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1901 101),Z6739,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R Z640 u5 5),(R Z4528 u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1357,Z5955,Z1357,Z1357⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6934,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3412⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3656,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z801 u8 8),Z5086,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1536,Z6138,Z1536,Z1536⟩,⟨(R (R (R Z2777 u22 22) u38 38) u53 53),Z7295,(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R (R Z2777 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R u72 Z336 72),Z3873,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1001,Z5288,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6392,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z507,Z4300,Z507,Z507⟩,⟨Z1201,(R Z5472 u22 22),Z1201,Z1201⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6771,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u110 Z3203 110)⟩,⟨⟨Z676,Z4616,Z676,Z676⟩,⟨(R u91 Z1388 91),Z5984,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u110 Z2381 110) u112 112),Z6989,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z5120 u112 112),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1552,Z6202,Z1552,Z1552⟩,⟨(R u55 Z2811 55),Z7362,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u72 Z394 72),(R Z4112 u124 124),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u116 Z1030 116),(R Z5337 u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1813,Z6500,Z1813,Z1813⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z555 91),Z4372,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u72 Z1239 72),Z5521,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u121 Z2100 121),Z6826,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z708,Z4704,Z708,Z708⟩,⟨(R u27 Z1404 27),Z6032,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),Z7059,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u47 Z742 47),(R Z4956 u22 22),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R Z1494 u85 85),Z6068,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u116 Z2582 116),Z7125,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u72 Z180 72),Z3810,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z922,Z5195,Z922,Z922⟩,⟨(R u91 Z1598 91),Z6301,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2901,Z7504,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z441 65),(R Z4178 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1141,(R Z5415 u124 124),Z1141,Z1141⟩,⟨(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),Z6717,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z606 108),Z4464,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1329,(R Z5734 u112 112),Z1329,Z1329⟩,⟨(R Z2222 u111 111),Z6906,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z778,(R Z5070 u124 124),Z778,Z778⟩,⟨(R Z1521 u22 22),Z6109,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7212,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R u72 Z287 72),Z3840,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z967 91),(R Z5220 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1641 128),Z6340,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u121 Z2936 121),Z7709,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z483,Z4248,Z483,Z483⟩,⟨(R u55 (R u21 Z1163 21) 55),(R Z5437 u22 22),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6749,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u128 Z3188 128)⟩,⟨⟨Z647,Z4548,Z647,Z647⟩,⟨(R u27 Z1371 27),Z5962,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2296 37),Z6943,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z808 72),(R Z5091 u22 22),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1540,Z6160,Z1540,Z1540⟩,⟨Z2786,Z7308,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z382 72),Z3879,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1012 u52 52),(R Z5313 u22 22),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6452,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨Z511,(R Z4314 u22 22),Z511,Z511⟩,⟨Z1219,(R (R Z5488 u22 22) u112 112),Z1219,Z1219⟩,⟨(R u72 Z2047 72),Z6782,(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R u55 (R u47 Z3231 47) 55)⟩,⟨⟨Z683,Z4644,Z683,Z683⟩,⟨(R u91 Z1392 91),Z5995,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2388 47),Z7037,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,⟨(R Z878 u85 85),(R Z5131 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1559 27),Z6222,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u55 (R (R Z2827 u39 39) u53 53) 55),Z7400,(R u55 (R (R Z2827 u39 39) u53 53) 55),(R u55 (R (R Z2827 u39 39) u53 53) 55)⟩⟩,⟨⟨(R u72 Z398 72),Z4124,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u116 Z1035 116),Z5342,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1818,Z6504,Z1818,Z1818⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z566,Z4384,Z566,Z566⟩,⟨(R u72 Z1246 72),Z5547,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2117,Z6848,Z2117,Z2117⟩,Z3322⟩,⟨⟨(R u110 Z712 110),(R Z4724 u124 124),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1425 91),Z6041,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2523 121),Z7070,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z753,Z4973,Z753,Z753⟩,⟨(R Z1499 u85 85),Z6072,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u55 Z2606 55),Z7176,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨(R u72 Z186 72),Z3816,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z929,(R Z5205 u124 124),Z929,Z929⟩,⟨Z1614,Z6306,Z1614,Z1614⟩,⟨(R u128 Z2905 128),Z7519,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z459,Z4192,Z459,Z459⟩,⟨(R Z1145 u85 85),(R Z5419 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1892 101),Z6723,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u108 Z611 108),Z4480,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1345,(R Z5819 u112 112),Z1345,Z1345⟩,⟨(R u108 Z2264 108),Z6917,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3639,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z784,Z5075,Z784,Z784⟩,⟨Z1527,Z6114,Z1527,Z1527⟩,⟨(R (R u116 Z2698 116) u124 124),Z7235,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3859,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z977 91),(R Z5228 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,Z6366,Z1646,Z1646⟩,(R u121 Z2941 121)⟩,⟨⟨Z488,Z4260,Z488,Z488⟩,⟨Z1180,(R Z5443 u22 22),Z1180,Z1180⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6755,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,(R u128 Z3195 128)⟩,⟨⟨Z666,Z4572,Z666,Z666⟩,⟨(R u91 Z1379 91),Z5967,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z6951,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z815,(R Z5098 u22 22),Z815,Z815⟩,⟨Z1544,Z6180,Z1544,Z1544⟩,⟨Z2794,Z7317,Z2794,Z2794⟩⟩,⟨⟨(R u72 Z386 72),Z4068,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1018,(R Z5317 u22 22),Z1018,Z1018⟩,⟨Z1773,Z6460,Z1773,Z1773⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z520 27),(R Z4328 u22 22),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5495 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u57 Z2067 57),Z6794,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3294 128)⟩,⟨⟨Z699,(R (R Z4664 u112 112) u124 124),Z699,Z699⟩,⟨(R u27 Z1396 27),Z5999,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 Z2395 47),Z7042,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3491⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3763,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z898,(R Z5141 u112 112),Z898,Z898⟩,⟨(R u27 Z1566 27),Z6236,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u55 (R Z2831 u39 39) 55),Z7423,(R u55 (R Z2831 u39 39) 55),(R u55 (R Z2831 u39 39) 55)⟩⟩,⟨⟨(R u72 Z402 72),Z4134,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z5352,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u34 Z1831 34),Z6572,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z577,Z4408,Z577,Z577⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5569 u112 112) u124 124),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6885,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3337⟩,⟨⟨(R u110 Z716 110),(R Z4906 u22 22),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1447,Z6045,Z1447,Z1447⟩,⟨Z2541,Z7079,Z2541,Z2541⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z726,(R Z4937 u22 22),Z726,Z726⟩,⟨(R u21 Z1461 21),Z6056,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u34 Z2561 34),Z7092,(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨(R u72 Z172 72),Z3780,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z909 u22 22),(R Z5165 u112 112),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u91 Z1585 91),Z6258,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u55 Z2869 55),Z7436,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R u1 Z408 1),Z4150,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1134,(R Z5366 u112 112),Z1134,Z1134⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6618,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z3112 57)⟩,⟨⟨Z593,Z4432,Z593,Z593⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5592,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 Z2162 110),Z6892,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z771,(R Z5058 u22 22),Z771,Z771⟩,⟨Z1506,Z6101,Z1506,Z1506⟩,⟨(R Z2646 u119 119),Z7191,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z934,(R Z5213 u22 22),Z934,Z934⟩,⟨(R Z1628 u64 64),Z6317,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u57 Z2929 57),Z7635,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z471,Z4216,Z471,Z471⟩,⟨(R u55 (R u21 Z1152 21) 55),(R (R Z5424 u22 22) u112 112),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1897 101),Z6734,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3176⟩,⟨⟨Z628,Z4508,Z628,Z628⟩,⟨Z1354,Z5923,Z1354,Z1354⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6924,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z796,Z5080,Z796,Z796⟩,⟨Z1533,Z6134,Z1533,Z1533⟩,⟨Z2753,Z7262,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z332 72),Z3864,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z990,Z5264,Z990,Z990⟩,⟨(R u128 Z1652 128),Z6372,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2946⟩,⟨⟨Z501,Z4280,Z501,Z501⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z5457 u22 22) u112 112),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2009 u111 111) u119 119),Z6767,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R u128 (R u110 Z3200 110) 128)⟩,⟨⟨Z672,(R Z4596 u112 112),Z672,Z672⟩,⟨(R u91 Z1384 91),Z5974,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u110 Z2378 110) u112 112),Z6979,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u1 Z833 1),Z5105,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1549,Z6191,Z1549,Z1549⟩,⟨Z2803,Z7344,Z2803,Z2803⟩⟩,⟨⟨(R u72 Z391 72),(R Z4096 u112 112),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1027,Z5328,Z1027,Z1027⟩,⟨(R (R Z1791 u33 33) u39 39),Z6482,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z548 91),(R Z4356 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1236,Z5510,Z1236,Z1236⟩,⟨(R u57 Z2083 57),Z6818,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R u110 Z704 110),Z4688,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u27 Z1401 27),Z6020,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 (R Z2408 u39 39) 47),Z7054,(R u47 (R Z2408 u39 39) 47),(R u47 (R Z2408 u39 39) 47)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3575,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u47 Z733 47),(R Z4953 u22 22),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1476,Z6065,Z1476,Z1476⟩,⟨Z2574,Z7115,Z2574,Z2574⟩⟩,⟨⟨Z176,Z3787,Z176,Z176⟩,⟨Z918,(R Z5177 u112 112),Z918,Z918⟩,⟨(R u91 Z1592 91),Z6264,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2898 116),Z7465,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z429,(R Z4164 u112 112),Z429,Z429⟩,⟨Z1138,(R Z5375 u112 112),Z1138,Z1138⟩,⟨(R u108 Z1862 108),Z6714,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z602,Z4448,Z602,Z602⟩,⟨Z1319,(R Z5656 u112 112),Z1319,Z1319⟩,⟨(R Z2194 u44 44),Z6902,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z775 u111 111),Z5065,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1513,Z6106,Z1513,Z1513⟩,⟨(R u116 Z2686 116),Z7203,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3835,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z945 27),(R Z5217 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1632 u64 64),Z6337,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u121 Z2933 121),Z7664,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z480,Z4232,Z480,Z480⟩,⟨(R u21 Z1160 21),(R Z5432 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1902 101),Z6740,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R Z642 u5 5),Z4532,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1358,Z5956,Z1358,Z1358⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6935,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨(R Z803 u8 8),(R Z5088 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1537,Z6139,Z1537,Z1537⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),Z7298,(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z352,Z3874,Z352,Z352⟩,⟨Z1003,(R Z5294 u112 112),Z1003,Z1003⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6449,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z508,(R Z4304 u124 124),Z508,Z508⟩,⟨Z1206,(R Z5480 u22 22),Z1206,Z1206⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z6776,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,(R u110 Z3204 110)⟩,⟨⟨Z677,(R Z4624 u112 112),Z677,Z677⟩,⟨(R u91 Z1389 91),Z5986,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2383 47),Z7001,(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5121,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1553,Z6203,Z1553,Z1553⟩,⟨(R u55 Z2813 55),Z7367,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u72 Z395 72),Z4116,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u116 Z1031 116),Z5338,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1814,Z6501,Z1814,Z1814⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z557 91),Z4376,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u72 Z1241 72),Z5528,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u121 Z2102 121),Z6830,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3317⟩,⟨⟨Z709,(R Z4710 u124 124),Z709,Z709⟩,⟨(R u91 Z1421 91),Z6034,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2511 u33 33) u53 53),Z7060,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z745,(R Z4960 u22 22),Z745,Z745⟩,⟨(R Z1495 u85 85),Z6069,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2585,Z7137,Z2585,Z2585⟩⟩,⟨⟨Z181,Z3811,Z181,Z181⟩,⟨Z924,Z5196,Z924,Z924⟩,⟨Z1603,Z6302,Z1603,Z1603⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7509,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4180 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1142 u85 85),(R Z5416 u124 124),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1889 101),Z6719,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z607 108),Z4468,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1330,(R Z5736 u112 112),Z1330,Z1330⟩,⟨(R u108 Z2251 108),Z6908,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z780,Z5072,Z780,Z780⟩,⟨(R Z1524 u22 22),Z6110,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7227,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z293,Z3841,Z293,Z293⟩,⟨(R u91 Z970 91),(R Z5221 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1642 128),Z6354,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u121 Z2938 121),Z7773,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z484,Z4252,Z484,Z484⟩,⟨(R u55 (R u21 Z1164 21) 55),(R Z5439 u22 22),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1934 101),Z6750,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u110 Z3192 110)⟩,⟨⟨Z656,Z4556,Z656,Z656⟩,⟨(R u27 Z1372 27),Z5964,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6947,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z809,(R Z5092 u22 22),Z809,Z809⟩,⟨Z1541,Z6170,Z1541,Z1541⟩,⟨Z2788,Z7309,Z2788,Z2788⟩⟩,⟨⟨(R u72 Z383 72),Z3881,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1013 u52 52),(R Z5314 u22 22),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6457,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u57 Z2954 57)⟩,⟨⟨Z512,(R Z4316 u22 22),Z512,Z512⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z5490 u22 22) u112 112),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u72 Z2056 72),Z6784,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u128 Z3241 128)⟩,⟨⟨Z685,Z4648,Z685,Z685⟩,⟨(R u91 Z1393 91),Z5996,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2389 47),Z7038,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3475⟩⟩,⟨⟨⟨Z149,Z3756,Z149,Z149⟩,⟨Z883,(R Z5135 u124 124),Z883,Z883⟩,⟨(R u27 Z1560 27),Z6223,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u55 (R Z2828 u53 53) 55),Z7402,(R u55 (R Z2828 u53 53) 55),(R u55 (R Z2828 u53 53) 55)⟩⟩,⟨⟨(R u72 Z399 72),Z4126,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1036,(R Z5345 u112 112),Z1036,Z1036⟩,⟨(R u34 Z1819 34),Z6569,(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z567,Z4388,Z567,Z567⟩,⟨(R u72 Z1247 72),Z5550,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u34 Z2126 34),Z6853,(R u34 Z2126 34),(R u34 Z2126 34)⟩,Z3323⟩,⟨⟨(R u110 Z713 110),(R Z4728 u124 124),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u91 Z1426 91),Z6042,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2525 121),Z7071,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3599,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z755,Z4975,Z755,Z755⟩,⟨Z1500,Z6089,Z1500,Z1500⟩,⟨(R u55 Z2613 55),Z7180,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨Z191,Z3817,Z191,Z191⟩,⟨Z930,Z5206,Z930,Z930⟩,⟨Z1617,Z6313,Z1617,Z1617⟩,⟨(R u57 Z2915 57),Z7531,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z462,Z4200,Z462,Z462⟩,⟨(R Z1146 u85 85),(R Z5420 u22 22),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1893 101),Z6728,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z612,(R Z4488 u112 112),Z612,Z612⟩,⟨Z1347,(R Z5849 u112 112),Z1347,Z1347⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6918,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3386⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3641,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z787,Z5076,Z787,Z787⟩,⟨Z1528,Z6116,Z1528,Z1528⟩,⟨(R (R u116 Z2699 116) u124 124),Z7239,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3860,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z980 91),Z5230,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1647 128),Z6367,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u121 Z2942 121)⟩,⟨⟨Z496,Z4264,Z496,Z496⟩,⟨Z1182,(R (R Z5447 u22 22) u112 112),Z1182,Z1182⟩,⟨(R u101 Z1941 101),Z6756,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u128 (R u110 Z3196 110) 128)⟩,⟨⟨Z668,Z4576,Z668,Z668⟩,⟨(R u91 Z1380 91),Z5968,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),Z6956,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u72 Z817 72),(R (R Z5099 u22 22) u124 124),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1545,Z6186,Z1545,Z1545⟩,⟨Z2797,Z7332,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z387 72),Z4072,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u116 Z1019 116),(R (R Z5320 u22 22) u112 112),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6461,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z522 27),(R Z4332 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5498 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u57 Z2070 57),Z6795,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 Z3299 128)⟩,⟨⟨Z700,(R Z4668 u112 112),Z700,Z700⟩,⟨(R u27 Z1397 27),Z6000,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2398 47),Z7044,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3495⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3769,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z904 u22 22),Z5142,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u27 Z1570 27),Z6238,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u55 (R (R Z2832 u39 39) u53 53) 55),Z7425,(R u55 (R (R Z2832 u39 39) u53 53) 55),(R u55 (R (R Z2832 u39 39) u53 53) 55)⟩⟩,⟨⟨(R u72 Z403 72),Z4136,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R Z5356 u112 112),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6589,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z579,(R Z4412 u124 124),Z579,Z579⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5573,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),Z6886,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3339⟩,⟨⟨(R u110 Z717 110),Z4908,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u21 Z1449 21),Z6046,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u34 Z2547 34),Z7083,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z727,Z4939,Z727,Z727⟩,⟨Z1463,Z6057,Z1463,Z1463⟩,⟨(R Z2563 u52 52),Z7107,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u72 Z173 72),Z3782,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z910,(R Z5169 u124 124),Z910,Z910⟩,⟨(R u91 Z1586 91),Z6260,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2875,Z7441,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z411 1),Z4152,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1135,(R Z5370 u124 124),Z1135,Z1135⟩,⟨(R u108 Z1853 108),Z6619,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 Z595 108),Z4436,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5601 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z6893,Z2170,Z2170⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z772 u111 111),Z5059,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1507,Z6102,Z1507,Z1507⟩,⟨(R u116 Z2674 116),Z7193,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3825,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z935,(R Z5214 u22 22),Z935,Z935⟩,⟨(R Z1629 u64 64),Z6318,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u121 Z2930 121),Z7640,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z472,Z4220,Z472,Z472⟩,⟨(R u55 Z1155 55),(R Z5425 u22 22),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1898 101),Z6736,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z3180 u64 64)⟩,⟨⟨Z637,Z4516,Z637,Z637⟩,⟨Z1355,Z5953,Z1355,Z1355⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6929,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z798 u8 8),(R Z5081 u112 112),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,Z6136,Z1534,Z1534⟩,⟨Z2764,Z7269,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z334 72),Z3866,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z992,(R Z5270 u112 112),Z992,Z992⟩,⟨Z1653,Z6389,Z1653,Z1653⟩,(R u57 Z2947 57)⟩,⟨⟨Z504,(R Z4288 u112 112),Z504,Z504⟩,⟨(R Z1199 u119 119),(R Z5460 u22 22),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2011,Z6768,Z2011,Z2011⟩,(R u110 Z3201 110)⟩,⟨⟨Z673,Z4608,Z673,Z673⟩,⟨(R u91 Z1385 91),Z5976,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u110 Z2379 110) u112 112),Z6983,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5111,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1550,Z6198,Z1550,Z1550⟩,⟨Z2804,Z7345,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z392 72),Z4104,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u116 Z1028 116),Z5329,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1799,Z6484,Z1799,Z1799⟩,(R Z2998 u124 124)⟩,⟨⟨(R u91 Z550 91),(R (R Z4360 u22 22) u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1237 72),Z5511,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u121 Z2093 121),Z6820,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨(R u110 Z706 110),Z4692,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1402 27),Z6029,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2444 47),Z7056,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u47 Z734 47),(R Z4954 u22 22),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨Z1477,Z6066,Z1477,Z1477⟩,⟨(R u116 Z2578 116),Z7119,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u72 Z178 72),Z3789,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z920,(R Z5191 u124 124),Z920,Z920⟩,⟨(R u91 Z1596 91),Z6294,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u128 Z2899 128),Z7501,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1139,(R (R Z5400 u112 112) u124 124),Z1139,Z1139⟩,⟨(R u116 Z1863 116),Z6715,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z604 108),Z4456,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1321,(R Z5691 u112 112),Z1321,Z1321⟩,⟨(R u108 Z2198 108),Z6903,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z776 u111 111),(R Z5066 u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1516,Z6107,Z1516,Z1516⟩,⟨(R u116 Z2689 116),Z7206,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u72 Z284 72),Z3837,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u27 Z954 27),(R Z5218 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,Z6338,Z1635,Z1635⟩,⟨(R u121 Z2934 121),Z7697,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z481,Z4240,Z481,Z481⟩,⟨(R u55 (R u21 Z1161 21) 55),(R Z5433 u22 22),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u101 Z1903 101),Z6745,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z643 u5 5),Z4540,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1363 27),Z5958,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6937,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z805 72),(R Z5089 u22 22),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1538,Z6140,Z1538,Z1538⟩,⟨(R (R Z2779 u22 22) u38 38),Z7299,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z380 72),Z3875,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1006,(R (R Z5295 u112 112) u124 124),Z1006,Z1006⟩,⟨(R u34 Z1726 34),Z6450,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u57 Z2951 57)⟩,⟨⟨Z509,Z4308,Z509,Z509⟩,⟨Z1208,(R (R Z5481 u22 22) u112 112),Z1208,Z1208⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6779,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,Z3211⟩,⟨⟨Z679,Z4628,Z679,Z679⟩,⟨(R u91 Z1390 91),Z5993,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2385 47),Z7006,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u65 Z859 65),Z5123,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),Z6204,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u55 Z2815 55),Z7374,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R u72 Z396 72),Z4120,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u116 Z1033 116),Z5340,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1815,Z6502,Z1815,Z1815⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z558 91),Z4380,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u72 Z1243 72),Z5532,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u121 Z2106 121),Z6831,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3319⟩,⟨⟨(R u110 Z710 110),(R Z4712 u124 124),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u91 Z1422 91),Z6038,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2516 121),Z7065,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z751,(R Z4962 u22 22),Z751,Z751⟩,⟨Z1496,Z6070,Z1496,Z1496⟩,⟨(R Z2592 u98 98),Z7142,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u72 Z184 72),Z3813,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z927,Z5197,Z927,Z927⟩,⟨Z1606,Z6303,Z1606,Z1606⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7513,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1143 u85 85),Z5417,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1890 101),Z6720,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 Z609 108),Z4472,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1331,Z5749,Z1331,Z1331⟩,⟨(R u108 Z2253 108),Z6909,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3635,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z781,(R Z5073 u22 22),Z781,Z781⟩,⟨(R Z1525 u22 22),Z6111,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 Z2696 116),Z7229,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z298,Z3854,Z298,Z298⟩,⟨(R u91 Z971 91),Z5223,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z6358,Z1644,Z1644⟩,(R u121 Z2939 121)⟩,⟨⟨Z485,(R Z4256 u22 22),Z485,Z485⟩,⟨(R u55 Z1167 55),(R (R Z5440 u22 22) u124 124),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1935 101),Z6752,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z3193⟩,⟨⟨Z660,Z4560,Z660,Z660⟩,⟨(R u27 Z1377 27),Z5965,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6948,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u72 Z811 72),(R Z5094 u22 22),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1542,Z6174,Z1542,Z1542⟩,⟨Z2790,Z7311,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z384 72),Z4056,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1014 u52 52),(R Z5315 u22 22),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6458,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z515 27),(R Z4320 u22 22),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1223 u22 22),(R (R (R Z5491 u22 22) u112 112) u124 124),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R Z2058 u112 112),Z6785,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨Z688,(R Z4652 u112 112),Z688,Z688⟩,⟨Z1394,Z5997,Z1394,Z1394⟩,⟨(R u47 Z2392 47),Z7039,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3488⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z887,Z5138,Z887,Z887⟩,⟨(R u27 Z1564 27),Z6224,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u55 (R (R Z2829 u39 39) u53 53) 55),Z7403,(R u55 (R (R Z2829 u39 39) u53 53) 55),(R u55 (R (R Z2829 u39 39) u53 53) 55)⟩⟩,⟨⟨(R u72 Z400 72),Z4128,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5349 u124 124),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u34 Z1822 34),Z6570,(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z570,(R Z4396 u112 112),Z570,Z570⟩,⟨Z1249,(R Z5559 u112 112),Z1249,Z1249⟩,⟨(R u34 Z2137 34),Z6860,(R u34 Z2137 34),(R u34 Z2137 34)⟩,Z3326⟩,⟨⟨Z714,Z4732,Z714,Z714⟩,⟨(R u91 Z1428 91),Z6043,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),Z7073,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3601,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,Z5008,Z758,Z758⟩,⟨Z1501,Z6090,Z1501,Z1501⟩,⟨(R Z2618 u52 52),Z7185,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3818,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z931,(R Z5208 u22 22),Z931,Z931⟩,⟨Z1618,Z6314,Z1618,Z1618⟩,⟨(R u57 Z2918 57),Z7536,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z463,Z4204,Z463,Z463⟩,⟨Z1147,(R Z5421 u22 22),Z1147,Z1147⟩,⟨(R u101 Z1894 101),Z6731,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3155⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨Z1350,Z5879,Z1350,Z1350⟩,⟨(R (R u108 Z2271 108) u112 112),Z6920,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z789,Z5077,Z789,Z789⟩,⟨Z1529,Z6122,Z1529,Z1529⟩,⟨(R u101 Z2732 101),Z7240,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3861,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z982 91),Z5231,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1648 128),Z6369,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u121 Z2943 121)⟩,⟨⟨Z497,Z4268,Z497,Z497⟩,⟨(R Z1195 u85 85),(R Z5450 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1985 101),Z6761,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u128 Z3197 128)⟩,⟨⟨Z669,(R Z4580 u124 124),Z669,Z669⟩,⟨(R u91 Z1381 91),Z5969,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2374 110),Z6971,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3692,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u72 Z820 72),(R Z5100 u22 22),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1546,Z6188,Z1546,Z1546⟩,⟨Z2800,Z7334,Z2800,Z2800⟩⟩,⟨⟨(R u72 Z388 72),Z4080,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u116 Z1022 116),(R (R Z5324 u22 22) u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6462,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z528 27),(R Z4336 u22 22),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u72 Z1230 72),(R (R Z5503 u22 22) u124 124),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u57 Z2074 57),Z6797,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u110 Z701 110),(R Z4672 u112 112),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u27 Z1398 27),Z6017,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2401 47),Z7045,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3496⟩⟩,⟨⟨⟨Z165,Z3774,Z165,Z165⟩,⟨(R Z905 u22 22),(R Z5154 u124 124),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u27 Z1572 27),Z6246,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2859,Z7426,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z404 72),Z4140,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R Z5360 u124 124),(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨(R u108 Z1849 108),Z6590,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3105⟩,⟨⟨Z582,Z4416,Z582,Z582⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5581 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u110 Z2150 110),Z6887,(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3341⟩,⟨⟨Z718,Z4910,Z718,Z718⟩,⟨(R u21 Z1455 21),Z6047,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u34 Z2551 34),Z7084,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42476 ok42476)
