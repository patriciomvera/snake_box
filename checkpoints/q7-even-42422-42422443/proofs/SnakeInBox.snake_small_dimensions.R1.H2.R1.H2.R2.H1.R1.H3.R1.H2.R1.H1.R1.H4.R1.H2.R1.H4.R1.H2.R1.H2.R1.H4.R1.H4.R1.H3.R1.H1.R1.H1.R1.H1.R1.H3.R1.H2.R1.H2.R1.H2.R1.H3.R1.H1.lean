import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s27977 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362935382) (lf 155655) (lf 155655)) (node (lf 58278008963116) (lf 98415417589768) (lf 58278008963116) (lf 58278008963116)) (node (lf 786513) (lf 8707754990291166740488) (lf 786513) (lf 786513)) (node (lf 2056419) (lf 8707709967489032486944) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 7084387479601361141788) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849705) (lf 1153019920428040206) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825364418591) (lf 1062939679260966924) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180253) (lf 7305757426680649449520) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682651) (lf 9297969755648862617644) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 103366106398780) (lf 16711622825) (lf 16711622825)) (node (lf 1099008067021611234) (lf 8191075022739054264334) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3375401) (lf 8707854103567829532742) (lf 3375401) (lf 3375401))) (node (node (lf 450388552992464930) (lf 9298167925027583557696) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 12953575583) (lf 1062924286097981448) (lf 12953575583) (lf 12953575583)) (node (lf 138554573168868) (lf 9445453626350655242266) (lf 138554573168868) (lf 138554573168868)) (lf 138549069316126))) (node (node (node (lf 1543626759) (lf 136353804124246) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350157) (lf 98415418392584) (lf 33538393350157) (lf 33538393350157)) (node (lf 16376365269) (lf 8707908112678497615880) (lf 16376365269) (lf 16376365269)) (node (lf 16980549845) (lf 8707854082677108604960) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546503) (lf 9150666010240467468316) (lf 10671546503) (lf 10671546503)) (node (lf 1532083) (lf 936847139521822752) (lf 1532083) (lf 1532083)) (node (lf 6510338081) (lf 1044938474622779404) (lf 6510338081) (lf 6510338081)) (node (lf 115457138711704186634747966) (lf 8560226095687728234544) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 105014166282395) (lf 9150666019036560490540) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 1044949474772582480) (lf 35738222026797) (lf 35738222026797)) (node (lf 1108013067185733798) (lf 8117360104038119899150) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3547567) (lf 8707863116264642429008) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 1080981571735781462) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421873) (lf 6051225685288554807304) (lf 106115691421873) (lf 106115691421873)) (node (lf 70926084202605) (lf 8191201130125690634266) (lf 70926084202605) (lf 70926084202605)) (lf 102266124582956))) (node (node (node (lf 21991843241990) (lf 139654620758136) (lf 21991843241990) (lf 21991843241990)) (node (lf 1062952877965025444) (lf 114361222430732) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8053768216) (lf 78072707661836) (lf 8053768216) (lf 8053768216)) (node (lf 8121032761) (lf 8117360116132747804708) (lf 8121032761) (lf 8121032761))) (node (node (lf 101165808427144) (lf 8264925063722461151272) (lf 101165808427144) (lf 101165808427144)) (node (lf 93696104730989123072213014) (lf 1044933530847346724) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 141302345490653) (lf 1153035862406725644) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808609) (lf 7674737350748855124028) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357631641) (lf 1135023666007867438) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570810925) (lf 120953661784115) (lf 68723570810925) (lf 68723570810925)) (node (lf 132506789404901) (lf 891790798927478798) (lf 132506789404901) (lf 132506789404901)) (node (lf 3441021) (lf 9445795936206219739228) (lf 3441021) (lf 3441021))) (node (node (lf 57728185999397) (lf 1117010369560117334) (lf 57728185999397) (lf 57728185999397)) (node (lf 9445602264933595545776) (lf 8117288043145546956808) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70926084153393) (lf 8707854079378573721626) (lf 70926084153393) (lf 70926084153393)) (lf 125356003328046))) (node (node (node (lf 2953019405) (lf 6420223628153316507676) (lf 2953019405) (lf 2953019405)) (node (lf 26941189365801) (lf 140749501890572) (lf 26941189365801) (lf 26941189365801)) (node (lf 68175962783772) (lf 846764694902669324) (lf 68175962783772) (lf 68175962783772)) (node (lf 17114816699) (lf 8560226089090658467876) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093878299) (lf 1008922876038610984) (lf 4093878299) (lf 4093878299)) (node (lf 3825639465) (lf 1112510066051481648) (lf 3825639465) (lf 3825639465)) (node (lf 15504023779) (lf 5903651735997144842254) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002305) (lf 9445723861019995635772) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1335331) (lf 8265006138411358617658) (lf 1335331) (lf 1335331)) (node (lf 7084401006900703232156) (lf 135805524623468) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9150666052579047833768) (lf 9445732842930482954254) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 92369446043676)) (node (node (lf 128105521160357) (lf 9372063005305799114848) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557309112518) (lf 6936768480020026228744) (lf 127557309112518) (lf 127557309112518)) (node (lf 1085497268139327664) (lf 8707601881097975398432) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 13423296570)))) (node (node (node (node (lf 1106053) (lf 16107765872) (lf 1106053) (lf 1106053)) (node (lf 3288703013) (lf 720650710592782344) (lf 3288703013) (lf 3288703013)) (node (lf 7516979281) (lf 8560226073697495678984) (lf 7516979281) (lf 7516979281)) (node (lf 1859763) (lf 8117459193125526880288) (lf 1859763) (lf 1859763))) (node (node (lf 1879244818) (lf 116561655595036) (lf 1879244818) (lf 1879244818)) (node (lf 864788446912544936) (lf 1112479278249050138) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 567506335982862366) (lf 891809487940616204) (lf 567506335982862366) (lf 567506335982862366)) (node (lf 141304224653533) (lf 8560136023695180660784) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 120958896808090) (lf 8855301941074556616748) (lf 120958896808090) (lf 120958896808090)) (node (lf 4094124059) (lf 936857586157355078) (lf 4094124059) (lf 4094124059)) (node (lf 1099008066820260004) (lf 9445453619753585475598) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522861) (lf 9445732873716808532038) (lf 3522861) (lf 3522861))) (node (node (lf 125906229436579) (lf 9372026958916594040896) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 5903597689503081414664) (lf 17114325179) (lf 17114325179)) (node (lf 138554371768492) (lf 738675008666370074) (lf 138554371768492) (lf 138554371768492)) (lf 102265856147496))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 78073311641612) (lf 59927477723173) (lf 59927477723173)) (node (lf 103367511432038389123694614) (lf 1152996279988371464) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443416757) (lf 8707863089876363362336) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 9372062967922403770396) (lf 1253401) (lf 1253401)) (node (lf 3825639461) (lf 1112518861070893088) (lf 3825639461) (lf 3825639461)) (node (lf 6510321745) (lf 936857579513495564) (lf 6510321745) (lf 6510321745)) (node (lf 140204578693311) (lf 8191345257408394657840) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 122606352326799) (lf 9372080991117006307372) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504349) (lf 1062963869255565392) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500755045) (lf 7305757407988951777294) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 1044949470142070864) (lf 3391845) (lf 3391845))) (node (node (lf 6912548903) (lf 1135030264822464608) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 7674539163777948139528) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856913489) (lf 7674737332057157451802) (lf 62129856913489) (lf 62129856913489)) (lf 123156845821996))) (node (node (node (lf 92919001325701) (lf 8264843990133075312664) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060943) (lf 122057803939852) (lf 61026184060943) (lf 61026184060943)) (node (lf 8255152219) (lf 792718200033984524) (lf 8255152219) (lf 8255152219)) (node (lf 141303956185273) (lf 792723701753053220) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 405355854179819538) (lf 9371729708147047514152) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 1515671) (lf 1112518861339328548) (lf 1515671) (lf 1515671)) (node (lf 141302345490593) (lf 120953661784076) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023611969) (lf 8707755018878469062716) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123705863954585) (lf 8264979113515059462196) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187757) (lf 1153057309192093790) (lf 106115557187757) (lf 106115557187757)) (node (lf 132506789404873) (lf 8560226076996030562318) (lf 132506789404873) (lf 132506789404873)) (node (lf 3441023) (lf 9445795937305731367006) (lf 3441023) (lf 3441023))) (node (node (lf 89464347826474012186542088) (lf 1080989269122482276) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9445602263833815416992) (lf 720650714552205320) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141303419347177) (lf 999883787054333978) (lf 141303419347177) (lf 141303419347177)) (lf 139649654702126))) (node (node (node (lf 3087130630) (lf 8855193845887406506012) (lf 3087130630) (lf 3087130630)) (node (lf 62126769446959) (lf 806241099852414990) (lf 62126769446959) (lf 62126769446959)) (node (lf 139103053717661) (lf 999887084514967564) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889558125) (lf 8191345250811324891172) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569883) (lf 9150611973642008690728) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120705081) (lf 96764405637168) (lf 8120705081) (lf 8120705081)) (node (lf 6778806309) (lf 7674539167076483022862) (lf 6778806309) (lf 6778806309)) (node (lf 141304224751809) (lf 9445732868219250393148) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11208532131) (lf 1080973874214862906) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 140749501890670) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255299691) (lf 1062927584767868942) (lf 8255299691) (lf 8255299691)) (lf 13423050780)) (node (node (lf 128104984289417) (lf 9150666049822886068324) (lf 128104984289417) (lf 128104984289417)) (node (lf 127557309112456) (lf 8560081958509419560968) (lf 127557309112456) (lf 127557309112456)) (node (lf 958515) (lf 7305703374689027883040) (lf 958515) (lf 958515)) (lf 126456320278586)))) (node (node (node (node (lf 1335431) (lf 15034122336) (lf 1335431) (lf 1335431)) (node (lf 4094009381) (lf 891811141637423112) (lf 4094009381) (lf 4094009381)) (node (lf 49483795292178) (lf 8191345235418162102280) (lf 49483795292178) (lf 49483795292178)) (node (lf 8121131109) (lf 8117504229121800667168) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 1117002669220626460) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880040) (lf 1112511164086730778) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1144037465621446814) (lf 1044931877552914444) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104664527037) (lf 7674737344151785357360) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52229017165851) (lf 116561655726124) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001394393243) (lf 108859033698355) (lf 138001394393243) (lf 138001394393243)) (node (lf 61029942616135) (lf 7674584203072756809742) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359031) (lf 1062958371093446726) (lf 3359031) (lf 3359031))) (node (node (lf 125906229469349) (lf 123159531028576) (lf 125906229469349) (lf 125906229469349)) (node (lf 9371810785588751483038) (lf 7305550239107557474312) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62129856897071) (lf 8117360110635189665818) (lf 62129856897071) (lf 62129856897071)) (lf 125355600674856))) (node (node (node (lf 13355786375) (lf 136354743648356) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 135800423710732) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108007568553853078) (lf 792711602964119564) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974935) (lf 1044923081863004192) (lf 974935) (lf 974935))) (node (node (lf 2214797321) (lf 1117002669354844190) (lf 2214797321) (lf 2214797321)) (node (lf 103916265447589) (lf 846775147242684452) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555735073) (lf 1062958370958917644) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153061708849987774) (lf 9445723854422925869104) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122606218076303) (lf 116561655742510) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860061) (lf 135803645575248) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500754985) (lf 8560136005003482988558) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539315) (lf 1153035862406971472) (lf 3539315) (lf 3539315))) (node (node (lf 15503515811) (lf 1117018065336205412) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 8707556831907562078216) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856716849) (lf 8117504225823265783834) (lf 62129856716849) (lf 62129856716849)) (lf 138550008840236))) (node (node (node (lf 756688309476966532) (lf 116561655562264) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015240155279) (lf 127551335628812) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376087579) (lf 990876586591076364) (lf 6376087579) (lf 6376087579)) (node (lf 1121531563521933496) (lf 8707709969688055742500) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102265185861787) (lf 7084387486198430908456) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564839) (lf 846775148047990832) (lf 1564839) (lf 1564839)) (node (lf 141302345375905) (lf 122053173428236) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926889525345) (lf 8560226102284798001212) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 123708011454621) (lf 8855301945472603127860) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 1112518865902731368) (lf 103916399599773) (lf 103916399599773)) (node (lf 136904835899593) (lf 8191345238716696985614) (lf 136904835899593) (lf 136904835899593)) (lf 95667712540696)) (node (node (lf 128104447402149) (lf 8855473100950141190230) (lf 128104447402149) (lf 128104447402149)) (node (lf 6845685766) (lf 7305649318299359805448) (lf 6845685766) (lf 6845685766)) (node (lf 141303419347121) (lf 9445795899922336022554) (lf 141303419347121) (lf 141303419347121)) (lf 14228553780))) (node (node (node (lf 11745353871) (lf 7084324429206577840156) (lf 11745353871) (lf 11745353871)) (node (lf 62126769446953) (lf 936847138313863182) (lf 62126769446953) (lf 62126769446953)) (node (lf 138553499295900) (lf 1153009474127265804) (lf 138553499295900) (lf 138553499295900)) (node (lf 68727329235005) (lf 9445723847825856102436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537319477261) (lf 9150666016837537234984) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 1112503469786923068) (lf 12953526453) (lf 12953526453)) (node (lf 7315693605) (lf 8707556835206096961550) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506747171569856) (lf 1153024867290693692) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 24741763391523) (lf 1080973874617516096) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523358271) (lf 738665108095467528) (lf 8523358271) (lf 8523358271)) (node (lf 558507933760831588) (lf 6493974574551758274586) (lf 558507933760831588) (lf 558507933760831588)) (lf 136349911810076)) (node (node (lf 8560081976655523119240) (lf 9372063014101892137072) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1827025) (lf 7674692286165279014920) (lf 1827025) (lf 1827025)) (node (lf 2056437) (lf 8560081971703559094304) (lf 2056437) (lf 2056437)) (lf 139650460008506)))) (node (node (node (node (lf 11006967941) (lf 16913170556) (lf 11006967941) (lf 11006967941)) (node (lf 7315365933) (lf 1112516660436992008) (lf 7315365933) (lf 7315365933)) (node (lf 117661972979858) (lf 9445723832432693313544) (lf 117661972979858) (lf 117661972979858)) (node (lf 16712114405) (lf 936836690805915680) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671562903) (lf 1080980469271363612) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 1112479278651703328) (lf 483379) (lf 483379)) (node (lf 70925010329693) (lf 891816085010481164) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131196) (lf 891809490625151024) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572614550798358) (lf 1117002670294368300) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126003273486450842) (lf 999913472794427443) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 128108608413863) (lf 8707601871202370748430) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 8707854109065387671632) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436549) (lf 136353670561912) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567457) (lf 8559928836122088685576) (lf 70922862567457) (lf 70922862567457)) (node (lf 504464188275212334) (lf 9445525683944693301274) (lf 504464188275212334) (lf 504464188275212334)) (lf 138549740404776))) (node (node (node (lf 1122313) (lf 136355548954736) (lf 1122313) (lf 1122313)) (node (lf 103365905588388) (lf 135802302988300) (lf 103365905588388) (lf 103365905588388)) (node (lf 8120885273) (lf 990869989521211404) (lf 8120885273) (lf 8120885273)) (node (lf 2023639) (lf 1153009474127904800) (lf 2023639) (lf 2023639))) (node (node (lf 87971199107208) (lf 9372026940224896368670) (lf 87971199107208) (lf 87971199107208)) (node (lf 1098979476296319140) (lf 990882084149420068) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8657838113) (lf 999913472794427404) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841393) (lf 9445732861622180626480) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8191210140077751713934) (lf 1080973873409556526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221912093) (lf 1044956066809086003) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642281) (lf 8117459183229922230286) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539321) (lf 8707908158857985982556) (lf 3539321) (lf 3539321))) (node (node (lf 1384489) (lf 1117024662405972080) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 6493974564656153624584) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084186193) (lf 936833392271032346) (lf 70926084186193) (lf 70926084186193)) (lf 105564793733166))) (node (node (node (lf 900812294652502150) (lf 963886878691082264) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 104465417232526) (lf 7382392844) (lf 104465417232526) (lf 104465417232526)) (node (lf 68725987057693) (lf 84669777526796) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 8560181053094384680996) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830107) (lf 1035937876733116456) (lf 2214830107) (lf 2214830107)) (node (lf 2023591) (lf 936847140595564592) (lf 2023591) (lf 2023591)) (node (lf 9445746397716005126304) (lf 1153049056546455564) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70926621089857) (lf 8191345264005464424508) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8265006124671624773784) (lf 9298167918430513791028) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139101174472885) (lf 1153049056546455603) (lf 139101174472885) (lf 139101174472885)) (node (lf 132506789159081) (lf 9445723835731228196878) (lf 132506789159081) (lf 132506789159081)) (lf 131951596797976)) (node (node (lf 101716705222821) (lf 9150666047623862812768) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035271) (lf 8560027915313891016712) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789224625) (lf 7674584212968361459744) (lf 132506789224625) (lf 132506789224625)) (lf 136351522422836))) (node (node (node (lf 221203) (lf 8486285986010308657180) (lf 221203) (lf 221203)) (node (lf 97318524526761) (lf 1062947927880466446) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332690001951) (lf 936838887815544844) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658288700) (lf 9445732855025110859812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6241361933) (lf 8486285994806401679404) (lf 6241361933) (lf 6241361933)) (node (lf 12953526441) (lf 1062952878165819452) (lf 12953526441) (lf 12953526441)) (node (lf 130307497681061) (lf 6936696425724523053070) (lf 130307497681061) (lf 130307497681061)) (node (lf 3547567) (lf 8707800060372300988486) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 1135023667215827008) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 936823494652559368) (lf 8523341871) (lf 8523341871)) (node (lf 558507933760782380) (lf 8117288053041151606810) (lf 558507933760782380) (lf 558507933760782380)) (lf 117658348077086)) (node (node (lf 3154485283) (lf 135800423866400) (lf 3154485283) (lf 3154485283)) (node (lf 1826959) (lf 8707709954294892953608) (lf 1826959) (lf 1826959)) (node (lf 2056439) (lf 7674692299359418548256) (lf 2056439) (lf 2056439)) (lf 136352327729216))))) (node (node (node (node (node (lf 286727) (lf 15034024032) (lf 286727) (lf 286727)) (node (lf 58278008946722) (lf 639585917299965960) (lf 58278008946722) (lf 58278008946722)) (node (lf 917585) (lf 891787500392595464) (lf 917585) (lf 917585)) (node (lf 2056403) (lf 846764698258341920) (lf 2056403) (lf 2056403))) (node (node (lf 945853788618670227) (lf 900822190524940316) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132504104607919) (lf 720660606197432346) (lf 132504104607919) (lf 132504104607919)) (node (lf 567506335982895190) (lf 90167335747596) (lf 567506335982895190) (lf 567506335982895190)) (node (lf 139105067180221) (lf 7674692308155511570480) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730843) (lf 7084387488397454164012) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622809) (lf 1153024870713393212) (lf 16711622809) (lf 16711622809)) (node (lf 9003074085041039229092) (lf 8560009904213916385294) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408169) (lf 990900777055387718) (lf 3408169) (lf 3408169))) (node (node (lf 95119098552483) (lf 9371954901322555981888) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 74774172762120) (lf 17114341567) (lf 17114341567)) (node (lf 1135039063399366828) (lf 7674584209669826576410) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 139648580960286))) (node (node (node (lf 2617368583) (lf 139652339056726) (lf 2617368583) (lf 2617368583)) (node (lf 59927477755949) (lf 1153019920025387016) (lf 59927477755949) (lf 59927477755949)) (node (lf 1761367) (lf 9445777875628221857800) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 990879886334459936) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 9298239962830412316700) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 990879885126164512) (lf 1466531) (lf 1466531)) (node (lf 70925010329681) (lf 1062952873400696844) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634616894) (lf 8707800048277673082928) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606352326811) (lf 9372026947921477763116) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026781) (lf 1112516665268830288) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108012517094375590) (lf 8707655914397899292686) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539287) (lf 999913473868283984) (lf 3539287) (lf 3539287))) (node (node (lf 8412526040113556504708) (lf 1117010368754810966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421857) (lf 6493947543058389352456) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856946257) (lf 8560136011600552755226) (lf 62129856946257) (lf 62129856946257)) (lf 105564659515436))) (node (node (node (lf 2684551177) (lf 139654889193596) (lf 2684551177) (lf 2684551177)) (node (lf 1433647) (lf 114357195898892) (lf 1433647) (lf 1433647)) (node (lf 8053850136) (lf 1152999578522468364) (lf 8053850136) (lf 8053850136)) (node (lf 113643749955258445950943288) (lf 8191147092427720228900) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 32437673631771) (lf 8412499016312405999656) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515699) (lf 1044925281490239524) (lf 1515699) (lf 1515699)) (node (lf 123710025212065) (lf 999920069864292364) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808577) (lf 8117459208518689669180) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677910173) (lf 9150593962542034059310) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570810909) (lf 135804450881628) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108608659657) (lf 9445624756539425865742) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539325) (lf 1153042459476738140) (lf 3539325) (lf 3539325))) (node (node (lf 57727112224777) (lf 1026943874570682464) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602264933595545760) (lf 8191075019440519381000) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129454063665) (lf 990876587799576602) (lf 62129454063665) (lf 62129454063665)) (lf 126455514972206))) (node (node (node (lf 2953019405) (lf 900812294920142876) (lf 2953019405) (lf 2953019405)) (node (lf 62125695688749) (lf 738668407637180430) (lf 62125695688749) (lf 62125695688749)) (node (lf 68176164134940) (lf 891800691847462924) (lf 68176164134940) (lf 68176164134940)) (node (lf 139654890217658) (lf 8707800041680603316260) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 6241361947) (lf 1117009267095699496) (lf 6241361947) (lf 6241361947)) (node (lf 3825639449) (lf 999897535378866224) (lf 3825639449) (lf 3825639449)) (node (lf 15504007331) (lf 6493947546356924235790) (lf 15504007331) (lf 15504007331)) (node (lf 141304358904033) (lf 8560289152679581302844) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 303139) (lf 8855301948771138011194) (lf 303139) (lf 303139)) (node (lf 9298023808194401697964) (lf 1153051258992459884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9150666052578913616040) (lf 8707908115977032499214) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 95667980976156)) (node (node (lf 128104447385737) (lf 9372081019704308629600) (lf 128104447385737) (lf 128104447385737)) (node (lf 114362699792520) (lf 7674638242969750470664) (lf 114362699792520) (lf 114362699792520)) (node (lf 1153054011597390000) (lf 738678307201253408) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 14228602938)))) (node (node (node (node (lf 1204357) (lf 16644636792) (lf 1204357) (lf 1204357)) (node (lf 4094042157) (lf 738665109102297096) (lf 4094042157) (lf 4094042157)) (node (lf 15101206729) (lf 8707800026287440527368) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 8560181050895361425440) (lf 1728691) (lf 1728691))) (node (node (lf 3489857554) (lf 963880281889751068) (lf 3489857554) (lf 3489857554)) (node (lf 8855301943827497320616) (lf 806241100657721370) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 17114603743) (lf 936845484885409804) (lf 17114603743) (lf 17114603743)) (node (lf 141304224653501) (lf 8707709976285125509168) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 120958896832669) (lf 9150449846254446313516) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228341787) (lf 1044943977214443590) (lf 4228341787) (lf 4228341787)) (node (lf 1099008067021611172) (lf 6493992582353198022670) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375413) (lf 8707908146763358076998) (lf 3375413) (lf 3375413))) (node (node (lf 99517413531813) (lf 9298276011418640646208) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 6051171642093026263048) (lf 12819226783) (lf 12819226783)) (node (lf 1135039063399366828) (lf 6936768489915630878746) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 105564391079976))) (node (node (node (lf 9597689991) (lf 139653010145376) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 98416625664012) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951430) (lf 693632409685573644) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991351) (lf 999887085589217312) (lf 991351) (lf 991351))) (node (node (lf 2214797321) (lf 9372080982320913285148) (lf 2214797321) (lf 2214797321)) (node (lf 4094074917) (lf 87968312614944) (lf 4094074917) (lf 4094074917)) (node (lf 8657838173) (lf 990900775847247884) (lf 8657838173) (lf 8657838173)) (node (lf 1153061709118619870) (lf 8560280138883256778800) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 122608365609119) (lf 900825490267832366) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860085) (lf 1112518864292118608) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273498665) (lf 7674692289463813898254) (lf 57731273498665) (lf 57731273498665)) (node (lf 3441009) (lf 9445777915210640457808) (lf 3441009) (lf 3441009))) (node (node (lf 11745435815) (lf 1144037464077221984) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 8117261021547782684680) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129856913457) (lf 8117459189826991996954) (lf 62129856913457) (lf 62129856913457)) (lf 125355869110316))) (node (node (node (lf 110511187370117) (lf 6420178589958019465240) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449600047) (lf 135804584968204) (lf 7449600047) (lf 7449600047)) (node (lf 6241869851) (lf 846761396367736844) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284712) (lf 7305757420083579682852) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 405355854314037266) (lf 6862999535715749363752) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 1564851) (lf 90167335870500) (lf 1564851) (lf 1564851)) (node (lf 141302345474257) (lf 1153042459476590604) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889590897) (lf 9445624781828193304636) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 123708011454623) (lf 8855274923874838855732) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472891) (lf 1062977062656868403) (lf 139101174472891) (lf 139101174472891)) (node (lf 132506789404841) (lf 8707800029585975410702) (lf 132506789404841) (lf 132506789404841)) (node (lf 85772107743256) (lf 1153049056546504808) (lf 85772107743256) (lf 85772107743256))) (node (node (lf 89464347826477860678582280) (lf 1135039061720793200) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 9445453616455050592264) (lf 1630279) (lf 1630279)) (node (lf 132507057856721) (lf 9445732849527552720922) (lf 132507057856721) (lf 132507057856721)) (lf 102266661453876))) (node (node (node (lf 3087253519) (lf 9150341751067296202780) (lf 3087253519) (lf 3087253519)) (node (lf 35737416605737) (lf 846754799298174990) (lf 35737416605737) (lf 35737416605737)) (node (lf 138553499295956) (lf 1044923081459761164) (lf 138553499295956) (lf 138553499295956)) (node (lf 70926889492573) (lf 8560280132286187012132) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214830093) (lf 8855473075661373751336) (lf 2214830093) (lf 2214830093)) (node (lf 3825541145) (lf 98418102747184) (lf 3825541145) (lf 3825541145)) (node (lf 7315726437) (lf 8117261024846317568014) (lf 7315726437) (lf 7315726437)) (node (lf 141304224555201) (lf 8707908141265799938108) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15235063971) (lf 9298167921729048674362) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 639585914816921608) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 909419) (lf 9445795893325266255886) (lf 909419) (lf 909419)) (lf 14228357148)) (node (node (lf 128105521160329) (lf 9150666050922397696102) (lf 128105521160329) (lf 128105521160329)) (node (lf 876635) (lf 8707655911099364409352) (lf 876635) (lf 876635)) (node (lf 811059) (lf 7674638256163890004000) (lf 811059) (lf 811059)) (lf 131953878499386)))) (node (node (node (node (lf 1335443) (lf 15302557796) (lf 1335443) (lf 1335443)) (node (lf 3020201997) (lf 936823494652878856) (lf 3020201997) (lf 3020201997)) (node (lf 14430150867) (lf 8560280116893024223240) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 8191291205416773091360) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080579607) (lf 1144024266984898588) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564863656) (lf 1062947928685772826) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1843297) (lf 1062946276330831884) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 8117459201921619902512) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 34636831121423) (lf 963880282963492908) (lf 34636831121423) (lf 34636831121423)) (node (lf 855787295844221082) (lf 108863664537670) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 61029808365639) (lf 8117306060842591354894) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408183) (lf 1153030364848832582) (lf 3408183) (lf 3408183))) (node (node (lf 125905424130181) (lf 125358554284132) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 7674485120582419595272) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 8191147086930162090010) (lf 69826572574767) (lf 69826572574767)) (lf 126455112319016))) (node (node (node (lf 10134610055) (lf 139653278580836) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 98417296834572) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798001593970114710) (lf 846754799297871884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 9445777888822361391136) (lf 2040055) (lf 2040055))) (node (node (lf 88520954929289) (lf 1008922875367522334) (lf 88520954929289) (lf 88520954929289)) (node (lf 846777897163571364) (lf 891811143516471332) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 70925010313249) (lf 108859033698316) (lf 70925010313249) (lf 70925010313249)) (node (lf 1148555360443547838) (lf 8560289146082511536176) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7010483411371519295630) (lf 1008916279371497518) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 1153035862406725683) (lf 35738221977645) (lf 35738221977645)) (node (lf 66528037642341) (lf 8707709957593427836942) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408249) (lf 8560289170271767347292) (lf 3408249) (lf 3408249))) (node (node (lf 15503581351) (lf 1080990367828803686) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 693629116787933192) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084186217) (lf 8191291202118238208026) (lf 70926084186217) (lf 70926084186217)) (lf 139649520484396))) (node (node (node (lf 900803497552822404) (lf 963880281621315608) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855780697969049742) (lf 135805256138764) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1810525) (lf 999883785980035084) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 846766897281597476) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 102265051635858) (lf 9297996775047603634216) (lf 102265051635858) (lf 102265051635858)) (node (lf 1564823) (lf 1112492473865175088) (lf 1564823) (lf 1564823)) (node (lf 1153045214564942032) (lf 1153043558988234764) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889525313) (lf 8707800054874742849596) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 123708011454617) (lf 9298023803242437673012) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021021) (lf 127550731649075) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835899561) (lf 8560280120191559106574) (lf 136904835899561) (lf 136904835899561)) (lf 105563317338136)) (node (node (lf 97318121824393) (lf 9150621006130030886998) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023060679) (lf 7674584199774221926408) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057660081) (lf 6493992592248802672672) (lf 132507057660081) (lf 132507057660081)) (lf 123157382692916))) (node (node (node (lf 95668115988614) (lf 9297933718055750565916) (lf 95668115988614) (lf 95668115988614)) (node (lf 504430099387744296) (lf 990869989521514510) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 138553297895580) (lf 792723697592205324) (lf 138553297895580) (lf 138553297895580)) (node (lf 68726792364093) (lf 8560289139485441769508) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129505521677) (lf 900815594528817196) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 990895278289027123) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076773038304280612) (lf 693632415322816526) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9482770506746634698944) (lf 8117504250012521594950) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 29140078338083) (lf 1117002671636545600) (lf 29140078338083) (lf 29140078338083)) (node (lf 4228341807) (lf 792708304429219848) (lf 4228341807) (lf 4228341807)) (node (lf 504463088763568172) (lf 6936696432321592819738) (lf 504463088763568172) (lf 504463088763568172)) (lf 138548935098396)) (node (node (lf 8560118005452542083208) (lf 9372081028500401651824) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1712271) (lf 8117414143935113560072) (lf 1712271) (lf 1712271)) (node (lf 2007267) (lf 8707655924293503942688) (lf 2007267) (lf 2007267)) (lf 13423345728)))) (node (node (node (node (lf 1105927) (lf 17047388286) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 1062947927477813256) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 8707863076682223829000) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712114389) (lf 9445669802431304302624) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429659287) (lf 1117009266290393116) (lf 14429659287) (lf 14429659287)) (node (lf 417827) (lf 806241101060374560) (lf 417827) (lf 417827)) (node (lf 53332690051105) (lf 936852081955274764) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345000124) (lf 9445624775231123537968) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550765582) (lf 8855446056262632734764) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1126004372998078618) (lf 999913478498795600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108013067185963206) (lf 738668411596603406) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3375425) (lf 990906274613526608) (lf 3375425) (lf 3375425))) (node (node (lf 6641602578041397330052) (lf 139652205445246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862469153) (lf 8707502788712033533960) (lf 70922862469153) (lf 70922862469153)) (node (lf 567515133149790254) (lf 7305757414586021543962) (lf 567515133149790254) (lf 567515133149790254)) (lf 139649252048936))) (node (node (node (lf 21991843241990) (lf 138554572243056) (lf 21991843241990) (lf 21991843241990)) (node (lf 129754184655012) (lf 108863664209932) (lf 129754184655012) (lf 129754184655012)) (node (lf 8120967193) (lf 999877188910170124) (lf 8120967193) (lf 8120967193)) (node (lf 2039929) (lf 6936768495413189017636) (lf 2039929) (lf 2039929))) (node (node (lf 101165808427158) (lf 6420241649148895789096) (lf 101165808427158) (lf 101165808427158)) (node (lf 1098981675319574692) (lf 990890335318802468) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 70925010214945) (lf 1044949469739221004) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023841377) (lf 1044931877956026416) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1318945) (lf 1117002670428586030) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 1044956067815817308) (lf 68723839311917) (lf 68723839311917)) (node (lf 540493534982881380) (lf 8191246159524894654478) (lf 540493534982881380) (lf 540493534982881380)) (node (lf 3375485) (lf 1044956067211837532) (lf 3375485) (lf 3375485))) (node (node (lf 57727112241189) (lf 1135039060915486832) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197695649) (lf 6936696422425988169736) (lf 141300197695649) (lf 141300197695649)) (node (lf 70926084186161) (lf 9445669799132769419290) (lf 70926084186161) (lf 70926084186161)) (lf 13423198254))) (node (node (node (lf 900812294652502148) (lf 1008922874964869144) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 855780697969049742) (lf 12013387788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 68176164135002) (lf 1153006175592333324) (lf 68176164135002) (lf 68176164135002)) (node (lf 8255135803) (lf 8707755005684329529380) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143888236557) (lf 1080973873006903336) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 990888681219186736) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1153045214564843680) (lf 129749754937356) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70926084087873) (lf 8560280145480326545468) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1008911880453079196) (lf 9371954894725486215220) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557073053) (lf 1153057309863182440) (lf 106115557073053) (lf 106115557073053)) (node (lf 9150666052579048063144) (lf 8560289127390813863950) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 136349643374616)) (node (node (lf 97318121808009) (lf 9298240000213807661152) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 8707601867903835865096) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419117745) (lf 8117306070738196004896) (lf 141303419117745) (lf 141303419117745)) (lf 138550545711156))) (node (node (node (lf 1812127763) (lf 6862999529118679597084) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 1112518859862933518) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701855) (lf 990882084149297164) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672121417788) (lf 1044925280886259748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6241624093) (lf 9150368781461153497132) (lf 6241624093) (lf 6241624093)) (node (lf 12953526425) (lf 1062952874139287612) (lf 12953526425) (lf 12953526425)) (node (lf 130307766132901) (lf 7305631307199385174030) (lf 130307766132901) (lf 130307766132901)) (node (lf 3383707) (lf 936857581526843462) (lf 3383707) (lf 3383707))) (node (node (lf 234211372563734562) (lf 1144030866470584384) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 8523341855) (lf 990866690986311688) (lf 8523341855) (lf 8523341855)) (node (lf 139104396091621) (lf 8560009910810986151962) (lf 139104396091621) (lf 139104396091621)) (lf 123155906297886)) (node (node (lf 7181131821) (lf 135802974158899) (lf 7181131821) (lf 7181131821)) (node (lf 122059750949006) (lf 846751504118808584) (lf 122059750949006) (lf 122059750949006)) (node (lf 2023651) (lf 8117414157129253093408) (lf 2023651) (lf 2023651)) (lf 138551351017536))))) (node (node (node (node (node (lf 286739) (lf 15302459492) (lf 286739) (lf 286739)) (node (lf 58278008963106) (lf 806222407751811080) (lf 58278008963106) (lf 58278008963106)) (node (lf 7516979281) (lf 8117504215927661133832) (lf 7516979281) (lf 7516979281)) (node (lf 2056371) (lf 9445579730438756728864) (lf 2056371) (lf 2056371))) (node (node (lf 1946361875) (lf 9150422815860589019164) (lf 1946361875) (lf 1946361875)) (node (lf 132504104607917) (lf 806232304564568090) (lf 132504104607917) (lf 132504104607917)) (node (lf 432397797070389278) (lf 1153011673150554124) (lf 432397797070389278) (lf 432397797070389278)) (node (lf 141304224719085) (lf 8117414165925346115632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719763613) (lf 9297996777246626889772) (lf 121508719763613) (lf 121508719763613)) (node (lf 9150449853405299277976) (lf 1153057306910392380) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1062977070778040484) (lf 8707583856803861233678) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424553) (lf 8707863110767084290118) (lf 3424553) (lf 3424553))) (node (node (lf 125905424130211) (lf 9150666030031676768320) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325103) (lf 1152996279987568648) (lf 12819325103) (lf 12819325103)) (node (lf 131957302001836) (lf 8117306067439661121562) (lf 131957302001836) (lf 131957302001836)) (lf 94569274638376))) (node (node (node (lf 4764852231) (lf 131956428636256) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 78068748238860) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376054855) (lf 1062924286232985608) (lf 6376054855) (lf 6376054855)) (node (lf 16443547861) (lf 9445723845626832846880) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642887) (lf 9372026939125384740892) (lf 14429642887) (lf 14429642887)) (node (lf 1466515) (lf 1044923081459916832) (lf 1466515) (lf 1466515)) (node (lf 53332689952801) (lf 103361475477516) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711701987074490430) (lf 936845486898937904) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88521357582479) (lf 9298276000423524368428) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 1062963868517138483) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 792711607125147662) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 9445732879214366670928) (lf 3440993) (lf 3440993))) (node (node (lf 8412526040113757855876) (lf 1144031966519083094) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744829) (lf 6936669400828223897608) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129856946225) (lf 846761399723458586) (lf 62129856946225) (lf 62129856946225)) (lf 13423181868))) (node (node (node (lf 110511187370119) (lf 6346382606463792283672) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288719375) (lf 135803645329420) (lf 3288719375) (lf 3288719375)) (node (lf 6376104027) (lf 720660604922314764) (lf 6376104027) (lf 6376104027)) (node (lf 141303956283625) (lf 8560081973902582349860) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 50031738740763) (lf 8486285992607378423848) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 1112516662316040228) (lf 1564857) (lf 1564857)) (node (lf 141302345490641) (lf 1044956066809085964) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023743073) (lf 8191246184813662093372) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 123705863954589) (lf 9298239972726016966702) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570745373) (lf 1062971569863491678) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608659625) (lf 8117504219226196017166) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359103) (lf 1044957166723465310) (lf 3359103) (lf 3359103))) (node (node (lf 57727649128457) (lf 1080987070099226720) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933595480224) (lf 8560009900915381501960) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 70926083956785) (lf 9445723842328297963546) (lf 70926083956785) (lf 70926083956785)) (lf 131953073193006))) (node (node (node (lf 1171471) (lf 954855490448588828) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 806234502782550030) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103322218709) (lf 936836688792256524) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 936838889829171236) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 8486529186987256873000) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639541) (lf 1044933531652653104) (lf 8120639541) (lf 8120639541)) (node (lf 126459139874978) (lf 6936669404126758780942) (lf 126459139874978) (lf 126459139874978)) (node (lf 141304358772929) (lf 8707863105269526151228) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 319523) (lf 9298023806540972556346) (lf 319523) (lf 319523)) (node (lf 9298023808194401697948) (lf 1153057310131617900) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7449976939) (lf 1044913186258354190) (lf 7449976939) (lf 7449976939)) (lf 102265050841116)) (node (node (lf 101716705222793) (lf 8855473108646722584676) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044949476249747592) (lf 8117360100739585015816) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1153054011328954544) (lf 9445471644047699640352) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 123157785346106)))) (node (node (node (node (lf 1335429) (lf 16913072252) (lf 1335429) (lf 1335429)) (node (lf 3288702989) (lf 738665113665699848) (lf 3288702989) (lf 3288702989)) (node (lf 132506252353737) (lf 936823496666382344) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056518695862450) (lf 8707755003485306273824) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3489890322) (lf 1008916278163537948) (lf 3489890322) (lf 3489890322)) (node (lf 1080961229026328744) (lf 936847139119169562) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101321375) (lf 990888681219162124) (lf 15101321375) (lf 15101321375)) (node (lf 141304224522429) (lf 846773494351364144) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1302559) (lf 9298023798844391161900) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 1044943973187911750) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 6936714440123032567822) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 1044943972583931974) (lf 3391797) (lf 3391797))) (node (node (lf 95119098552453) (lf 9372062987713613070400) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 6493893499862860808200) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574827) (lf 7305703371390492999706) (lf 69826572574827) (lf 69826572574827)) (lf 13423149096))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 135800021008396) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553951382) (lf 720654007852449804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040503) (lf 9445732852826087604256) (lf 1040503) (lf 1040503))) (node (node (lf 270361) (lf 900822190659158046) (lf 270361) (lf 270361)) (node (lf 7852171301) (lf 806241101328810020) (lf 7852171301) (lf 7852171301)) (node (lf 6510321697) (lf 999907975236206604) (lf 6510321697) (lf 6510321697)) (node (lf 1153061709118619838) (lf 8707854091473201627184) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 87421577519247) (lf 9298023799943902789678) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064438813) (lf 114356591919155) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642343) (lf 8117414147233648443406) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391859) (lf 1062963868651585616) (lf 3391859) (lf 3391859))) (node (node (lf 15503532199) (lf 1035953272043389028) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 8191047997842755108872) (lf 106115557171377) (lf 106115557171377)) (node (lf 70926084202577) (lf 8707755000186771390490) (lf 70926084202577) (lf 70926084202577)) (lf 131952938975276))) (node (node (node (lf 110512261111941) (lf 954857689203441688) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468943) (lf 127550328561676) (lf 7449468943) (lf 7449468943)) (node (lf 6376087635) (lf 891797393312530444) (lf 6376087635) (lf 6376087635)) (node (lf 9445854497302812360888) (lf 7674692301558441803812) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 837756402579759250) (lf 7084360464600666636328) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466535) (lf 98417297440804) (lf 1466535) (lf 1466535)) (node (lf 123709890896033) (lf 1044957166320730124) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889590881) (lf 8117504244514963456060) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 106113677893785) (lf 9297996781644673400884) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399665309) (lf 1062977067421630568) (lf 103916399665309) (lf 103916399665309)) (node (lf 132506789388489) (lf 936826795201265678) (lf 132506789388489) (lf 132506789388489)) (lf 92369177608216)) (node (node (lf 97318121824421) (lf 1144046260975550576) (lf 97318121824421) (lf 97318121824421)) (node (lf 6845808711) (lf 6493992579054663139336) (lf 6845808711) (lf 6845808711)) (node (lf 132507057856689) (lf 9445777885523826507802) (lf 132507057856689) (lf 132507057856689)) (lf 105565196386356))) (node (node (node (lf 25290780827654) (lf 6641602571436743295004) (lf 25290780827654) (lf 25290780827654)) (node (lf 62125695672361) (lf 891811142040076302) (lf 62125695672361) (lf 62125695672361)) (node (lf 123160135106716) (lf 1062937480237678604) (lf 123160135106716) (lf 123160135106716)) (node (lf 70926889492541) (lf 8707854084876131860516) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4093911069) (lf 9150620980841263448104) (lf 4093911069) (lf 4093911069)) (node (lf 8120639529) (lf 1153019922709741616) (lf 8120639529) (lf 8120639529)) (node (lf 59930430971941) (lf 8191048001141289992206) (lf 59930430971941) (lf 59930430971941)) (node (lf 141303956119745) (lf 9445777904215524180028) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1017911383462019235) (lf 9298239979323086733370) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592303) (lf 693629111150673928) (lf 4362592303) (lf 4362592303)) (node (lf 1941613) (lf 1152999578523254798) (lf 1941613) (lf 1941613)) (lf 123155772080156)) (node (node (lf 6789194545579406164104) (lf 9372026979807314968678) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 868442) (lf 792708308590264328) (lf 868442) (lf 868442)) (node (lf 111830139851395718072385586) (lf 8117360113933724549152) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 136351925076026)))) (node (node (node (node (lf 89070240841860) (lf 16107864176) (lf 89070240841860) (lf 89070240841860)) (node (lf 7315234853) (lf 936847137911209992) (lf 7315234853) (lf 7315234853)) (node (lf 14295916691) (lf 8707854069482969071624) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 8560226086891635212320) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 1008922875233304604) (lf 5838675991) (lf 5838675991)) (node (lf 1466419) (lf 84669777731610) (lf 1466419) (lf 1466419)) (node (lf 6510338141) (lf 96764405612556) (lf 6510338141) (lf 6510338141)) (node (lf 139104127525053) (lf 8191246178216592326704) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52229017165839) (lf 1008916279237279788) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004373065261234) (lf 990906273405468723) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 61029808136231) (lf 8191093037137563779086) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522871) (lf 8191345275000580702288) (lf 3522871) (lf 3522871))) (node (node (lf 99517413499013) (lf 126458065911910) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221944865) (lf 8117206978352254140424) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826438291503) (lf 8560081968405024210970) (lf 69826438291503) (lf 69826438291503)) (lf 131952670539816))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (node (lf 130304812916909) (lf 98418102239244) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120967255) (lf 891790796242665484) (lf 8120967255) (lf 8120967255)) (node (lf 2089207) (lf 1062937480372518944) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349897) (lf 9371954882630858309662) (lf 101715631349897) (lf 101715631349897)) (node (lf 9002857885867424759972) (lf 936838887815667748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838161) (lf 1153030364848504844) (lf 8657838161) (lf 8657838161)) (node (lf 2105473) (lf 8707863098672456384560) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843104918) (lf 1026930677881012270) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221977629) (lf 1153035865829670992) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129454227497) (lf 846754802653691918) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424633) (lf 999920070938050652) (lf 3424633) (lf 3424633))) (node (node (lf 15503515783) (lf 1117019164847833190) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728417) (lf 9445426594857286320136) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129722695761) (lf 8560226083593100328986) (lf 62129722695761) (lf 62129722695761)) (lf 98967723868206))) (node (node (node (lf 900812293645844612) (lf 1008916277895102488) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 104465417232550) (lf 129754385448972) (lf 104465417232550) (lf 104465417232550)) (node (lf 53332555816989) (lf 1044919782924828684) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523849851) (lf 7674737337554715590692) (lf 8523849851) (lf 8523849851))) (node (node (lf 102265185853586) (lf 116561655693352) (lf 102265185853586) (lf 102265185853586)) (node (lf 2023615) (lf 891811144321777712) (lf 2023615) (lf 2023615)) (node (lf 1013431976714698912) (lf 1062977062656868364) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70926889394241) (lf 936852083968704572) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 864779649745649816) (lf 116561655791668) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557138605) (lf 127555362209896) (lf 106115557138605) (lf 106115557138605)) (node (lf 128108474212521) (lf 8707854072781503954958) (lf 128108474212521) (lf 128108474212521)) (lf 13423018008)) (node (node (lf 128104984289447) (lf 9372026971011221946454) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503909063) (lf 8117306057544056471560) (lf 15503909063) (lf 15503909063)) (node (lf 141303419314385) (lf 6936714450018637217824) (lf 141303419314385) (lf 141303419314385)) (lf 126455917625396))) (node (node (node (lf 1204243) (lf 900815593455075356) (lf 1204243) (lf 1204243)) (node (lf 504438345926295596) (lf 1044913185855266830) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 1826911) (lf 846766893925957644) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 8707863092075386617892) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384602653) (lf 8264925065921484406828) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 1044938479656304700) (lf 12416622745) (lf 12416622745)) (node (lf 130307766132963) (lf 6051252710184853962766) (lf 130307766132963) (lf 130307766132963)) (node (lf 9482770504547611443392) (lf 8191291226307494019142) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 29140078370853) (lf 1008922877649223744) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 846751500762972168) (lf 4228341791) (lf 4228341791)) (node (lf 558507933760831532) (lf 7305631313796454940698) (lf 558507933760831532) (lf 558507933760831532)) (lf 139648446742556)) (node (node (lf 8560118009301034123400) (lf 135798813253640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1827015) (lf 8191201120230085984264) (lf 1827015) (lf 1827015)) (node (lf 2007251) (lf 792721502729797664) (lf 2007251) (lf 2007251)) (lf 123158187999296)))) (node (node (node (node (lf 1006706695) (lf 123159664394326) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 1112518859460280328) (lf 26941055082509) (lf 26941055082509)) (node (lf 14765695186) (lf 999873891449683976) (lf 14765695186) (lf 14765695186)) (node (lf 16712114357) (lf 8191345248612301635616) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546515) (lf 8855473069064303984668) (lf 10671546515) (lf 10671546515)) (node (lf 417811) (lf 891800691847618592) (lf 417811) (lf 417811)) (node (lf 6510338129) (lf 990895278289027084) (lf 6510338129) (lf 6510338129)) (node (lf 2089087) (lf 8117504237917893689392) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615255) (lf 9150593961442522431532) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 1112511167710609488) (lf 1548349) (lf 1548349)) (node (lf 1108013067185963174) (lf 6936768483318561112078) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440961) (lf 9445723872015111913552) (lf 3440961) (lf 3440961))) (node (node (lf 8412526040113757855906) (lf 1008923977697722454) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268288241696) (lf 639585921259388936) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 7674692296060883664922) (lf 1974385) (lf 1974385)) (lf 95669054717996))) (node (node (node (lf 1610686470) (lf 139654083887216) (lf 1610686470) (lf 1610686470)) (node (lf 129754989985965) (lf 135802974158860) (lf 129754989985965) (lf 129754989985965)) (node (lf 8053850198) (lf 1044913185854963724) (lf 8053850198) (lf 8053850198)) (node (lf 8121131113) (lf 7305703376888051138596) (lf 8121131113) (lf 8121131113))) (node (node (lf 101165338640520) (lf 8486276985408123666472) (lf 101165338640520) (lf 101165338640520)) (node (lf 466995) (lf 1112511164757819428) (lf 466995) (lf 466995)) (node (lf 106390194929471084095471648) (lf 1062963868517138444) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 70927023841345) (lf 1062946276465541168) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 3542063110672340975640) (lf 1008922876441264174) (lf 3542063110672340975640) (lf 3542063110672340975640)) (node (lf 68723839311901) (lf 1112516666074136668) (lf 68723839311901) (lf 68723839311901)) (node (lf 504460889471877160) (lf 8560181040999756775438) (lf 504460889471877160) (lf 504460889471877160)) (node (lf 3391869) (lf 9445777921807710224476) (lf 3391869) (lf 3391869))) (node (node (lf 26940786647049) (lf 1144046260170244208) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197630113) (lf 7305631303900850290696) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129722499121) (lf 8191345245313766752282) (lf 62129722499121) (lf 62129722499121)) (lf 14228504622))) (node (node (node (lf 229389) (lf 1080980469002928152) (lf 229389) (lf 229389)) (node (lf 104465350049934) (lf 7986855948) (lf 104465350049934) (lf 104465350049934)) (node (lf 52782799994908) (lf 738678302235164684) (lf 52782799994908) (lf 52782799994908)) (node (lf 17114833147) (lf 8117504231320823922724) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537319477275) (lf 1117002670025932840) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515577) (lf 990890336124108848) (lf 1515577) (lf 1515577)) (node (lf 7181492323) (lf 1153051255569743884) (lf 7181492323) (lf 7181492323)) (node (lf 4759827490548327645248) (lf 8707854098070271393852) (lf 4759827490548327645248) (lf 4759827490548327645248))) (node (node (lf 1008911880453079192) (lf 8855464075059188760628) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100905971885) (lf 129749754937395) (lf 139100905971885) (lf 139100905971885)) (node (lf 8855486620552901755048) (lf 8707863079980758712334) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 138548666662936)) (node (node (lf 128104984289445) (lf 9372026976508780085344) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 738665113061720072) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153054011597586640) (lf 8191093047033168429088) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 139650057355316))) (node (node (node (lf 10403111059) (lf 7084360458003596869660) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 78072707964942) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451415) (lf 999889283538255884) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792886373586534460) (lf 9445795905419894161444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 6862999537914772619308) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 1112518862949941308) (lf 16711688377) (lf 16711688377)) (node (lf 134705812644005) (lf 7674566188674247294990) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359007) (lf 9445669823322025230406) (lf 3359007) (lf 3359007))) (node (node (lf 450384154677518370) (lf 8855446067257749012544) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 12953575611) (lf 999873890375270408) (lf 12953575611) (lf 12953575611)) (node (lf 132507057823917) (lf 8707583863400931000346) (lf 132507057823917) (lf 132507057823917)) (lf 125354929586206)) (node (node (lf 31888924573730) (lf 135804450734131) (lf 31888924573730) (lf 31888924573730)) (node (lf 1712209) (lf 9445579717244617195528) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8191201133424225517600) (lf 2023635) (lf 2023635)) (lf 139650862661696))))) (node (node (node (node (node (lf 2281848838) (lf 15436677222) (lf 2281848838) (lf 2281848838)) (node (lf 1417261) (lf 639585921863368712) (lf 1417261) (lf 1417261)) (node (lf 7516979281) (lf 8191291192222633558024) (lf 7516979281) (lf 7516979281)) (node (lf 1859795) (lf 7674737335355692335136) (lf 1859795) (lf 1859795))) (node (node (lf 3557007385) (lf 900825489059872796) (lf 3557007385) (lf 3557007385)) (node (lf 132504104607913) (lf 806234503587856410) (lf 132504104607913) (lf 132504104607913)) (node (lf 567506335982895134) (lf 846773490995822604) (lf 567506335982895134) (lf 567506335982895134)) (node (lf 141304224719069) (lf 8191201142220318539824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103364831715482) (lf 8265006130714777223212) (lf 103364831715482) (lf 103364831715482)) (node (lf 1531963) (lf 936857579513495603) (lf 1531963) (lf 1531963)) (node (lf 1099005867797004452) (lf 720654013087088654) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522857) (lf 999907976310145094) (lf 3522857) (lf 3522857))) (node (node (lf 99517413499043) (lf 9298239982621621616704) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 5682236760618164142088) (lf 12819325087) (lf 12819325087)) (node (lf 138554573168812) (lf 8191093043734633545754) (lf 138554573168812) (lf 138554573168812)) (lf 95668786282536))) (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (node (lf 33538124849165) (lf 98415820259340) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839052823) (lf 9445795890026731372552) (lf 5839052823) (lf 5839052823)) (node (lf 16443547829) (lf 8560289137286418513952) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 9298275991627431346204) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 1062947929088426016) (lf 1482805) (lf 1482805)) (node (lf 70925010329633) (lf 1153024867290284044) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358985951) (lf 9445669811227397324848) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 105014166282383) (lf 9372062976718496792620) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 1062963873282097232) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243941) (lf 9445525677347623534606) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 8707908152260916215888) (lf 3514795) (lf 3514795))) (node (node (lf 3154452519) (lf 1117015866312949856) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 7305604282303086018568) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084202601) (lf 9445579727140221845530) (lf 70926084202601) (lf 70926084202601)) (lf 14228488236))) (node (node (node (lf 110512261111943) (lf 954848893110288408) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449485359) (lf 120958292295692) (lf 7449485359) (lf 7449485359)) (node (lf 6241869907) (lf 738675003700232204) (lf 6241869907) (lf 6241869907)) (node (lf 136905641238713) (lf 8707655926492527198244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 405340461017030674) (lf 9150368779262130241576) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 1515687) (lf 1062947929356861476) (lf 1515687) (lf 1515687)) (node (lf 123710025113761) (lf 1062970465587003404) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023743041) (lf 8560181066288524214332) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 106113677910169) (lf 7084387492795500675124) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187765) (lf 122057804071006) (lf 106115557187765) (lf 106115557187765)) (node (lf 136905372803303) (lf 8191291195521168441358) (lf 136905372803303) (lf 136905372803303)) (node (lf 3383707) (lf 1062971565232980062) (lf 3383707) (lf 3383707))) (node (node (lf 89464347826477860678582308) (lf 1117015867118256224) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9445602264933327044768) (lf 8707583853505326350344) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 111225898279995991999184944) (lf 8707863086577828479002) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 136351119769646))) (node (node (node (lf 2013388806) (lf 8486258964412544385052) (lf 2013388806) (lf 2013388806)) (node (lf 62125695688745) (lf 792711603165724686) (lf 62125695688745) (lf 62125695688745)) (node (lf 139103322218653) (lf 990879885126008844) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727731888189) (lf 9445669804630327558180) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 51129237069837) (lf 8855464068462118993960) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543145) (lf 1062947930162167856) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 7305604285601620901902) (lf 1876069) (lf 1876069)) (node (lf 141304224751841) (lf 999902478752006204) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 811043) (lf 1008916280176803898) (lf 811043) (lf 811043)) (node (lf 9298023808194401632412) (lf 140746079191091) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 893035) (lf 9445777878926756741134) (lf 893035) (lf 893035)) (lf 105563585773596)) (node (node (lf 128105521225897) (lf 9150621013826612281444) (lf 128105521225897) (lf 128105521225897)) (node (lf 127556839325832) (lf 8191147077034557440008) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007733) (lf 6936768493214165762080) (lf 1007733) (lf 1007733)) (lf 125356808634426)))) (node (node (node (node (lf 1204359) (lf 17047289982) (lf 1204359) (lf 1204359)) (node (lf 7315267629) (lf 806241099449761800) (lf 7315267629) (lf 7315267629)) (node (lf 131956429430984) (lf 9445669789237164769288) (lf 131956429430984) (lf 131956429430984)) (node (lf 8389599349) (lf 891800694532128800) (lf 8389599349) (lf 8389599349))) (node (node (lf 3489890328) (lf 1080973872201596956) (lf 3489890328) (lf 3489890328)) (node (lf 1080969475564880044) (lf 990876586591281178) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 17114587351) (lf 999895880608120844) (lf 17114587351) (lf 17114587351)) (node (lf 139104664527069) (lf 9445579739234849751088) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022454287) (lf 9371810775139363586092) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559963) (lf 1062958375723958342) (lf 105016045559963) (lf 105016045559963)) (node (lf 61029942616163) (lf 7305649321597894688782) (lf 61029942616163) (lf 61029942616163)) (node (lf 3522869) (lf 9445777909713082318918) (lf 3522869) (lf 3522869))) (node (node (lf 125905692598437) (lf 117661972889686) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 6936615357632695353352) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574823) (lf 7674638252865355120666) (lf 69826572574823) (lf 69826572574823)) (lf 123156577386536))) (node (node (node (lf 11208302727) (lf 131956697071716) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 98417028366348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1108003719927611542) (lf 738668406630367244) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974951) (lf 8707908125872637149216) (lf 974951) (lf 974951))) (node (node (lf 204809) (lf 1080973872335814686) (lf 204809) (lf 204809)) (node (lf 93091568025198314593337380) (lf 846766893926080548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 70925010313297) (lf 1044943972181000204) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099733975230) (lf 990888682427482160) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014032031887) (lf 9371810776238875213870) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 114361222676560) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454243881) (lf 8191201123528620867598) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424627) (lf 9445795929609149972560) (lf 3424627) (lf 3424627))) (node (node (lf 11745419427) (lf 1080989268317175908) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171361) (lf 8559982879317617229832) (lf 106115557171361) (lf 106115557171361)) (node (lf 70926084202545) (lf 9445624763136495632410) (lf 70926084202545) (lf 70926084202545)) (lf 136350985551916))) (node (node (node (lf 110512261243017) (lf 9371783742546483036184) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 127555362160652) (lf 97318524477583) (lf 97318524477583)) (node (lf 8255168603) (lf 936833390257324044) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284664) (lf 8191201135623248773156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86871888846994) (lf 9297969753449839362088) (lf 86871888846994) (lf 86871888846994)) (node (lf 1466519) (lf 846773490995847216) (lf 1466519) (lf 1466519)) (node (lf 141302345474209) (lf 1062971565098647564) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590849) (lf 8191291220809935880252) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123705863938201) (lf 8265006135112823734324) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021045) (lf 1062977063395098728) (lf 139100906021045) (lf 139100906021045)) (node (lf 132506789388457) (lf 9445669792535699652622) (lf 132506789388457) (lf 132506789388457)) (lf 94568200896536)) (node (node (lf 92919941079177) (lf 1144052858045317244) (lf 92919941079177) (lf 92919941079177)) (node (lf 5771943942) (lf 6936714436824497684488) (lf 5771943942) (lf 5771943942)) (node (lf 141303419347153) (lf 1062934181837635610) (lf 141303419347153) (lf 141303419347153)) (lf 13423247412))) (node (node (node (lf 11745222791) (lf 6862963500321660567580) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446957) (lf 936826793187762190) (lf 62126769446957) (lf 62126769446957)) (node (lf 1135030266232471708) (lf 87968312459276) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889361469) (lf 990882085357715492) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6241394717) (lf 9298194933431208296488) (lf 6241394717) (lf 6241394717)) (node (lf 8120639513) (lf 936852088599216188) (lf 8120639513) (lf 8120639513)) (node (lf 7047258149) (lf 8559982882616152113166) (lf 7047258149) (lf 7047258149)) (node (lf 9482770506747171700928) (lf 1062952873535307836) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1351717) (lf 116561655889984) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 720650709317550088) (lf 4362592287) (lf 4362592287)) (node (lf 68726792429613) (lf 6051252716781923729434) (lf 68726792429613) (lf 68726792429613)) (lf 131951865233436)) (node (node (lf 8560118009301034123428) (lf 9298276037806919712880) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712327) (lf 7305757404690416893960) (lf 1712327) (lf 1712327)) (node (lf 2023669) (lf 8191147090228696973344) (lf 2023669) (lf 2023669)) (lf 138550948364346)))) (node (node (node (node (lf 11074084997) (lf 16644735096) (lf 11074084997) (lf 11074084997)) (node (lf 4094009357) (lf 1044933528968298504) (lf 4094009357) (lf 4094009357)) (node (lf 14430134419) (lf 990866692194926600) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 8707800039481580060704) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893331) (lf 1035944472997576732) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 806234503990509600) (lf 434227) (lf 434227)) (node (lf 53332690051153) (lf 1153018270220419084) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131228) (lf 8707755012281399296048) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52228882915343) (lf 1035937877001551916) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029082) (lf 990906279244038224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108608643271) (lf 8560027918612425900046) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359035) (lf 8560280156475442823248) (lf 3359035) (lf 3359035))) (node (node (lf 125906229502117) (lf 131955624050800) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567473) (lf 8190993954647226564616) (lf 70922862567473) (lf 70922862567473)) (node (lf 567515133149790310) (lf 8707655920994969059354) (lf 567515133149790310) (lf 567515133149790310)) (lf 136350717116456))) (node (node (node (lf 7305658333200028598407) (lf 136354877866086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 103366105989132) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272537) (lf 936826793187459084) (lf 6510272537) (lf 6510272537)) (node (lf 2023655) (lf 9445795903220870905888) (lf 2023655) (lf 2023655))) (node (node (lf 828750302635278472) (lf 8855473070163815612446) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675520925874) (lf 936847139790258212) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510223393) (lf 990906273405468684) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841401) (lf 999895881682239536) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8191210140627843072142) (lf 1035937877135769646) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311925) (lf 1153057308252569680) (lf 68723839311925) (lf 68723839311925)) (node (lf 66527500738601) (lf 9445579720543152078862) (lf 66527500738601) (lf 66527500738601)) (node (lf 3449251) (lf 9445732885811436437596) (lf 3449251) (lf 3449251))) (node (node (lf 8486285992611741450374) (lf 1135033563357347942) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 6051252706886319079432) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129722695729) (lf 8707800036183045177370) (lf 62129722695729) (lf 62129722695729)) (lf 102266258800686))) (node (node (node (lf 7379454317793297612932) (lf 1117002668952191000) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96768768655502) (lf 135805524606988) (lf 96768768655502) (lf 96768768655502)) (node (lf 68725718605853) (lf 1062934181702746124) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 8117459195324550135844) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 1026930677478359080) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 936845484885434416) (lf 1368215) (lf 1368215)) (node (lf 1153045214564941984) (lf 127550731649036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926621089889) (lf 9445669817824467091516) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1008894837821505688) (lf 1008922876843917364) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557138589) (lf 135805256188008) (lf 106115557138589) (lf 106115557138589)) (node (lf 136905372803273) (lf 990869990729809934) (lf 136905372803273) (lf 136905372803273)) (lf 123155503644696)) (node (node (lf 128104447402121) (lf 9150621011627589025888) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575462789254) (lf 8191093033839028895752) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141303419314353) (lf 7305649331493499338784) (lf 141303419314353) (lf 141303419314353)) (lf 131953475846196))) (node (node (node (lf 188435) (lf 954858788983521308) (lf 188435) (lf 188435)) (node (lf 504438345926279208) (lf 1044933529370951694) (lf 504438345926279208) (lf 504438345926279208)) (node (lf 69825498701911) (lf 891802890870751244) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419772) (lf 999889284612472868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4093878285) (lf 8412499018511429255212) (lf 4093878285) (lf 4093878285)) (node (lf 16711622837) (lf 1062952873400696883) (lf 16711622837) (lf 16711622837)) (node (lf 128108474425509) (lf 6493974567954688507918) (lf 128108474425509) (lf 128108474425509)) (node (lf 9482761497348356702400) (lf 8560226107782356140102) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 55528357437477) (lf 1080980471687282752) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243487) (lf 891787497707765768) (lf 4228243487) (lf 4228243487)) (node (lf 558506284292014124) (lf 7674566195271317061658) (lf 558506284292014124) (lf 558506284292014124)) (lf 14228373534)) (node (node (lf 8560118009301034107016) (lf 135800021213210) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630351) (lf 8560136001704948105224) (lf 1630351) (lf 1630351)) (node (lf 2007219) (lf 7305757417884556427296) (lf 2007219) (lf 2007219)) (lf 131954281152576)))) (node (node (node (node (lf 4764803079) (lf 131955757547606) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 74774173081608) (lf 59926672416805) (lf 59926672416805)) (node (lf 16376307922) (lf 9445732839631948070920) (lf 16376307922) (lf 16376307922)) (node (lf 16980549861) (lf 8560280130087163756576) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 9150620974244193681436) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 936836688792412192) (lf 1482931) (lf 1482931)) (node (lf 8657838175) (lf 999902477677985804) (lf 8657838175) (lf 8657838175)) (node (lf 70927023726687) (lf 8191291214212866113584) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88521357615247) (lf 9371954890327439704108) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 1044949469739221043) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076843046387410583718) (lf 7674638246268285353998) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522881) (lf 8560289163674697580624) (lf 3522881) (lf 3522881))) (node (node (lf 8412490009117514285188) (lf 1035945575461994582) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 96718788228421268019740704) (lf 9445372551661757775880) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856946281) (lf 8117414153830718210074) (lf 62129856946281) (lf 62129856946281)) (lf 98967589650476))) (node (node (node (lf 2684428294) (lf 138555109113976) (lf 2684428294) (lf 2684428294)) (node (lf 129754989961380) (lf 114354578415628) (lf 129754989961380) (lf 129754989961380)) (node (lf 6443155480) (lf 1062927584632881164) (lf 6443155480) (lf 6443155480)) (node (lf 8658034793) (lf 7674638258362913259556) (lf 8658034793) (lf 8658034793))) (node (node (lf 828750302635278472) (lf 900815594260381736) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417831) (lf 1044925280483172388) (lf 417831) (lf 417831)) (node (lf 123710025212113) (lf 114356591919116) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023808625) (lf 9445795912016963928112) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 432380750814478360) (lf 1080980470479323182) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 33538661785629) (lf 1112518865097424988) (lf 33538661785629) (lf 33538661785629)) (node (lf 540493534982864936) (lf 8707754993589701623822) (lf 540493534982864936) (lf 540493534982864936)) (node (lf 3416479) (lf 1062970465721352284) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128485) (lf 1008923978503028822) (lf 57727649128485) (lf 57727649128485)) (node (lf 7121298999747529801888) (lf 7674566185375712411656) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70926084153425) (lf 8560280126788628873242) (lf 70926084153425) (lf 70926084153425)) (lf 123156980039726))) (node (node (node (lf 360461) (lf 1117009266021957656) (lf 360461) (lf 360461)) (node (lf 1450033) (lf 16576790540) (lf 1450033) (lf 1450033)) (node (lf 558499136593936412) (lf 792721498568917004) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 16980598971) (lf 8191291207615796346916) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378253) (lf 963886879764824104) (lf 1946378253) (lf 1946378253)) (node (lf 4362543157) (lf 990888683031461936) (lf 4362543157) (lf 4362543157)) (node (lf 477437642305986594) (lf 140746079191052) (lf 477437642305986594) (lf 477437642305986594)) (node (lf 141304359002361) (lf 990895279497248828) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1008911880453062808) (lf 9298239976024551850036) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100905971869) (lf 129754385465452) (lf 139100905971869) (lf 139100905971869)) (node (lf 9150634525732254580904) (lf 999877189984567310) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 139648178307096)) (node (node (lf 101716168319113) (lf 9298276029010826690656) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 9445471630853560107016) (lf 128107132035209) (lf 128107132035209)) (node (lf 1153054011597586608) (lf 8560027928508030550048) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 105565599039546))) (node (node (node (lf 14161207443) (lf 900818891990007836) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783081) (lf 98415821045774) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825364451359) (lf 1044925280483049484) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224768237) (lf 1153011673151160356) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 103914654638235) (lf 7084360466799689891884) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 103361475477555) (lf 12416524441) (lf 12416524441)) (node (lf 134706081079461) (lf 8117288046444081840142) (lf 134706081079461) (lf 134706081079461)) (node (lf 3490079) (lf 8560280150977884684358) (lf 3490079) (lf 3490079))) (node (node (lf 450388552724029474) (lf 9150593972437638709312) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 12953575599) (lf 1044909887320064008) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 720660610156855322) (lf 139104127590573) (lf 139104127590573)) (lf 136350046027806)) (node (node (lf 58277203640354) (lf 16576790579) (lf 58277203640354) (lf 58277203640354)) (node (lf 7516979281) (lf 8117459179931387346952) (lf 7516979281) (lf 7516979281)) (node (lf 2023603) (lf 8560136014899087638560) (lf 2023603) (lf 2023603)) (lf 1736904))))))
set_option maxRecDepth 524288 in
private def p27977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19841c48314a0b309247ab5057822e3ecc00080669f771594124859a9eff074c0f282da9e9f00941e748d3848a3d5a3a3c4511d9d1cfe00e873d848a01a2351c2091f31190e314841e83ef18d40fb463188763dfa214c631085118ae31586428c5b18b435146a58c5a1a9239bc5291e9d0abe14b82ae8e430a8446947098e421c22383c7210e0d1cbe39b872e8e631cfc39e47298e7e1ca237ec7470df917b639885ec8e5f1cbc2f645938c663eea1bcc3790b251abe20b86ae84b318d412c4faf86023eba7c1c6331f053dee3198f7a909f18cc4274f818c663e027bec6371ef906b631b81ac8d5718d4355431b85420c6a18cc2a106311ace31a86b28d5b18d435646518c661942326c6330c99192e319864a8d6318d43584083854a020a15bc29f056d147e31b851e91e318dc47845238c6e148a28dc6370a353d3631b8f4c8a3b18dc28e45218c6e14820b6c2a302d910ae31c842a886718e4219442d8c7210b2218c63908613f5e2ff8fd68a0b154c282462f8c5618ba82ac0df00c5414e2b38f76a0a334ac5f8904f815e413600e803ca0971a7c4f85049816a07940284f97849e3e5a823c11f019e056c007807d074e0edc039824f05b5411634f859aa0871094820c3f91d9d3b4e7af8ed2a07f10941e7503d81ae2bc421184251d9e3e9c06f8d9c9f4f048c0ad849101a20e9c7d3503b876e1cb204ac025007a00fc0338069079e02541bb82eb834e0baa81cc03d00ce02a408681568e5b00b43964f5f8436017a396c02f05b50bae01f803d05d63d7a389c0af0079016e0f4805980b2002402d42c1858217b43968712834b078416d419d834a00340ce5037825a0b6a81ac005019140ce0f582daa0630aac046471585821c8438a502f8ac6158427085228c8b191437b502d802e078c0d2502b803e409218bc2a1062d40a6110805ea04f017c66f5025816200f2811c7fd0fea1b043fc50218442018280fc0f701f632da80ec0a90111406e02f8cc09fb719cc7ed5013a026032280cc3091751405e008819e8e4f00440cd46ff8e4e1bfa80ac0b10ea5404e0028202a02308847ee500f895a1172806c0f700c1402e07e8060a01303f402e500785a60efa802c1c50085400e0568088a00301e40644fff835609527fec1c5015e010a18ac2a106293fee18480c89ff311c47fbc0d700c13fd61d582db0c921bda7f9c017016a077c02d4ff1848a1e72469c65f0629233e469831f119d3fbe24c845e9fdb088c1108cb09fd703940304fe9861201e4065442f8c7210ba7f3c05f19693f9625b84089fc712ec2044fe18c421a627efc4b508113f7607880609fb7088c2ba4fd98b8a10227ebc2cd0c1214727eac10502bd3f4e112805e877708c414443ab87560eec16d4fd1854a0a8c00a4fcf895212dc70e4fcd8952330a7e5cfcb1f9a12742548f369f9b3f2c78e84951e493f2e24f84b509563c527e4c0eb00b93f1e02a805305fe02ea7e2c125024e0b6a357c09f08591a8631a83890d5d164e32a862d0d72164c3504fc3853e0bd415b4fc185920b1409c4fbf898611c2327c6330c9d3ef664680df1b21194e31986529ed318cc7b44fbb86063da27dcc09901750c3614c80c306193ede14c830c8e371c6c3a2c7470e893ed631983010c993ece2288117018d3ec603c80c68e3f1c7c39087428e2f1d1c38b42b58c3e0be414f835903220ad27d1c63306023e8a7d7c6330aa619327d6c6331f453d7e0e382c11ebe1c02387c0fb18a11be637c870e9f5718d432e86aa9f530a7c1ac82f10c460ada39ac7370e693e9e33086ac85770a7c15d4fa5853e0bc415b470d8e1a1cca38ec6010d2d1c46319861d05ee1932386c73f0e191abe33086ae8df71bec38882c08e0b1c7439b87049f47185c3264fa18c0a0b6a7cfc62705713e7631a838d0d613e6e14f82b485730a7c15c4f99842608546494c739c8e086c639417782ee071a12cc65d0d59095e12b82d104b13e5e0b481b69f2b104c20f4f9185420c542fc82da85670a7c15948e38542197c18c450b8c72026c209842c8a0b18cc30c8f8086270a8418944e38c663e421e4c63311c506c631b81b109c61472060c5050be6142a05cc0c1059202e21e2c3c9058a0f127c9c6890dee11ac7c8c3010c3619427c7c98313ba1b644f049ef858a0b440f94985930a27bc35e89f09f1b18942804f8b87720ea416d4f8985f207d47c3c2d10781213e17e8652884318cc180865283ef07dc16986b086e70dcc1bc884e883b10742fa84209f0b17c4301841a83ef18d421686030d5506b60d6852083e307c416381f69f030c04328485f9f02217a7c1c3030ca5238e181865091bf238c470843511bd3e0642d8f7f886a21627bec1b309c214727bdc6190c953de610e805e8b6f16dc7bbc4eb0ae53dd60e1803e9ee70fcc12e4f7187160b6a7b7c24900d13db600f803e9ed715ac12381fe9ed3185c3274f6789de05f27b2c011001a3d8e0f480548e5b1cfc3964f618b4a15ca7afc7470e213d761bf825c9eb7090c2ce828c9eb3076c02a4f57804a01a27aac1e300a9245e28889169ea702cc16d4f518c6e06b416d43178712198418b4185830a064c00a49eb85f6053405d48f18366148a476c8f113d614d447648f18a4e14ac4784f4f8a4e26e27a6c1ad0a39274e0f381d505b518be317863113a506360c1818d0029) (ReplayFast.packedGroup 6 0x43d2884c2f501754176107905ca20f007c38950fb8c4e43ea882c17d000600fa830c21f20c141061079040a20706e414651018ace083c2b950ff804a019a87ec425090943ee0cb8f9aa1f3092403550f7848a07f287ac567041e07fa879c56703fd21960698865019d439e0f181a0a1b70b9431550bd849a3d5a85cc2d704a9429603c9002a13b02ac848c089000200f2726c0791c9941fe33083890d591cc63988676a0ef0434035506189e23d862b28f60a067075c819505f88a20fb2820c5670b6d40f62288111090940de20c860c9da303cc02e4ecf805641aa766c01700563d62760c417085d126e24d90b69d0700040444e4d822242f26fcc56b03fd36760979036993700440d0416182c237e464d80eb00ba326a695c21300c52fc61c3831495e302ac05c875495df09340354865870e1c822c5c1c31ed9142e17a80be891302c482641eb8932116a0b9c01d007d05860b0858b0a1505865f884891a560fe476781eb016605840b98c9b03d2078c7418e4d043a0fdc7608431084a08e4489458b97e21224695802b193605cc85c8055002e39342c58e83043a2192244c4890a1705cc85c8ed1193512265f88161091207a40f18e831d9a3932244c4891d822fc40f5816102e602a464d90b915de2bc42858d9d1f4f01e406f80888a1700c476980cf02920484091846d1ea6142c28c83d69da7002c02a458b97e207ac05a8ed302c2162c1598e4d02e643ca244ced317e207ac64d816102e642e401283cf07a210942868ecf1f7e1a242c9848903d2078c7d38e82891315842bd855e83d72fc40b08173193642e45778af100b61224695802b00b207ac0eb8fc500e605540ab837f0782133c768448999362fc40b0817300b63a0c24481e31f4d3b367668c9a89132fc40b0817300b63a0c64d84891f4f3934766c21d1d993b5630e90da9d9b017c64d4489802e091402b80311eae3b020b9c16117e242e476983dd1d8205cc69583f91d9e109424480a9087e124c24a849f1d9a3b5c375c68908e112265f881731a5600ac0b090b91da62bbc57884891daa07ac0eb85590aaa3f14039815502ae0dfc37583c09dab12247418c9b17e205840b98d2b00561d1c726821d21720144432d06120bd1d1e00b90a4891305845f883dd1d8205cc69583f91d9e109464d90b915de2bc4873800b1daa410476687470926133c76b869f09061224228909082e7326c5f8816107ba3b0485c8ed3004a40f474181e902e602d41e783d10a1a41dc7268fa71d9a107407c886520e541de2e684fb0466156c0ce861d056d40f61ee88d31d8105ce7698bf102c243d472683dd1d82009464d90b9079e3e9c76680f920e641dc0b9845d00f242746ce8075019d3e9e0b08bf107ba3b042128ecf0846326c85c8ed315e23efc2618689207a3e9c83f8062a1eb07a400b84fb20d608cc80b50d5884a43a2853c511133d058664d90d51c9a05847bc8e829da33b3420e80f91111058686a8e4d17e2429c05a82b31936058476890f39936017c3e781750f1943565f890a702c23b4c86a8017016a08cc0ed80550022438a878c11700d5429e86a8bf102c201640ed8ed11935410685c904101f2117424990a702ad1bae375858082c30584877c3f707c143b62288fb0a1d7133c2384747a1722bbc578904702ae367408681290e8e3ec2874c5110799439e015805103ca074c7e2807304fe05520b0c16121ab435464d504b8c7e412a83bd0b9092612ac83b815e90cb02a4027808f02ea2192854c123019d3b4672690a902c63b420b0cd2b02c20f82872c07901be3eca871c19b033e13fc15b416199363b540b090511c9943862e886890b0d05861fa8ecf1daa2fc401890b91da6005c11981db049a41ac05490df002a05842b583ed040a114418380d31b39437e009807503360a9c0455083842641ca828c213208715ac8414bf197e241441fb9042a1bb15ac0b1821303fd13960b5851709c9436e17b864ea1b3004c0cf5091821a424286bc2f7056d43568668e82a1a7081c02f50d1841a018a867c56b07d93ec606f8fb0a087410c76050cd841a017a821c01f20860f3a2c5c2330b15432e07c805ca193084c02f50c78d121602768c1b903d205f42778ed0a18b1bdc37a865d0d65430e1c486610d654306270851ca17f17341f050bd88a2031a7d2c01f20d9162e2e681dd09f6162c149819d0d1e3e9285dc6291f8542e685a8c9aa16f111422e4f53816a3d4a847c445211d42d606b805ca16718fc4e350b1804a41b2857c5cd09f61612856c6210d3542ae2558462a153084c72650a7821a047c8508d9ca14b078c02850a389e215da850c07901c6031a84fc4510ace0fb284ec44b088a36740918ecea137043403350998242034c18a8721212f180c84ac5f12127107c2395091819e3672847c49508b942360188014a117109421f5041888a410200dc00703fe006c1218072a11311141f650878e5a0142842c56507d9420e126908182c607fa83fcd9d00f205ce0468173000d3b4e7698c9aa0fb00747b7507b877a057283cc1e9052141de1de8ed6a0eb02cc7bf507381f20182838c44b07d941be2259000a0db14441e8506b802e076c028503b874e40ea834c4251e9d419e00e8066a0bf002c067905ea0cb00741268068a0c700740345061823e417e82a8d9ca0bb159c1228200a0b7)) (q (ReplayFast.packedGroup 6 0x2c0c76b83ef1d9600946538eed20da3bc2702c0171eb1329e653805f17fa3a3c1068ca697fb2ff4581922c97fb329c81c8bfd16063b5c1ef81e900b202a42ec840f09263b2c21f84251dd2131c25f8e0502163b8420e80f31111369e32785f30c32148c2ae4d378606193a582c5110a792c0e8c78e05194e48ec9178d37080610042ce805d00be081c5818eed0b523bc2581d03917fa329c5828b0303d20a341498243207612a406f806b1eae3b846d3810d1d9642841ee8ed2a45f0fe4917523b9d1e43346535239896e46ba91bc24921e148ce288824d126d48b61f78ed6a07340e4653521f8926100281cd2331dae48b47029039099a487c7705039a16a48cc76b9039246b0fcc69b5039803a48b481c8e04a46748bc389801d07f234da918c497080148be8a78ee8a14b0364852522da31e3b5c1f984891a6d393606c8e4ca12302ac0779090a457186c32552298b46100a881c2432205489e00f903ea44b11142305223815e4242910c0870085487e8658ca6a43b1114242521b899a103a90cc5d9081d485e209842aa42b16d42015213843a018a908c2570f75483e1039042a32b051c8ca520d87ea146a386c6130e1a436a5f9c0f901ee2fca38fc6b10d420e0c1b3439d8caa1c7c1ce41778a6a05da33cc6590cf1482e06f80e3198d184630885370e370bb431546a58e361a92904c60f0a7218aa38fc71f0ced184e30982aea40f0bc4902c6231f35480e37482fd1ed148060ed819ea3ff185c32551fd82a60a4a8bdc6bd0c5b19543164f859f0a45ea8fdc695046a0daa81ac20103fa0fac81a51f98d1a11c28fbc2d704b947d6179862703220ae2382c61d23e90b9e1c083c2838f0b9c38281c6a3eb0bdc32851f385ee18747cd51f18ba21a2c2c351ef8e8a1c028f6c6950b0d47ae0b18180a3d316c420451e781d601828f2c61b0791478e20e8810a3c33e0c2108058a1fb111487e51df84e60b9c13a51dd8b3a100a8edc4a908094766029855900a1024e0b18f6a80f701ec04980c6a3af0f240af513d8ad644f28eac2f50565474e2b58598a3a300c402a51cf8c0617c420f51cd884a20728e5c01d015200f28e4cf83101525ce3648972a02f002480b51c79016103441351c589c2146a8e1c63f10154706054849302b946fe12687baa37b00ac0f281d31f8a01ca7eac3b11fa946ee03e811d019d46e60e78169033546de0ed8292a33f15ac8cf51b589fe13e430651b387d20fbc1f351b185ea02f28d7c5c3081146b625a8400a35700747ba51a98cca15c28ccc39b2331469e27d8582a34b274c16d83ad0515468e3458582a34304c406a519f8d3e165a8cec63f1331466e2ec8562a33312e409f519781b601728cac2fb0785464e1fa84da9937002464d51918b62100a5f8c0d317e2033a8c7c4b70801463600981a0a31712942005189993601423e8c2ab0fa1461e19087cca0cf045c83351858372010a8c1c0f72303089c031517f884a263a8bec6950d2614028bdc4650c421a5a8bcc38f0d6145de8bb8d1709d634628bbc4ef09e2358a217c42f07ea10b28bac42d0c6126fe3eb87f7063e1faa46ec339067e0cb44a3486f90de0c8c436831f10e10c8e4378323065223fa46cc9bf11ba14b446c49038466161a47ec21b042e3baa456c117061222b2437c86f11fa0cd4481516585562ab2343c2a1053e4592322c6870c8945ce0b18c74a2e304141b34905a2e22434480831f120945c68b88903065623fa8b8c325066e23f28b7c099027145b604b8014a2d71e4429c882ea2d3007400f8a6ca2cf0414346846ea2cb04141da868d06c938ee00e802516ed268e04f80148033006400a48578c520ae2116c22d045638ea429c8531d16089c723485384420874728452b98fe13c466a436d86da09940d3852a887710ec21c8855086a215a21cc439086e269a21dc99d10a610ec4d15163858619428b0c02500d9457e24e8406a2bb089410f822318e9436e30990daa2b71be43a149c18c2a19da44ec53111391c5e38b873a937f14e429789b492d301e481848af81ee017242fc969111e030c457463190be18c44e08437138d18c63188439137d235e46b915b135e14dc4dc515b8a6a14e44d848d791b6237429988d6a2b3170c20151578016002405351558ce6118a1e8c02507a1454e175805ea2a30ec414750a18202033a84cc44b21410dde84c80ce85d700748318067007e00f41bb809304c20baa8a7c49d080145362b38202a297007c1e75149895210028a0c0e700b914ae1739140839306a429581c8a28f1ac435582c50be2193a8a2c1b30a39147e16b851ea28700547e881af05b545060e587058e0a0e7a89fc0090022068a89ec247040144ee37a86f30c2e3e021cec6bd06e20e7289cc5ef0bfa107a89bc35f1f8544d689a88dd11b214a446b5135a26a14dc29889aca26b26d429589b0a26716f42014fef888a3fba898c5a9080544be1c786b2a25b12bc895c5ad07fd1c0e24b90b689e71c0c27950478202411a394c10108d91c0e3948702a253039c225845ca24f18cc2ad512583ba08cc149512381be017288ec101223944861e784370111447e1de81298252056a88ec12302b5446e0578088a2330ef414951178962100288ac4ed0ae5444e344846aa223058c0be510f8806443600f83d10a5e3db2885c4c108e143d61228f6f0006) (ReplayFast.packedGroup 6 0xa6600c8298853712942034299a1962b6a14ad0cd15ad0756110900a813b006402f820d042e2b3a00ccb5d0032027453540a18c7e110a04ec01916ba027453a80a10ba629ba050c01916ba075204ec01916ba173404e85830d2a02820ead1ed0143432c539409d96ba0a6c14b84e709f62c545314019813a00642e885d30b9a2ae41fb8b590141049631182b68143287c5a98b2d221e2c4204ec30107ee00642e885d30b9a2ae414b80a103aa0a240d6809d024a15ec0c88b6706c61ed43ea859507121f72092c3f707ca04941c380730b120d3c89f412585321f8204ecab90032173418083f703aa0a240dc83a1014207640e685d3052a0b6c0198073013a04940968589153e1a5454741d58032174c2e683b109e5028600c85cd1572174c18083f707ca174414c81d50142139c15f8289035a27bc279813b154a00d403983f9023e1ac415e87f10f6e16543f444f39f922a7a15fcab9003217342e983f70142139c15f8588860300642e885d30b9a090c14c829b245e2d9a15ec31b0cbe1622158c69506cd01be158819c803301bc00c828d051e16142c382b5057a0df439042bd85320a5c3e5401980de3f2400c824304a216147be8aab057a0a4c1de84f306020fe435844f38e42161a1a9c6271f350c0614c8af315fd0af655c80190b0a3df4128824f00de0a6414b8aff057a06443e587d70faa0c542c786610fb90af614c829703e6025c17983150f95025e2f886010a0d01be7e48ab900de0fdc146828f03720ec45048f6d153901be037923d0b0d01be55c8019052a3f242c284e70486093c7be82bd04a20a6414b81b9032207643e5807107ee0e8403782db23da161c0c28a7d012e0d4a15ecaab07620c0414940a1857a075204ec295039a0b6c050809c86030a5c0dc81f3248a0bcc1808abf0fae1f5429687d8813b02740c243a193ea3db44fd42bf85320a5c88a42bd96720af45098b1f03862ad215ecb3914263db458341d5a1922b2a0bbc637224d006600c852504be0af415f85e90bd60a642b68aaf02de13ec0ee8583051a094439087eb0f421e243f384f302ed00667e4801923da27da00ccfc9052a0064146828f00e607541d083b1006627e48d240199f920a5455c82990536090c12782511556006491789fe80330ec4149924713a600cc2c385850d221a0c27a860d02da01fc00c49f7852a27dc146828f07420ec44fc8aa313a645040968a8293fb16b420149f7852a090c1288aab0762049408f829313a627dc8a089fca48f13ec89281dd0b060d640ce4aaf915e43245574a8f951e0172555c299053648bc5554aa5852e2a7c1d8828903e60bcc3e74a9f953e2a948988aaa951f03cc06d8a8ea48b0a6c14b817ea4871a540828fbea48314448cf52078a22169c34f89ec94fb432c5514a6f94de29f255ccb5d1572481c535c8af14d52ae61f98ab895e71fac3f8858f0fd12ae69038ab90b9a17445798b5996b22c62599c0f100b92c66457816095e7481c57f4ab9a40e2ae457983f90b0e1a0434486ab16ce2d645998b1f1632169c91fc69f10792d665ac840296cf2cb45a98b670b7e48fa5acc5a90b5a2d6257fc8af15fd481e5ae92070b9a174c9208a7d14ea29be8988a6ea483481c2e885d30b9a16741fb83f9247e100c5998b190d3e017406b871f07c2203a91fc4031659481e8f68ab9a1962ae2579c58705320a5c0f4923b051a0a4c12892070e421f2a55ccaf321962ae25a0c4d302b52ce614d829722622afc58ac21303012ae65a08ab90b9a174c58a8b3895732d745398b4115722ce41f98b14957307a455c923d234d2bce4578af2a47b0a6414b8293222b0d2c1ac87ca95730a6414b8ab904261e7c14983470f410e7635e839c91bb085c7f5471f9f561c7a191c8dd06453eee11591149ec716947dd4ee984663ba2386c3df1ec50b96172870ca4131b2c904422d844a08b2892c5cd224948ee11990ae9ecb0f7c7b2519587024652309c2e50c2546e600b91b8a2f70dc48bd5167899e459a837c0e320dd481e1ac9206a46b1b9c2c9485785ea215a89bc623226d1abe31c86ae9f5f18647d74a7d853a29f2917c56b040948b62df8402a4031a542c451fd8b9a161258ad131162943de34f884390821ff43678842a0eb0ec4149503b856e067281cc03107b63812101c56b04053ba60f485cd002e13ec0ce819f02d205ac2c1868920720044774503987ba148c76a855a9dd33ba402b4b5d85320a6c14e856b16b93d661f881609e9b04042384ef182924282774c5930ac53b2e34a8eca9daf078c02c4b5d849a0812574c01724012a561ef805b0bb207a48fe840e94b304841d3815a853b296402e80d714b20a7459680f901d603dc5a08aab15fe133402f84710d2a2d722a2c4e10a8a3d3214eced715d23bc45558a5922922d04774829d0536001c00e8a1f13fe0a54200840309261674457805d15fe035c06f83b11faa2a540ad8293013204847bf4ef19f9229625aec21b16b93bb6054808a9daf296476b8f7915953b5e76b915916a53b5e76b8b5d1dd213ec2c2859d0b923f7c5b34ed794b2089476b4ee9840e017c52c4ee1840e018a76bc299053643da769c01f00793b2e0818472880b16a4202449b81de126a747ce8f00a641d402a4e8f805e00b47a98f7f00b10d4e1a5835302a9329e09180ff019d2c0e5818ed7246a))) (q (q (ReplayFast.packedGroup 6 0x3ee2713ce0b20d20fc471352eb8c6e18cc2b052e987660a4a973c29f0546066a972c3b3258147461ed91d089c33da427052e3a1962f02970cf570b220f4296fc4b31bbd4b76040860ca5b7282403152d9875a0a427aac29f1ea94b5e06b80d2a5ab058c8a652d18bae4b42969c103019d4b461d9828aa59f0ecc1475023881212d46b6469d8d3a408c36186c9104d4b3614483bd0bb94b2e1de85d720f14b2600b86330aa22d9c7a952c7823e0352962c0ff02a94b0e862913b1f0217c435952b38b464aca960c1dd0bae0a4a95fc3bd0bb60a3a95ec5a1208916ce35a92b30b663ca295dd0ef1d994a563369294871308c41c443bb87620eea95cd00d17f54ade25183fea56b08c414552b38b3e1684795455f8a12157a958c1dd002e49ea957c03107ad0e4609083909433090c8b04a179432285c16d52ad8152023a955c665254d4aa62b285a10ae14a9e2668470a54b15942cf8570a54703dc76d52a181ee058294fc0f716054a7606f8ce8869f0d3c069529b9c9641a47275299853e0a841b05297898e103a2bcc4f10af14a562d08574a52716845795279876249e237ac6330c6a1bd2948cfd11ea54a3e42b8a62a5174a2c0af528d854e0d8a945c09902b54a262ed9282a50f0cdc3cf528587d22022941c4d1081d4a068068160a4ff0b1c12e527d821a056a93dc3dd23a149e6118829289c3138430f8562a4ef13f4311819c89c3158c2b084e10a1105660868158a4e70c240729034a4e301e471646498c9202f2937c25d24af0b1c05e44df820611c20b3c16709bd3cde25f846a839349bc93981c91c8e1a8c93841c9a4de49cc0e49271040e3f246f98f3717d602bc02e90cb0086037c75681b91b2e49d48ef4f37a4de49cc75183f91e6e3ad40549256a4eb002c86f52739ebe0722220c3f91e4205bc79b80a91e5a0fdc77c842521d20f3c21f84410002127c044808b01ee0b92879c24321e549c602f81c8a4df43340e4526d8aca167c7bb526ba3be363a934c59f1609499e08080d0a4cb056c1a5c37d06961c82930c101143d3bde77b8e15205630222b4c39b027d05ae0b58014889f15a422783eca4a306cc2904fdb820a11ba7aac2f105b52c7e00b8f548393494458f81c9197a322c6278cbf0aca047c107824724c232dc10785a50aca3f6c89e8161060e498e07f80d0a4c3040450f83070401494658f8cbd197e49441fc8cb8a4bf02bc0718088a4bb16942b28fda8b3315942cc4d798b4635e292dc2ab24b303840465257893a10fc21283f71d2d495622580e308b9494e1848764a4a31144842524f8b62457a926c5bd22bd40ce7a9903300a1492e060882ea4933aac74985111d5d491e31c8635092149162778209222144568198f5300b12c7e88a8b1f192548f68a78c8ea45f168c8af51ef8b8a3f7a8efc11f214144568999114a35f189c15b51a5896a334a89bd0bb226e11aa8bdd0bb056e188c237514189260ffa89fc49d10493cde015801707ee3cda14cc017016a0a62893ca4b14923f1288ac3f9229e333a243c5652111072624381c916f2319481590d987ee32a2769c3830d61121e0e48ed3090e463c9148df4a13b16d47bb4ffba2923a4a243ced3231e37ca088c11108a2121a769d1331da53f9607092229da73f947fd83f71c1a1004769843722953f967fd80ab096e3f94389909d235e1714000808b0886010c0de82e4a13b03b484e4ffba31e44cc5e345758aca15d258fd22919292ad6184903483932c7c6458b1f156a0fdc58f8c651952433c58f8ffb197e11d40b780390391433e65c90b989424256212908b815a10fa840cc65214a313a805d04119752ad663c8ab51ff72c7c65e4fcf8aca2a7a7cdc2d321713d8624e908a9e6f014c3a383e09ca7091c3e24e2d88a23fea6efc0ef08c535e62788af296cf0a7c15181a096bb14448e94b59853e0a8c2fb86090a0206825a9c2d7058e02ea547c511151d2c7e58f918f18d9077e0ef81cf05b52ce61218afe965b0c1c1024b1fa266463c62f4b15800640fa588c09905b52c1e28889b295ff159c10a908095e715942b94ad78b86457a567c4a51f9d2b2e2d18fe4951f15ac5474ab9896e31a255ac4f1043e159c55a9100839316942b2820f048e3d842ba859b0b3209cc13a91df22f647bc0e44ab5a222099c8404aaf848e166a555c09900fa033a0e8c567153d06960e881a4954b01f406a4aa384160c2489e4a9f89e2087c2b94a9d82060342547c2470b312a0e01580171fa129f606f80eb14eb03e46bc4a73801643620d1c29f0546068a537c82d105e14b44184a6b84262ada533ce5d0cc23c6a531c3b106d5287e08f80d09427284c07280fd1b85284e6d280e71dbd282607c80f71bf527fe08f8101019e0344007808113f20c54390909493f7084c10b8e5293f30944093807293ef16a42d68f3c93eb125c2578c1e93df0ec41de8bfc93a70edc0f382928fd308d43eec6950b051f6624b84af1c591f5627791108f6f03e470f47b587c201523c4c23523d919860b18df88c03085c5fb45eb8426377a2f4c56b20bd13ce1098e60880f111486743a18b9a469a1c4c1d900dd0e1e22584451b650c0614f82a106d10afe15282a101a5027625284bb1e6d0066869801916ba02748668a668533077c02842958c4a107a04ec3f3013a006414a90cd05320af6201859d23d9) (ReplayFast.packedGroup 6 0x304c1f8841d0ffe0f6c9924d5ba196085c76d8d5b231e387a6add0cb1676304c10383b1236e39aa59dd0cb167600649964b518bfa02145a84d03810a17f40b885d30b3a340a686d09900f2495408691c10111340e2018c09a1963c5a5a8d0cb1aa52d2e11381608bfb2d2c2fe8171010a302402f8b5100ba03ac70a85eb2072389a604c1710bfa02149858b5100ba03ac07b8dfe96a3017c5a888fd1812085c0b083f107de3b8c8348ec6981301745a888fd01ee035c8a78d6b1dc61a248854b5180be17442e9820716a235ac9584b518ba2174c34a810507623efc531930b1e3e1c7c3888f2921ee3caa5a5c08502e217f45a58b4f0ba61e24869805d220603dc5fb4b4fa09e30225a5c05d01ee4c2c8278bf691fb04141d882350d2a0dac3f491f520e917f604285fd1f92340a2fec08502e217f46a485d30f1223f22fec0850bfa23f64578d308bfb02140b88695020a3efc8a78d5a82e302147af8d6302e2432c79c41719ebe05c47938f5f0bfa3f2471745fd9ebe13341f78f0b004a17f477588fd201917f608283b12136056a0b8cf5f02e230842008403092616748c78e2f00be3d7c8658f39169a2d4410388fd20ea04141d881e503a64a2c0ad8f71051d05c65a78b4b265a017a042c1710b9a02140f485fd07be0fbc207805921a634326fdc5cd0b0248d48cd4d0d8b9a0a348fe858709ea48d447885608bfb05c42fe8d0d00be432c6fd8fc91c2137ee8c790cb0b9a4bec27d82171bf6468c8d68e24a5f7432c9824d0d8bfa02140b8805f1dd2343402e80eb25e94bde10b92f69a1b4c2c2008d6b19d7124c5f7c68909c12ca60bc879e8bfb05c4042855580be4c740f485cd040e0a4c1de88af1ad605820fcc081083d05660578850810b05c40ac80852196413c0fc84fb21922f520fcc05f040e47f2042c05f02b205c404285cd040e413c2aa84fb00ba4c4407b81f9262d155610385cd0fd2160c686868f25f905660b8808500be056410385cd2196085c1098d2d1a26077483a931282b31734990815909f6017407b932703f32fbc2668555081d056610385cd0b061a3c97e821702b1021602f8085256202140b882072622432c103805d01ae037c6d88b290bf902160b88ceb040e4bec04290af03f2343610b8d0ca62f03ac07b8bba83f3007402e902501ee4bda042c171010a017410385cd01ae037c07b8ba5262e3432042c05d003a00f4042800703f2418a97ec1dd033a3ea497882b6a5f7432c0b88ceb040e4c2c85792fb25f94c86103931099d733ac990805d264f03ac07b8cf8a64333ac02e80d701be03dc67282070b9a056498bc1dd09f629cc98b53139f9233fa675d0cb040e4c4402e820701ae037c67582131652344a988c5cd23d94bc61458edd858e4c82594c1dd09f60e841a7c19d14e60d3a270d0b508e105c60b88b2900be17640f4820705260f7c02c8393081e124c0548f5f21961384075813e89c317641ef880903d20a34149837f00b20bec54a92eb081e2a9c710872d099612fc70284e11c6e1ac440686b9101d2ca65948f5f1dba3f2470b52b1842e058276ecb291ebe432c9588edd231e3882958cf5f1f9222bc7004edd965201740758f5f01be35f48d684011c6e124c34684de965305c402f8b291dba3d7c7968213217a398c9588ef89dbb081c0f491dd20ea0a4c1de8d6b80ba46b494f4b299ebe2ca468280eb00c63d7c6b58d4b07be17640f4805914f629e4103828d05260bec1bf872d1c0a4bc26b5cf5f1652463c6824b299ebe2ca46a590d315292ca602f8f5f165207a4103907526512ca62ce85d707fe12d46b541719ebe05c45948c279f922f1a594c171209e3d7c592cfc91a0905c60b88b251ebe413c9894b259ebe4c445cd417180be4c9c7af817115ee2c948658f18964b01747af806707622bee86580f71db92bde8658c1480cf035c0334171964a01747af817101ee2fe20b8cf5f01ee2bdc57d801d05d641340b98171010a001a592c05d1ebe2c949954067803a019a592cb2507623d7c827914f01be306c8d68bb1194e130c613808122ce191420f4b259ebe47745948b2518164cb610982eaa657413c60553279ebe4c9c994c2171a654c9e7af8b9b1a96432c6aa8105040e02bc389800101160a9c531868d235a35aa50cc10d14314c9679990691dfd4c8e2c9920302bd4c86162825c93eb27d460884a318314c7e58184bb094637f20bec4e702f90b6616c825ca63b07a42e6823520e91cae8d9840e8b8f1cbc39585c6a63703f47f7c66f1fdd4c5e06780d302424c5a98cc7e9262f1c842c05315848649ca8d1c2352345369e20792eb0996369c817531387de0fc4600906918354c461f783f11a7e489c6ae4bf58cde118a5f7c2070bb20a3412183ef07e205648318bf520d22fba987c2131ca14c361098bb69593084c5644e6b842639aa985c4030b3a1e22984c2131cd9396e1098e5aa60f4c1425782131bc94c161098ddaa6073d7c980c2131bc14bfe1098e62a5fb084c5ea52fb840e173488152f984262f6a97bc2131ba934361098bce82b3084c6864067a09a100403380a90926056297ac2131bb1440e0b9910320c549f6200806b092649f27adc01d02e6100c03481b91eb517f61098e5c883717f420d52f39ebe4bc61098d188fbb17343ee52ef860602ea30cced50c9e18640d052ed875a)) (q (ReplayFast.packedGroup 6 0x2a9c7004aa9a3ce0ee429380491ebe35ac8068e0104622a9e97290ee8773149c1dc82431ebe3782509c213158d17ae5538aa905b5149e7e4852700be012410390af21dd149e024852700be4bdc53e8abb07f20fdc97a85eb142616a42df8e3895770fe402f92f70b9a4bd453e84db15764c1c8f14abb8f124bda293c3f70a4d2a661a992050b0529f611a8a7c950f01c406a43b980920fdc2938a870772081c0158073051a0a2454c8c271d9d2a662ce84031ad12a1e1fb80490a4e0ee410383f7009242fc1464a138bd6084c6f28de31bae49046ee455d846a174496743b987ee01241dc852783d20f821dcc3f700920ee41f0447d855647aa1dcc3f707f211f48f3802b009201cc1fc85cd05220a3411a8d0300a2002c00681b707ee149c16483b905fa136c2ae855b0a46181c2f9841f22e915762bf8ff925b5149e1c08ff709e6018c06f80f71ae513ce0968f9101a506de1c082d7058e06dc09a83c30a86160439086890216034a23ecf5f0a4e13cc8f38e171c6a3834714856b0b5214441f6859708fa43a2293d1e71ebe35ac2eb900d05220ecc70044f3a3ce38ba024cf5f00563b342ae84f307f227e402f82070a4e074c543828104fe0124029800b14264324038815502ba2a642c3846709a61a2c0844a9981ae29ec0828b3a951316a42df8e7e809300ac0249291040e17bc2fd85070b0a2b22543c55d09e6017c293802b07f23b347af8073021a047c54391bd04262a248768abc950f081c2fb86090a0e084c5638a87042e1624558869521322aea293c20707ee00ac4fc8ecd00b22a5c12785210a4e2b147a9821315812a5e0158073028e0a22509d1df023e0574269888701aa17c432f90c31f021bba443c0d5019e03fc18a452795323d4c2fb86090792284a279c55d1d9a221c02f8a9707ee06b41408b0709e6201c40485270a5a2014282880a958b084c5624b07a5ea17ac1098de31bae16a45834a979f922a5a279d18f09e52a662f785fb0c66284a54bc05f040e3b347af930125ea4bdc1098de313fa379453ec5d125d1284e2839134910f15747668f5f00560fdc039805f040e284c53581b903ca074c7e4888694d700ac0398059051a0a2453585d1232929ae015807300b24bb41444a1387f2284c8c78d68942738bc70b8e351c52223624e8404910f081c08685eb25ee4bd41098dd715322a5c6f185111b3a16a46b7853d2132139c900930490eb1a5426f458f860e4b5a2afc5a7233d15767668f5f005607a402c8055001629f41fc89f907ee02d40598875049e17e4359855f263a173418a92eb205e3d4c30585f70c12107c32788f1077a1574149857f0de6124c2678149029e29ac066888907fe266c4ca858f1425157e05984310abe3d4c30585f7161e2d1420f917e90eb29f41fc81e900b200ac09d85251ebe00e403992cb023e051c0a4814120f2173469f8e1501be218c4468887096a0db443a4e159b9e27f46e8488b9116224421a888c94fb00ac0f4805500163b347af8e150486093c6f085cd25d60fdc8178e27040e479c53e4e278526480c2c34a7d8b9a01c403180d701be03dc0678d730f1229f26f0cfc91bc238d498086609c2b07a402c8f5f005601cc68180990b9a175c05d82fb0512081c8f38d6b9c2e38d44fe8e369a7f3cb479085e91b6d2aae0818aaa94d729ac69f455f8c6618dc2f785fb0abd35a610d92fe813b12c404e4d6389663c526aecf2509363c722fcc5f91f4121ce19b88729ab711b47f0847094f7086c53d4d038056340a69fd073162d340e0398291184f02645aec2fb01752d4610b8bba91b723644dc89b30a62236a5a5c76f0ece1b1c3ba4b2581ee037c5d24af79f1a181c20f406780ce017a53dc217261d28765a58e62814312ac05045fd8246131c0ad417183b6405c0ce906b054e4ab2033c08500ce05c42fe805d1ebe03ac981801703b6287470b91d116a128767af91311c6917f602e8171010a3d7c06b80f70bfa28740b083ef1d9242c47774a1d810a019c0b880d701be17f486582071ebe287453d8f1920723c048588f3e94f7076c1dd824307623d5c53d84cd20ee056a53dc1db0776005c5958db71df205fc01891bb053241ac8a180a921bd287604290cb0a4a3d7c0608a1d1cda13bc20e8812943b035c1d881710bfa3d7c97f83ef099a056c08690ff1cb517f61038a1d1ad60ef42fe4a1d876217f6201927d0b3a090c14741719ebe2c94033820725e601740ed8f5f010a035c07b80df1a6633c41d890750776167412181711a9640e469f8b5d1ad105c62048493093a056c0918d5c80cf017404280670bfa28747af904f02e1287602e8f5f01ae413c57b8a1d143603dc06f8bf917620ec40bf91bb03b229ec60584cd02b60eec086824300d529ee7af9131184917f67af8b2500ba3d7c8658d5514f629e4033808501ae03dc06f8d3319e20ec48dd817f03b217f46a584cd077649bc0af41d983b2073416d45fda26235a20bfc121061e499a033c0851ebe05fc0338c27235600748128de082e303ac5e340679ebe019c82785fc80cf01741d88f5f25f246ac0338e63219605c4736417f8a4a2e6c68c917703863dd402e8003244205fa5a8ce0d20d20fc471445fd8bfa2f6a59dce6d211e39d22fed1ab044e2fe20b8c4cd23963f52042c05f16a2340c2fe8171010a356c8658f171676) (ReplayFast.packedGroup 6 0xc4c04841b798d2330c66684b10809026604c849b092e1014635409998ce0264662412f98ca32e424d8cb6825b0aac2738180814731bc664849b19a10246024809107f2028c62e8c7b093631f2051c04907ee0fe425281a70376012404883f909aa0fdc252812d02c6069c0978441014504b602483f707f2069c015812d037601ca096c1e90b9a072c02483f707f2069c20e802b00e2340c146829100b2014411a800b001a042c0db844102f204b4279843105fa18c2220c5e9214a31a2048c091062748ec95d42c18d3e3212048c0490122092e63c804918ba0fdc1fc8c77026b04d463e41c18b5a33620ddc2430cc1069e2208c6e82cf058c51f8cbf148632a465c8cbb0ad641b427787d50a2206ec01381810382059c22783ed055a1984226824b0581024602483f7034e058c1fc809100560f84252812f0626002c03e8fc6862701c412880cf150e040c3908315012e4c6413e8588825f01240158073025e04b42a18312894b1294632454383723d9c5278a531efd0c4e1f0804914d6016405d83031a060b1c2e8857d0a4244d466b829b93fa33620d3c0910b9a1e240f481cb00920c4c1218071034e139c98c858101a22a1c34480d700ea0a6c8018c648537400c14d8c6e862700ac039812d021a07a42e682910f120fe41fb80491a060164028800b001a06dc1708313094b433c654431385c20c4c220ccd1026a32ca189c16306e6080c2c7831286e7292c5248f8b13fa334a189c393094a1a1a170cc6f18ca28c45178f8b053727f463841fd820e06a62df8cde82f331346228c53026b12dc84a410787fe041c14d84bb19a5041e63892b718d1028e62a8c4518b2314c6278099894a1012048c09107ee01241f090810352028c0b1809905a60b1405d805903723d9c06ed0a518d5026602483f9210206a41fb80910146058c1f080990486037411a86950f12480414184e7012e060418d928c81bb06a408381fd034e06e406e91d500b103762778179194231ac06e887e814731546228c59096e101204cc049005601cc09a8099014601640dc81fd0aba108426d843a83fb07f4083831305c2220c18481631ece3282170c1631ece0a5e65080dd18d507f63ea8c54812307a42e681cb009202440d441cb805609440398381052106a662e90a5188d02460248091048617343c481cb03fa19840d4903483fb198462c41cb848617343c4844102c619840fe81a9861232920d3c1630cc206041558ca4812317343c48313020e07a429283f9009200ac01c825f00e6340c148810d026a01641c980910592028c1e186b50d12160423884e70aa2150c24986e50c5e041c1b98a1d02c644440c081cb0352069c43c41cb852e0b840e587010e0e1bec39c830b21b6221250ecc450d0f02b409e437382c644440c083730cc207f41948ca486e70a5c17081a703961c0437d808706e5110662280ed189510ae06f8d9e8773169c822404987e60124877805f040e1a1c1dc8a1d076210ac7af81e905260a24220859d049e2b0453d8ac5805627e4767801725ce3d4a560d1db167d29ee8ed93088d0f01248778a1d07720ec40828687040e4a64215802b13f23d7c0f4829305121674127844114f62b047678b611ea511062208d6895830ee450e83b10d0e081c0f48289049e0a4c2eb859d020a4a64215802b13f23d7c53d8ecf15823d4a53dcac91ea645040af4687809243bc1dc8a1d020a0ec421583f900923d7c1ee8a7b0d0e3c447a3849d084a10fc05480630a4e2aec06f8e1494f728741dc83b100920f7421583f91ebe2c9c5958ef91e4234fc82384251576124c054843e8d0f29ec1dc8a1d076210ac01589f900923d7c08f8abb23be2aac039804b054a1a1c1279033158327f45b24a7b87720fe450e8105076210ac7af8a7b01661a1c82a8e148d0f00ac4fc92cb22ce1a1c2eb868d099e093c89c8ff494f73d7c0af852702aa124c70a810d07fe16b48768f48943b10ac1fc80491ebe287457d8ac114f643ba560cf3f211e3d1a53dc1e91ebe10ac50e8afb00c6081c01583b913f229ec7678441002e4b9c0598a97049e27f48198b65077a4b0253dcf5f0856287457d8a7b00c52876215802b077227e40248f5f143a3b3c00b81db01660fdc1f08ac1040e4b9c54b824f2066085c57e4ac1877227fc2158f5f160e3d7c21583b9143a01241fb83e108822b045628e151fd627f45fe4ac583b63b3c01589f907f24b2c2eb84cf049e4b248624ac19ebe10ac1dc80491d9e0fdc1f0844100560ef40a38ac11c2a4c540394a1d885601247af8a1d158a43ba50eca1d25012b161dc81e9085600ac4fc8f5f1676014405a80b3047e2a5c12785f9062a49846138a7b1589309e5af8b6105b52d166ad91cf08d92cee2158a7b0772002c8ef81e908563d7c5628b07a01a3bba562cf5f047e2b1414482930486175c70a92730cc23942562d00d158327f44f74abd8b7e4ada55dc11f25892aa615581808857012421590ee8aab27f4581442b8aaa0ee2182c02b00e6051c14840a7849e07a401580510016173498e83dd247627e41fc811f150e221c39086030be2161c2c0842b057609ec2a880a7060a17e2293c3bd099e057a1dcc04921de0ee429380491ebe0f745548ef901d6400c000903f07f23c82554d18f07712a9e34f882a87732aa410383b90a4e01247af82171ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c5e382330ad64b8c17d89fd17960c162e8827885f72f142d48511079647144d985d10af62f2c4db85970d761012158cf5f20563e9471790cb080227f470f849317de38ca13fc1b7220e463c0248f5f178e08cc27d90cb1782017c3ee8b50847f199423141b7847e01240db8b71205631720dbcfc9009206da11fc23f056209fc1e5804901720f8c81584b7015a42544fe885516fa2e1442884c108390ac613f8049220e2dba13fd18f0092441c986805e84f31a242c1424b87f236ca0fdc21103f508fe11f902b18ca4bd402f423f809243245bc42038426479a0fdc30900e1079633592a883a721148ea886c836f441c5db41a781f645520bdc6731bbd05e69138cd282db0ec411a82b082cf174c14940c9a3ea0daa05ac53502f5026e04d8430812326ac0fb899c80e3058c101404987e602440ed801700e201240158cbf016a0fdc3da40b580e2012452d8a5f01223b3c01580c913f205e47a94091812201c40248c8280e30fcc05a81671d9e02cc1fb80a903b6005c766802b13f20fe403880490f6a05b40bc92c9034e29145208f52834f168c4fe83ff22be334c24983730bae43120bcc1db1d9e3b340158f97049e1524182416d997a32c47b08cce82cf0244024816707e631e20b3c3f9009231f4038922f190102d61f980b4820f32bc85c8ccc816b024402480b518f23b3400b81db21de49ec1fc84a481230244083804907f233440388cdb00562ce4039811f213e3162083c3f30092024465f8091009203261fc83f7034d02461f980910192012491481071975032604883f900e2012465e80c9199d0246048804902ce05b459c92ca82db13c410a8d79252633020b3c09103d201c40248cbd13fa337496583bd0bae090c0b6829281230fcc0388049012206e41fb81e9016a32f46548cbb09e249a205ac3f9016902461fc8090820f085493640b5809201c41fb80b4819312742028cd48123012404883f7094902d605a8ccf159631a2048c04902de01c4048824301920fdc05a40c995fe333a05ac49d22be168c63690951961029e10a8572812327f4048915f15720ffa048c59d0b460a441468cdd076608fa038c049012201c40538c8314be3b3c0ed8233158a093c54b40a787e6029c03883f900924aec63e8c7f111a31e2053c07101220fe402483f324760fdc63c8c7718fa15ac4fe849d084a321421f905f259602a40538c4680e30fcc0b7802b012227e41fc804900e206e40f281d303d2041c05a8a5f14b6334466b8c5900f246f47a98fc508a209fc0b1815520be3d9c06b81fb019102d6048816f00e202d4083c1e903a6079401589f9023e01cc13c828102ce16142c382a500fa187c16d85fb0a0d02d603881e9009200ac04889f907f202d42b581b7020e05e482f91a507fd06de2e883bd2586124c2678405198a495462a416d840e19820b3c02b13f2047c03980d5110e025c32f858904fa160205accb90bd2313a051ca2d14560b6a038c3f707f2012405183e100b202a40388cbf19a23d84659407187ee00ac04880a307c2016402483f900e2093c0398305152e047c2e8820702ce15ac125407187ee00ac04880a30f6a0f8402c80b3016a002c4fc85f900e2047c443407180920fdc051809107c2016405980b500560fe40b1807100e6090c330856b036e08141f6865302da031422888b1199a18fc669407180920fdc051809107c2016405a83f900e2449c1828a970ba2081c0b3856b20be041a051c02b01220fe4024931d0146093c03992cb021a047c17d8cd118b232942288fe885f715ac1258cb902c207f4627424b820e27f482f8cd2820f27f462d40a38b9a024498e8049020e092c05182e198b23294096c07924b5041e0bb81071472058c09640a38122028c125c02b13f2047c12580b501663d4c2fc82a5110d092e015811f00e6029e053805a8147024498e83f90092028c5248a2b146e07f603c80e11c59028e2e68091014601c47e283b720f1028e048931d07f201240158073048615ac33080a30422417c62541cb802e4b9a0e0c211193106de2e8820714fa0a4c083812f1f1505b662a8c5b0772314a09ac4bb225504be1088a36820f084451c40a38422327a04cc4ef160902461f98049026a076c1258135037201241f983f702da0fe40488207013232fc65d8ca9025e13bc288853d0b3a169c2c3868919810266024816d07f2024410381070b0e02640518cd70d1207f2083c04907f20b8204cc04902da0fe404882070b0e0264344810702f316a40e0413580920fcc1fb83f9094a05e402483f307ee0fe41898c77026a31720bcc04907e60fdc1fc84a5009205b41fc809102f2335c1088ca514fa07f20bcc0490122081c1fb83f307f205b40bc8251049e14840e54099813206da0e5c3e100b2072c170c59d0ba2041a0e5c5870526389c17d88db07860264666417982da024410383f307ee0f84535416d87e6012491d824b0122081c0f485cd051a01c412781cb07f20fcc1fb8049005612940d3820723fa07a42e6828d09ea23c491d816d0b0e389c2b084a5040e0a341218293042215ac0b183ed040a0c1c0bc843105c2110420e84d516ba18c2220d1ed0d12327c64c931f212905e616483c302f2012c8b6417988822b3c028800b22ae03542118179207a112c66143c3a3da1a241e1444198d21114633409187e6) (ReplayFast.packedGroup 6 0x2c1603c925e960302b42214acf959e2bf61f9816095f712a422e4af984ae24e257ad05b09212b3e1fe8af517f22b3c6518067229e0fe40fc4af587fa284c576cca300ce2b2402f4acf9d16072439f8d3295970f6490c4ac9843608347454ac59eae090c9654ac380622c7a542d18f02c107e654281f902c23b8c8988ee6950b2b0c7438a85158a48ec7278213193d2b1602f8c9e950b07e40b08ee5150a168c7734ac383f2058454285b11dcd2a160fc840302c1273e1cd8b0283f3327c0fc90cb1db105ce0e2817283f307e46d09123193d25ee2e9806683f307e45428dfc83f30fbc1f98ec51a5e13340fc497987be1754941497792ee25e44bd86d3139d25e635c86c712f125de4e589770d7a273207ec0fd23011a1e2cf868695831074060852b13252afe0248066957326444c7843513311c7630f871d0a11214e005800f00a908b6116885293e70e2c8b7400d8022003402a498b843a0894736415d86fe0e2c0ae49859086262c4c289f31571262e35f86c70d72262a4f9c6d90d8627ca55cc6bf0d6e261a4f9c6cf13e52ac635b86c1130110b6167860b085914ae2958a9b89d613bc6404a97892a4952545c41d0ffd22065458e6107de396454b8d17110241a47394a9795160fcc7304a93884a125490e4a8b9102453c7394a878d1243aa541c0970b012206541888117b12a0e63f8abf15860fe48a98d16910331fc73d83f11cc221bc8c88e4490fb4b84201487b82464282049c209012521be02480848a8f151c32586530be60b1c28e432390de0c8c440887b064221f2440c333064e22024c6ca83131a25fc36389e0950b3f2464f498d8d8a1b6c4c64a838db21b5c35f898294f732740718c4a94d73f2c4084a5fa0d232aa523c6b70ff528c616b9256945712bc7ec41f982024a9c236862121fe04340fc90a08f6f28ac3db8c6a945703bc0758cc48ad3039481044b3896615a24dbc417013e020a3d5c61b0c9d1e2e3ca878b04d21e1a380cf5f01451a1e28885988b1f028c2b685fb0c0a17dc150829f076228c411881050d2e0d8a0dec30920dd028e38081bd0f56028c14f858f0a921a1a2c7c701037a1eac2c78701037a028c10b805f01451eae05185fb216a04ba343c05f0426085c558458f95ea44c4580412f85420a7c34340a38bf60a8414f80a30b1e04bc343c3b1046a0d82097ca6b0d0e28cc515858f025d1d9611a89b6825f058c27382a1146e04bc18481810f421d942bf83430fdd163e53584e71466058c2fd858f148e041451b812f1551163e06b8a6b0d0e28cc51585fb0b1e0ec4686458f85420a7c51b812f06121e843e5857f0fde0cdc33787df077a2982051c2cd05960b0c16787ab0b1e1a1c051458f94d628cc11a858f146d1a1e2fd88870d0d1eae53585fb14f628cc52f829f0f560a4c1d8812e94bf173452f47ab8f0a2ca43d54a7b94b629ec50081e92262293a53dca6b059a0b0c01c91fd03e529ae14f854914bf293c8988a5a8a9308cc0ee84fb033906f63808549080616740de8a5f0b8a170c5358a4f09f62984863868694d7433452fc70114be100a0dec1bd14bf2bac2fd85f70c1616b48a48aed15ba211634484cf089f107c23541bd889e21142d88acd037a0fdc0b98a7e908b0ff41f1910705860b340f688450f19292e34a8fda947306fc9224a2da2462a2a43cc20d15c915262a4801714be21e2443c101057d21e651a919114b515263808549110e21e452f8a26910f221c5418a68910f28e48668a27149e0fe42e1915f149115263808887149629ac5198a35041209142a48a2c94d7292c52fc94b00bd292e2fd829f046e22144db8a5f219a432c56e48878e02221c51c8a4b14bf28d48ac8a4e949722bc568915915e928e6151829f09f6439a516cf571161221e03282cd05960a7c11c8253110e2ab45688a35042645943cf4887910e3fc2509c04903911c0652a8a2d216a29542fd82a1054a019c50987011525284e52a85fb0542284c5638a3115f203949294a3185420a7c1d8823106c1284e52a816f1426017a516cae714aa23c402f47d38fca1f4c19588288cc30a8414f82350cc128763f087cf063e1fca3c9c52d0a721e4a508c25d051121164228ad493f308d48a849b785420a7c34a810506d1163e150829f0b1d267615082a5258d252e106821315591c0608f80cc821f289c087870091e3083452a48b180be28ea443c20d041628da442c23709f640b243cc02b1fa121b658788d314f12156122824714fd1f363e687df06561fea422ca11037a2aca3eac337064a252a39cc4f1100908ae1158a128e0f08545194701821a0a8415280d514551a1e8a48a468cc31a2c1b146318466072a317c4370801072e0ed81ca8bf7463c517805d0bf3035c06f82bf1509163e15583090f95152615182a52119150e08182be89eb3f2454d44f384362b9a252c7e50fa60c7c3fa444f941e16c4510435f846a077427d83a106be0672160c2c118f911061d6864e878748a40db83f71ebe32a21dcc1ad238a06c40cf4373848607fa13fc66b25bd06de13f8049036e441c5bc431385ea45ea0dbc27f009206dc7e48bbe836f06dc13f83cb00923e9477b42fb842e018a0dbc27f036e012417d923b1ebe302a17dd02b04fe06dc91d8f5f1c2d09fe13f8049220e0ac68c78b6e84ff06dc1e5804904fe0f948c782b10092)) (q (ReplayFast.packedGroup 6 0x5a2313c04506ae0d641a3829f070644240a383a31ea60ed49338297a48e18cc31c829715222d2433c86268e3701141d880ba849f093c3b5470f81c6037c66546798cf21c3c061876d0d9a1dca387c7ef0d9a1f9233cc77b0d9a1e02313c7710fda030c3bf4623991a082463d43bf895612546694313808a0d641aa8588861b39e473b8e69225a397a0cfc3750619011631182f5008a067c16883bf028e054c542831288f711ec1bd862c86630cc433c4623808a067c17a82d1077e053485d876a8beb00ac03945618ee61dd435b8770875714e438d419f833e011485d83ab078a05343b543ab85ea0a7c2b082d5075602ea1c0c73711c9067e17a819f07010c4e06b83128703035c2b08381150a0c4e06880d7062610aa127c24f103111e607b812a88ef36fc31f8dc4852f0a5c23c878308ee1de22f7cb0303f2128c0b0447988f211ec411456185ea26c47aa42b7842e49ca0cac2f5033d061e43386cb0d6e2292041c6cd1145011617a80bd0ac20bd415b85f50106189c0ca91d50096011405d83a711d2061c00a456185ea158405d4563809221bc61e4561950a051c0a680d0833f054c05d416982d2067a215c70f0ac203e421545618e1e29ea285c7af065a1fb213dc1b7177906d663781b718c506567e181950c4e0a1c14282f523aa405c70280bc8367328407c8eda832b47547e1861d036a142c0d989eb032a054c42f41959f8617bc30e829f05ea06cc28581b510d60e9c0ec819510a602f20cac29f150a06d47e185ef0c461874313850b036621ac0a383a71eaa00d40ec83bd081e27ac0668563032a09ec2c180850ac106560b4828d032a00522b1c29f150a3f0c2f786270c3a27ac0da850b036621ac0a380cd074e07641de840f202e08cc2b1486b93d6217e3db87688a1706d454282f5036627ac1898153016e01240ed88530a16033c06d87688ac706cc2b085631eaa00d4042456396b62cf45ab912d1645158662a8cd519ae4acc42f41b383ba158c2b0819703660a3214bc82b103a12043bd40db81b60a5c62a40db81b6368c0788d7a81b7039406d8dfe90d313ec2b148679146229c35f88aa8f27223c441889111261afc33e41b58a4a1c140da46358c6a1e4c433852d10d11e4e29c889c8c6b21ac450852f113d142e1c089b2836b0bd48d781b4870718d41c18f54836b0bd405e82f5056e17bc0da828523aa2ba40b48f55074e02ea0dac79323aa142c14681b5032e45ac4d74793935e142c14181b30f2614e441ac53110691e4e3c9879483670dfc31b81b31ea920de29788369367034c09949af836a3f0c31388308a1747540ed850b23aa064414381b505ea0a7c1d38f5114dd06d68ea82f5036a07344d783a716c226c62f782b6935f06d44d791d48e6f1cdc4da8533136526be0ed850a836b06d488449ad9ebe2b3a387c0f701c21c3a474c2f5053e0adc05e85ef1ea605a457441b5a3aa0e9c27382f5036a0a1447448ed901614dc3c648e9856e17bc7aa816915d202f20dac14d028e0e9c27391d5150a0bd422c86371eaa06cc0b481b5051a065400a80d1056e17d404148e5936226b429689ae88b3239447689e911d2279a127c459102100d601a824f00e52a1617a837d056e17c418a4241893e2a9a095c12b04822f2c740424187ee04ac5ec8be0825704ac0b083f115f904ae8ee8afd1eb22a146f38afd190e04ac2618bfc8257321c0958acf22923a145f791ad160504ae09592151d1104ae5428de7190e04ac1ef816100be2fe4564412b95fa2a146f3812b252e0582095ca851bce2bf4643812b0482452474284c317de200c25a8b0282572a146f38afd190e2b4c56881e31fe62c7c429872d0256017489180d7019e362a120c24116761e9257ecbc51a3a2d945818e8d13fa2bf25e2cb65160607e48d6816120d231ca5b2cb651d020fbc5e24b6583f22d948a7816096cb07e41e58a851bce25e45b2499f8796144421285210136267a5e2c161229e07e2542cbc51a3a0fcc5424bc5978a2a12639c3ef1d0131c62d3863f13e12f161f88bc503f1312e3448b0297fb432c7424bf9a1963a1402e80d7150e2c0c20185ad1d192f668278d1c9797441c5f04bc5822a01ac1268e8c978316748294b659d023a2486a8e8c93cb021465049598c963dec30b85808d4b045487c467b831619ea1cfc6a5073d2406255845c91ff109424f843c8e67038c68647318e621cca475c959063e260226bc6ed09ad23a629788e891cb239447f88e70a5223aa47fc5370a622792472c5390a5a14cc47240bf807202fa33ecb03061237321a2c21520850ce664b83451d4e23fc6cc867d1d62017c200805d092603dc19c8875160523fe8918c96868b0fbc1a283f11d710d1674d83f3068919f68658c96868b41a4693433d882a034a19cc21b1d7d0cd619a8339068a0cfc4a94339866a24341a188fe866b0ce419e8335120119ee17992048bcf19ec2f3867c96c30a7c17982da928f1b7c7d5432f86820cbc4a34b3f88ea3f2a4a6cf9918e50c86190833b0666253259dcacf22ba08b46434b3989e22202564c21715912ac63618ab0965304ec0db45b38b7216ca3eec2350fb91f6625887d88bf303ac2fc466187661982593c5d123450e8611983a085db0bb4904409f813e3b02550c5fb15412c1e0518b2695db1bd47c9403b9d0600ea567cacf15d9) (ReplayFast.packedGroup 6 0x14441ac88bd11de0a141c14699806e0d5c05181470092140c0e28b070b9a3e94590462f8c0a17dc2e985db0d31177e1ab80a3006e2c242e98b0e8bab18142fb82a1053e0d8c1b081050d2d16661fb814686af00dc1ab85d9028e175c2ce8f5f148229841fc92b7149116561f981468afb13ac59c4559a0a22ada2a7d0c9156d051e8ee8147006e174c2a7806714a9153e01b85d906af0d5c294cf5f149d140e50a85d314350d5e0e2859d0aca3dda1a3cd790145096e51b929514c107160e291dd165d07be3808a5a838b00dc2ec82c305960b3c16685d3184e2f045aa40378c5e0fcc0f7803715d60714534862f0b3a096c57285d506722b9c2b2904507e22b8a12dcaeb07de42c456a41c5806e0b34165825b0c5e18142fb82c30b96173c7eb8ae50d5a0ce432681ef0b2900de16682cb04b618bc30285f705860b3c2a785590a4a215401b81c5184e173c356864d0b2a2da20e2c62f07de0d1c82c88b0806f167401b8559038a215493682cd0596096c28183570e2d140e2b685250c1217dc2818acd037e13b446143478c5e153c0e283ef0ab200dc16682cb04b629b442a8a7f0a22231447c81bf14ca1c5c2be868714f107162a785590a4a00dc16682cb04b618bc30285f705860d1c2cc8a79140a173c0e286ad0c9a2a040f788c90a52231c20686c1118116662ac8037059a0b2c12d8599038a07bc3c34599868e153c2ac8525059a0b2c12d862f0c0a17dc1618a21143609242e786ad0c9a288c2cac529081a1efc3e386c10f910d1e2ac85250b3a165439c8a21068e2bca2a7c54f0b2b017c513454f8c5e3f5c2e5850d0b3a153c5af824523a5153e2ce854f049216622acc62f059a0b2c16182cf0ab216542ea8b5514ee41f450b45958ab218bc2ca82cd05960b0c16785cb14ee285c0f790628b2b18bc2ca85590bbe0f643968769143641f45af47698e723d7c5004739a0fa153a396ca0522d21c4a2cac2cb059a096c0f787ba8ab3156439685948c9f17dc161864e8e5b07bc165862f059a096c1ef87ba8b2b2d5404988808ab300dc38b801725ce15f4273859d0ab229fc5798a788ab3017c52d90f514a9152e575851115a907be42a8aeb049a29a201bc62f0a960b3401b83ef0596096c2fb85950b9e3ed40f785590e5a2154294c93711e624ec2be852912691cb616682cb04b62bac534923315a907be1618037059a07bc0fa8017008f011c7e8459585860b3401b81f503de005c30485f7054a16540238501031a068a2cac0370c5e152c16182cd07de07bc165825b0ab216540c7872d15d629a456a8511049a23e2396c18f10aa1e722cac62f006e0fbc2ac859515d649b457345958b2a49b44364595859a0b2c16182cf184e13ac402455995ca29dc4698b0a806f00dc2a7c05f14b500de31783ef0c5e152c2a785590baa172c2ca81e3059a0b2c12d82cf054a00dc3968855031a1e72396c2cd059e00dc1528a69049a06344794595859a0b0c1f782cb0c0a1ab412d82cf0e5a16546138739159916562ca886d09e229944698ab28e5b2bac5568ae709e2165641687c10b2a20ca2a5c54b1fad1c6e12387ba8e2f005c5b3462fa3ba051a1e7c66508e10e0e150829f119a0cac468435985420a7c46782a1053e0c9419b88ca86af139c8804355802e2d621a3c2cd05960b0c16784eb142d0a5e7af8a40849f028c56c4195a13a293a0c4c2a1054a112c8d08a8c828f017c52040c38fb60c7c3f74083896a0ce2025c01d209a18bc1e7404597ca03e45b94015a3620654022835706b211c420e829f05ea01141a383572212051c1d1804b1f3e066438d819507620ed48fa8359002a030c19c824f15c23234396805503122254041854d1d5618fc3b8418981be03446c84015853e0bd4022834706ae44240a383a300963e7c0c481990e36065400a91f511bd005631c872d002a03444db40c3808a0d5438b804500961c6c0ca9109076a0bd47cf819923ea0e8c0a38357068e0d64127829701861daa14bc29f00aa214c017872d019a0e0c14b40c38eee205440b87e30186153406884768e2f09b43d346cd84da3aaa33cc8351071196644888630a72223a041c083114e1b4445040838dae020a311c6b70f3515be2f284fb0bc511be35c88a88837188c10682131c810cc67328213197d012e8d8804506aa012c42b862908de0bd414f831301760e8c20d8f528627005c33c404b85ea02ec022835706b2054c127804a833f083c4a6404b808a0ec4189819f08de012c1078c8c8097011402583550f490c4e0cf846f06260114884815306ae0d641278cc6833f065402283550f4e01141ab8359049e1c6c025846f062601141ab835910061da4406819f028e0cc42b78812866311bc18980eb1c41067e1ab8347063a067c2b780d10e6d067e41887e70efa1b343078659033e1c5c1984737a416370238dc61d008a0bd43b6864e82d30fd41f2404b809601141aa87a68097012c0ca816908de0c4c38d8ead0436323238dc2f50e3505a6022835706b2093a025c2f5017a011488483a3028e054c3b9835506ae0d1c1ac804f00961cdc5398169019a0e0c14b8f548e6f01141aa910902a611bc189835706b21e9c127898b0e6d1dce02282f50edb0ed405d4737998e087c63d446f832a11ba313c20d129911be8d8804506ae0d64237885706aa005c3138679839e))) (q (q (ReplayFast.packedGroup 6 0x369218dc0eb01be0a8c07b831b1b4a453c7af8dc92486373a18dc05f01ee037c07582a3078e035c18d8d8b229e100c6c985a32486365a18dc31b13fa453c7af8b0303f20b34567431b840e0c6c033914f1ebe0fe46e3431b815e461434a83b122e2425c18d838505110f1e12f9191078e1cfc67943c787fa36940e4914f248637221c5c59d08110e0e06f80f9070343346c843758d1617242c1413785920b1409b436386c6243435b890a86c71b0c35e892486c324a448786cf124d0d66254840486af0b4416281f482330dd47db81190dfe1c621aac2330ba20a2a1a3d1df023e003c0394301888a116a165c56505950bf601883dd00ad0bde1068c6c859b13045f742a3854635c4166820d18890b3e00b81e324f50b3602f8c4485470a8c62242bf87661bba151cf5f1afa017406b8a75054635dc6bf89fd0802360424986ea85470a8c15f8d7c8597167c7dd42bf9ebe3112151cd7f07e60fbc6708d75004a0a8c6b7923b20da35ea151cc4507e633848288d7e807702bc047817500750a862978402853f1d843b782710ecd0a5e17e864c850f0e2c58842858c2a0cdc157425b8c3634da115c61d21ad075e30e82f70571029605289a283973e0c1e486170de5068e209842e832b3eac2c34147842201c20a1c20b227904ce0f4927a825f10941f5849d090616348af405580aa00bc016911480ab014c02a81d71ea5013602380b71402013405b80470bee0b0c30582cf07e210b452480bd083e02bc42c842507de28ea05bc0b70bf2017205bc04d008e04cc01b8143010a02dc29284cd0e5502de0a18133016e01342fb860b083e0b0c0238037010a1494328872b025e018c1038525006e0b34165825d1fae0a3c0a88899113614b444b412f8266035c09782bf0855050e1f9804c81e703e422e40b7809a04cc1f98066809b01340518047142a02dc8278a70816f01340518a41009a028c5838133115e05843308b35016e03cc3b28b1702862402079cfc9154102de11a80d7025e0c04550869501e62c5a026c04d07de011c7af8a01009a28ec91383f11491013614b8f5f2452296a023c133059a0b2c02481a3008e097402686310396051c5838207046202dc2fd87012596096a05bc047026601343188297160d013609980b703d206542b68f5f0099065602380a30a9e290205bc1a30266012402380b7014629c42ac8a40816f04cc024856d00ce011c0ca8a40809b068c0238b071482168c01b86090bee0a7c2848a3309e20d1c4ae817511cd011e1158fd70c1217dc14285070266012401b8047016e0e0414340478542013402342a184563f5c30485f7050a141c0998049006e0b0c3288459050f0214527422b826600dc16682cb0bfe0f7c0f4840f07de3dcc115902e850b04cc0248037059a0b2c2ff903903b6051c1ef902f04ba103c115c2910dda193a0d1c22b0146068c5838133148218c42a7424f8a4a02120d1c3f1034506562b381470e0e06520d1c1a303df07bc597422b9ebe296a0f9c445038b03ec22e41a382660fbc0248a7f162641a45a3418981f2423a0a3c1330c62076c1aa41438312111458d4095a42a0252099ca3509ea28d40998add110e28b2099d0cb1469043e1ef9296816f17dc8b14037816e04cc0878ae7006e086c51a410f816e043c0998ae50ada172c1274133806e04cc2b680a30286172c1068a40826700dc0998037041e29520a1c10f016e00dc43c8a4e821f00dc087820d006e081c0a380b7021e252c10b856d0146149416682cb05860a8c150829f15b204ac2e7825515d6068c0fa8a0f03360674004857b06c60c041e3814300e6419453441a3828e15b405180b715b2043c01b82071296167400b83ef25ce068c2a581b909ce14f20a3c10f016e00dc279810f006e04ce11288f0821f043c52a80b7006e083c51a410f821e296c1f783f3147642c4513410f8ada028c52040b7806e051c2e980b7021e085452a410f806e051c2e980b702de08aa05bc1470bb20b0c2fb85db0c9a0b2c30286ad0ba600dc10382cd059e0a8414f810f16c62b1c52a81cb06b2286c1438217159e07141b183610bd61a5c23380b70265043e0a385db0ba618142fb81f30d2e07cc0a385d30bb200dc103828503960d6414081470c5e150c01b82070ba6176c0e2810e826702ac34e875e821f0b3c16180b70596051c01b821b14b6280451780ab07e6289c099810f049a212a0f9c1470ba6176401b820705420a7c0f98359050e0d8c10d835686b318242fb829f0a0206720f9c285006d051e01b814703e615b40518ab7042629020f9c147160e00dc0f98285843628ca0f9c037042a2c1a0e2c3b10ba9051e01b8207053e051c2eb85cd03ba2c1c0ce84e7038a163c7af8a5b14c228dc33692a8828f051c0f9828486af086451b42858a522c1a0f9cb07242a2c1c01b81c5843629020a3c037040e072c2b680a30a062cbc5908fa516120fa459782cd05960fdc538825d237d00de01b81c5028e01241ab80a303e6165458381610b9a08d47eb8b210b320f9448b85de83e700dc1ab80a3028e012428181c50b32177c0f985d90ba63e945a641f38b32177c16686090a4607cc01b83570146051c02481c5160e17341198b2107ca245a0f9c31d006e0d5c05181470092140c0e28609059a0b0c2cc85230bbe1a642ec85d30c5e2d340f98ac70386) (ReplayFast.packedGroup 6 0x2420e81990afe24444aa896f10a20ccc043805d1939036e4cb8991133625bc2d485c30962125c1b8839e807b00240c9857b007902de27c84fb241900f620e88d5132e14e44cc40198f1a123440440098af6064c2a7831b0012236c27c84fb241a0a7c2bd81930a9e0c6c00488db01b6005c27d803c80130c6c06d85430a9e1a2434a8169002e13ec00483f107ea123c05b8c3d16fe012c65740098032002418d80db0a9e005c27d83d5007b4304518843a80330c6c06d854f0d121a540b4801709f602dc2c740098636036c2a1854f0d121a540b484fb0afe15ec004801702de163c00c805d253e0c8c06f803d1a7a2c34175403da296007c21c803c816f017494f8803101e1b04405400981b6150c2a786810d12005c00484fb07ae0fbc31c80b7236a104c23680d7091e01746668cd90a3b127c200448f969e3522191c48f0a3a247c35f891c81bf2dfc5fb808504422fa206dc68909f615ec4ac857b09f613e40c986890a9e036c06f858d08ca1a0419188da891b14e440543238c6e002c27c84fb053e106405b91b4853f0f5428f843081bf48347bd88da81b7119c2a786890d2a05a400584fb0af6037c24684c31ef6033c06d40df88ca119c2a1854f0d121a540b48199032613ec2bf861f0af61564471829f0646037c14b80da81bf0a7c06f8595187a33344568c548b2b0324444429f83f2368c69890e51941037e0a583231b46328406f829e8ab3002c2ac458d88ce153c344869502d2064c00584fb0af60fbc26691c51ef6236c2ac80db91c6036c3c9455988ce1a54432454387e61a2427d8f7b0a9e1a0434a80170326002c30f857b07f20fdc8e280b711b615647ca84650a86222c2c6858f995e3334212858e8b1b032407b80eb23be37fa05bc56d016d156627d8017001615648da8419084616342c7ccaf22962dfa2c6c05d01ae4a8490f846c8ab32c8c5ad89fd16ad153e27d80172365147636286d7124d123e49089230d82246a18dc68909f615ec4ac42598f5a1e14133879c82d30c6c0cc8017032613e427d857f0af605a412c429f85260a7c09542598cba002c12c8fab225e1acc861868b0d121b8406a851d021210ac1918635091e32820b4c3f102d1123e344868b0cba002c89790c301aa10ac02e448b841a41ca18dc31b0332064c27c84fb0afe15ec2a740b78146290486680b68637122c27d8259091e0c6c40142598dbe3eb416282588a9f1974005816f128e3eac89786b321861ad434586890dc2035428e81090856236c448832305ca21fa2a5c1b12182068228ec2d10a39092e17f824a8a8711a4856452f87261674138878a8a53282428480fb18cd148e3128af68a13142407580ef193914265048c608a071be4391435d86ba19ea279cfaf0b0511de30d829686c7032462842798b9209e21b0c5c90cfe16020cfc19f0c4e1a8c640428786c60d82125c1ab050d090611b858282cf08dc9004071842601c2064c0df049603241208b2502ce11dc8668ba288ef13cc23b450193b2276c367897c89eb133c2eb86f689e717343c441678496037c0b38241164a032407582a301ae11dc34a9243175a13cc1d8823506d645c454387110d422ed487b8bb289e72ea45d78ba30b8611dc921915f175911de7af8bb0878f133c8fc43818c36475a120c1670482037c1c090cd1b1d0e0607b81670482058406480eb01be0a8c06b83b11ebe36dc34a924311fa4c7411a85d11b6a298c38f8dbb1daa0f1a120c38101d6037c15180c901ee09021e3c63f108620fc35e87f88483012455f8477010a0f1c1204477a48623f42ce85d1229e3f7c6e5438181be0e0423b8fd3080616c46e7447781be0e047af8d968703032407580df054603dc866812b2486453c6c94241a29e3f7c0fc82cd1605032606f80f9070203e406f80c91b7e10ac1258bab02ce36c402481e90481032606b80df01f203ac151842b02ce36c423b85c30b6a16fc6c88dc11b8a0ec459382350d16032453e447781f2037c0b384031b6109060338a7d235a37120b3c24b01d6037c15180f901ae09042158bab219a364402483b108ee057c279804f00ce08d40b344f3881e4a242ec84f288ef03e412080df219a364407582a304962eac26884c71b7a11dc27a84f3883a13ca27ac42b076217640f4931d20f249e439b824315fe3612279cdc51b7e47848ce44779b8a0f7c1ed847711fe36aa216c425093e1a7c04842419ebe09021e4c62700bd090607580df054603dc06b83c904820fbc2168dad07e241a46e3442d87de133495386950d124c8c6d18d9b1b4a2c0c31f90590b4e04ac2e983f113b2127c0fc4241849603ac06f82a301ae0904592842d1761090626683df12f20fc420785cb254e37446e78dc71f5609021e4c24b01d6037c15184f3079102660df809889e713341f98b8719e20f7c2e5840e87930fbc06f83c907e6339a1e4c0df07920fcc67743c981ee037c07582a307920fcc678924319da435467944598c7e23fa216c695254d0f261f98ce48497413c125431b900210d4405424b8636037c1e4929d085a489c125442d87ee36a21e4c0df079210b41f88fa5244e3722216c3f307de339a1e4c0df219a0fcc0428ce287070c6c06f80f91b620fbc1f88dab244e36f218dc0df01f20c6c1c184030792453c04283f91b790f262d48dc287070c6c1c143c78b52)) (q (ReplayFast.packedGroup 6 0x106421c886e891b22bc6ea442396de31740248c2d08463182242d2e118dd11f61c1843b08f7460c866812a889f22bc095443ba19a374a1c1c38318bd10e68c191311c05108e108904318dd10668c18bba8827452463343838706100a05ac0b508f90f5e8a78bc287ab3dac0018f6e878f045c87f43c38b92431a0f3c1e725b10e7e1089042870b33ac20043838b624334637437198be432c6f64361a19a37b20dad10706aa383c0da904f19f50d561aa8dd71bd2024c707435586aa382c8988e0e86ab0d546318f5f247638321aacc63219a37a20dac35507fa06d41c183fd036e0d841fe81b70436383427d83711c12085c3ee8df687070ff40db91311c150dc61fe90cb03690d861098dd686ab0ff402f81b484f7012413d8bc886a715ac123904485370a6c11c43518b7e3f8a1a1c2ab015a023a194c6bd0d8620fa179c7eb0ede0ca43eb419185e606441a9433b91b63df446b432f905e14dc41c43238192018a18dc42509050a8615083d083a70cdc0e94319876a1bda164c2c9200d0c560da8cbf165232a2188c4fb06c1074e30a81d322b619da174c60f05d21cc4315430b93f608446414301842e04aa175c5a319290b8e1c68f5285bf091c1268d1e85bb04141e342c3846a47c2157c33b065d0a9635d847a853713dc27240878c2e021a14bd2eb205d0a1e09d83c2850b0d4482d41eb858e3e1a0e9c2df0509072e8668338833303c47704181868606020c9c05f0806098c7ab4165819201720a1c5c30b623d2a08ec5650afa15ca08dc28716060cd4438887303a5037648a8913086a2462046d1f50525008e27d84ff149e294c08e8143236a008c666808d198a111420e908f092a035c0718c5501be033c20c810d08461212046c4fb19ae047427c84fb22fa008c666808d18aa037423881050395037606e8cd91c9a31ac26689fd1975037626780dc811b047427d8023199a294c27f814301be21d408180cf021a023466c84cb229e32ea046c9fd19760fcc152402389f604740118c55011a331443a84bf0982335c14d8cba811b13ec1f8819880f7107420c402380460c1c08e84fb214a41bc63592431989008e23a811d063a13ec5288a4d02de064c62a8079214a31ac9218cc520de426422580e306161184044808d00f60b8c30a82af0e161bf437d811b00460594003419389f6294c27f811d0286037c16180d4828708dc5298a4f0d0607ac0a18cc50326333433186a70d52336414b8c55053e31ac3db82c301aa2a94005801300ea022404680ab054e2dfc0ef819a8587335c0868131054b2bbc61e429f81fe048c0684297895649520a1c1eb0d0608dc8f681430cc60a5c66681cb18aa21d408186e30e3d0a5e0a18c6b046e47b42ce86a719b20a5c7f18cba852f1a0c301841f1e6d07ae183831118aa41bc662814301b9072e7268c6a82870414152411d89f6328408e81eb198a03ec0de8c550286416c0e581931999072e09181cb09261324231866f19b1072e1fc8491187a108c1fa8296828713ec65081eb198a050c07d82c3199a0b7433186a719b20a7c0e542dd8cca19fc23183f119b212bc65d42c389f607ac6628193880e335a0a1c4fb14a632840f58cc5037a315406f80fb023a064c65d814301aa048c3818ccc828713ec65081eb198a03ec0c98cbb053e3364183831520b60e141be8cd709f607ac662811d1942101c0a18ccd192213242e8913b06a9064e66b840703250a7e2578bf483d7047427d8a5309fe07ac080829f054b180c3409092853f037c5f842979e9e32ba0f5c1eb0d02180c27d8ca118aa0c2407084ff023a40042288ccd0986113a0f5c4fb1942315418480e100f2047418c81eb07e233341f98fb3187907ae03c900108a2333426181eb07f230f20f5c3f5195e0f84012912112cd047608e84fb1976463c6354199a29232ea0c9c3f1199904761f884fb18d6333405684a109f610fc21283ef195d037e1528081236900f608e8aa48013005c27d857b007a1cac00440db888a07aa05bc5bf06710026004801709f60fa201ec009002e13ec20583e8801315ec0c98009007a036c06f829709f602dc0cc42978d161324373829681bf15ec0c980db007a037c3738018852f042c32c852901da142206fc0df007a124c0048665052e0a7c65b830119710a7e2bd819301b613e427d83ef0a36066214bc0db032613ec2bd90cb0332143406f80db001213e427d851b07de3c5478e855f1e3506664ac88da81bf15ec30f857f09f6064c01e80db10121e342df85c30a72202c373808705260ce206dc03d0926100401e84fb0cca036c06f819903970fc465d4199892603e423140df81b6002427d83f11e2d036e01e84930012005c27d866501be072c06d81991e660fbc9138efe8333124c86580df998a0c04666403d801213ec2bd803d01be06620e5cf171e3e03e491241998332103c65d4199881e30220b4cc091975037e01e8009002e002c27d80df01b64524662805d01ae1edc854838281bf037c6628f3300ba03dc76d84010d16128c79e40dfa19648c466640db9826432c5bf40878dd20a5a01ec009033213ec2bf861f0af6107401e86330ca2256490182c905861a2c33f91b5010e036c0b0891112aa0ccc4b740db80160fc41f784310831021e2bd81690012107401e92030c3e13ec32882dd12b21ad40e5868b01b6) (ReplayFast.packedGroup 6 0x3af22eac023090a01742dcc54308f1163e8658eae8a8743340114509804614248668eba8a1345248ac8eae84831a5412044f7a0d2333213cc6b509b5008e8c78022809716fc66e4023879606d4011827919b613dc28485430b1e012c5c1458f880616e430d4543a20e1852284c02304f20bac66d44f7804609e466d921519ad09e601184f704f248a42ea8c3e84f348a4024827889ef008c27b82eb85d6100a27bd191192509e68838b8083ef4b341464023804607dc6208279032613dc189904f170513de01181f709ee310213cc19319ae165413c8233080616fc8708cde84f3335c8ac8c94804707dc0c9802309f6150c284823304f221f44fe8c428a1307dc284454383ee42f42c74509a17a4644618447d896a332a011c1f700463e940258c3c8047064c1fe83cb2262008c5bf801708fa08cc0ed854288fb44c461e8435a0b2324213dc00b231907de88383cb036a064c21a802304f611f41fc804903ee0f0c2848cd30c3b27f466845098a12325466f858b8b8a457a284c50922bd125e2b58aae83ef11f402483f904f60ff41e58cd7192233342d881f684f709ec1fc85ea88fb064c5bf8b83247646445b9427b88fa48c4024827b22bd11f60c98b7f17062dec91d849723d22dca21ac62b0092189a0c9c47d0326187464141938326162c21a462ba2622e0a21ac62b032614941fe83cb07c23d3c2008435086e202c3aa91e50ffd18ae23e81930c56100c2d486148c5711f40c986278806187e2d485c31929185630a8b828c1716a466d447d88fa443c0c9447da196182c8a7847d032642c48648e6f2246064c85890c91cee0f2c6c483550c13490c04fc101013d11f60c986092192485423e460b8c124324305861da262064a305cbdd0092346a304d0c90326182485891591c91182686486091a16453c1fc8e428c1345640c94605899e21d223ec3fd08fa2f6a2fbc07924b10cfe2d185ad19b9064e8838192850b1afc40741bba44e30ea0c9c33f0376320c0dd888103260cfc5b883cb06aa17dc640931d229e31f430285cd09860a143048c84850b31d42e68689150e0ef420d86450de6040414282bb188e0c243e587df066e1fba2fbc1bb067e48a464141bb87960cfc1aa81930376453c6668b7f0092158c2fb860b19aa490c4f2839f19ad182e9148cd683770cfc0dd85f907f22dac43e8b828b3345245bd41bb87960cfc1aa81930c3a182c8a481bb0b32331c98e8c9d073e33222ccd1ad0c3a175443e85988bab100c9708cda8377012461f85d500924c7461985cd0b1e130c10881bb0c12310a0ddc1bb2595182e8a791ad0c1518769148615080616e4914861b9eae090c9658cde8c2b0124620460b809230ec5628cd28c1312d42d68824867f182481581931ebe432402f820700ba035c201859d1102021443783fd079606d44e99149229e0f8c20091ad0926182c19f82171cd227bc094433f840e035c2428a8715322c0c19f87ce8c1739d488f8e7c8c134324440819310de3d7c5ed85cd07fa0f2c5ee914907c62f5440484390b5a1a245ef45ff8b5a3d122efcd670b5a359220dc5cd077a1a24267827922320f2628286f68327064c1e4841b1862100c9708c948837064c1e483f924790f2620d81930792177c8a48e408bbf1214227441b8792064c7af8e4687930f240c985df2292106a2fdd1491a41177e21c8695230604aa0c9c1930bbe17fc2fd4605a29231ea2ffc88107960d5464185b120b230bc1fc8c7d0bfe48c463d45ff93fa32142e484cf227d17ee2ef8193226632022fcd14f16f9177e201919122660f2c0c983550bbe336a2fbd1491989177e2ef85948bd7452466145df8b8a16622eacc4107f216f68a78cd08b6b453c61d459999be2a1c06b8101020a31644b48ca48b2b4524664458fa29230e20c9d1490326106e20d805e8327064c7bc913307fa017c11084030b8a163c21c86951895163e0e48d1883ef109424e858f19b2179434f881f03ee20f22c7c4cf0d12207490b846a8b1b27f419c409f90f6130c09180d1013e2bd22bdc1c91aa9157e0e48d228ab3007c1e590250369153e2eb91188a87405c3da4537837a1ccc1de83b1160514a68a4914f1d51147e2e28c288a1b07245c645098b5a16c419c44f791a63252272c23706e913068348c7c896342e461d42f785ee0ce41cc812a85d716f4175448fa5de0a5a246cb9b036e3092209d21723990d568c781b485ef0e544e7427b991a16c466441b584f6383c89882f704f606d45de886f18c50bde13d8354857b08c4974427b84f63d7c13d922918dd0a8e12e82d7002a46e213dc1b507fa0af417b848d057a0a8c242827a87071f64712427b857a0bdc13d886f080616a41c142f7857a0bdc15182bd0826121634a84398802124c2704419846e469a209d0cb06c10af61518c6d036a2dbc15e8049185a121420142bd8832317411b82bd082501fe03f91b4883331bc0498c5e85470a8c21c8418891b2f1c23eca1300cd10e613d886f00ba100c2d480f71c0509ee0da83fd04f62f245c48423a162021217bcdf305ee017a20cd0cd089d0e0e8658e22854710640da8b6f18da0e0c6378049185a00941518ee920da31aa151c049185a076c1198c610216319c0de82a3216231ac01183a114e62192189c1db009208cc2e684fb224a0a341898f5c883311f40da8423091a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54843470b87c214d2195c3970655105e10582171911029620b80a48d7b3bf47878f0915ae0ce2066c0cd08551ade40687cf101e1fcc32a86bd03a510ce4078433156225ca219c9ab13521adc4d340a5814a10ca383c085195d1c068668a408dff13ec2c0469d8bde1a72377c49f096a3a7a35dc23723d912ee49686bb125d027604e84bb0dde358c70946fd8df20ce236cc0b3002a46e47a9462b8c561bf436986d9107d1bf63fc86cb0ff51bee388842103391be63d482630f7d1bbe25384991c2112ee25d87d909463872375c7111f6a0672368c11f019d0966368825884c31e2c12c826104da1f1236fc7050ddd0d8e38783632196316a368c6d10f2a09843e2461b8dbe186a373c839107a1adc41d46e393ba276c35e897c8dc31fd441286c710551b7e36b883d0d7620ea36bc6d70d8a210229cc825104e14e43c746d184da098c3c3461b8c3620a204ec09d1aba386a366c309189d0e0e1c1865884d705840958b030d4617147d787f70f5a09ac3ca469982c204ac58185ef0b8a1a644ec86b713b90cbe19786a98d521b6436388408d5b407c0b046a990721b0c41e46a78cee1e8c94387b08d4705840958b030b8a18ae41d88390d9e1fda190c32116050cce199862a8bab0fa43ff431f863e0cae4b189510656261a0d9c1b30baa03ec662469d82c23f64095455d895e128c2ae8f3284ef09dc09545018a021a744ef86d913011a7636986d10d9625fa34cc161025617bc2e289da8d2f1ae436889828cff017c66c432990860ca452387f88cf721043bf84811041188e3cc86230f2d19e610b8c8a8cef0ce41058b028cc736ec78e91291981198647688048a6b203440586b7101d0cce1998327230d0cce3e583330fbd0c9619288eb12d50c96192833706562582192c949064a253a197c7f70ff21afc3fe419383260cbc29c85351061168e2d18cba863f1f544af831f12d9030e3e680c3064a0cdc3e5465d87d2236a32cccc121963c72327c085197518de4c68f8f13b21b0c4be432181ee03ec66542af864224141578953064e25921c1c05d070518d631c86370c6918e60428cd88c6f03dc1c1ccd32462332a190c393064224121a0c3e90f4a1f3c1a08327101a1c843f0409d813a0e0a318cf9f06d50bc61b4836705e23e7a317c0e11b1d18ae3cf87a1063e1e8a036c0cb000201b2313d0cd1799186e41286cb104d18560738d928c0332ec31f8cc081fb03f40b045fba31e30b2282c0f123010b9e53e85050ddd04de09b82e68b87453c74a45b980be32220e0c1c118ee085c72541c1842607022d1cf171e564c6c78f457ba1922202113c22700bd147e07c851e8abf134c20e8a6a8abb02dc2014227844e157205bc5c3016d15769168b028ab303ec8474543a3de32d2299ccaf22b2322206fc0df06ed147e24c90b6856f322c15b8d8e816b058c10882ab01690dde080837680df08dc037448d96d62c94031416782ce040424685808a1b03ec7f7450980ca093a259cf5300b501860b080e52562018215dc2bb0c521a3c239448d8d1e1a0496e88648873081c1108438890b352431f8d4e88f3460c0b04439a3da0582218c0a508610dd68348cb8869f02b407784b2854319e429c883683271e543c885330f2d00fe8c58c1a80470834180401fa20e0dd4011803f00ca007c0338403032646442d18bea832730948998bec807f008c1ba83fd003e00fc7af848d184a44c4610805f00463d7c0c981dd042e2b3c04ad1dd24f100fe1fe850d0a11007e00f83750046064c242803f012a017c91d8600812b008c21c868906ea100c2d485bf185100fe011801f090a00fc09580f70c2900fe01184390d120dd420191910a3d007e01f85432292234c0118065003e019c0c9816f15be3ab456d8094803f0194011801f010a0a847b6401f8046100c00f81930ab201741a784788ab3017c1368f6c869f167402e80d7046e160c7b681b900be0d3c1368fbc8a8700fc012806506ea008c8a48543010a41b460b454380460dd4125d0cd17c900fe01f802303263d7c8a48543080616741258559221e3ce402f81dd040e3cfc88c89fd1e81092e01f85432292064c119825f0046185406b84030b3a0ff40268375079640ac0da923b07ca1e9420084930abe2cf479d821713ee3b6c1de91190aba056c125815e8abf167489885bf1e862d0c1de91190aab056c0af824b051d150e8a4803f03260dd40118f5f182a48ec6099131182d00fe30a803f0b72008a286d1330a1914260e48b9a807f00fc2b683fd039244cc2fd403f8c2a035c051802303260ff41e591490af608dc28484030b3a007c2c1868b007e150c6908ae101d603240da834f2376287c18781a4807f00fc19c85bf1d5500fe8ac85c51e79007e00f8023032613ec886805f0d9a00fa284c37500464334022437586ea3d7c011437580460dd455f83750a120ff42aa887d0abd15568c8850886eb0dd428486150796008c07581b501ae2a1c07b84850aa90dd61e5819306ea08cc30a861b00450dd630a8509004603dc07c91310a12064c31384fb232204ac11b83750b19189e8c88eaa8a13008c284804900ce18540c9823300460f2c30dc0eb036a064c0ed8023080621bc2ce85bf20ea446494f461580ba008a2eac0f92545142630a80230326142427d805f040e100c2ce85848a1314242ea86158a86) (ReplayFast.packedGroup 6 0x13ec2bf8faf1f5a1c44135403d816e062c65d90cd1d41006600a80190d2a002412b803d067219dc1e0403d802a006434a80091f5600f47d4834b24061b04233814b0b22499c028869d05e617142d780e480a304ac31782f30b5a032464a403d80f600f400a80190d2a002412b8fab065e08ac043805103c23da2043c0151f5600241978633040e13ec00c869502560df414d816711c626fc21586e108ce3da47e0873080f700f427d801500321a540048fab032e3ea41a587370d82119c03d816103f2162c095407b8b22142c17986bf0f660cb43f8403d802a006434a800904ae3eac01e857f00f60ce41b68b03028603340438fa906963e243f582f30326040433e40cd80a20d741ab8721137d01ee7d580cd00f500f634a803d067219dc12c87ad0f3a3e2413487a2807b1a3c34a803d0dd60cbc7d48f89033900f634a80df007a033604383e9050900f61978fa30e220984199812a803300540c88237040e006427d800904ae063c7d5803d0d821aa4197815102963ea41a585910d5a03340dc80d30b8a0bcc13b40d382560bcc2d682a0807b095c7d586170d36197c9018633021200f41c881a500a2034a0c8c0190012095c0c88014832f1cdc197419189f63eac2698fcb0e6e209436086fc831f0ce40c782ae80f7256419740198012005400c82370afe095c7d5807b0ac20cbc30b8fa30d36014432f80d381a604aa0b4c6f9104900660048019002901ee12b8339031e0db200cc2571f5605a400c8087032e01ea0b4c25702d219640c587c505be13e200cc257003201ee0c7833880333eac34b832e80130054004854900323ea411984fb0d2a077493b85b880330054004823303ba15247d4828b1dba049400a8233001213ec2a48fa900320774539817724ee149434181910e5a1cdc2ad88690a2e0f4c03d860c8323007c1278cc08033002411984fb002a3eac39b8476801308cc2c2801500120c8400c86950466064404381b30c720fa40d885450a5906c61db823311b606c48714191802a0c8406f869500322c0c119852f0c720ad40c88332856b08cc8db828b07d20cea00cc2330b0a00542e08087074e0c8434a8233001206cc2f7816100320ad41a040198c9e0fa400c40e5997e03946dc41b3874e076c0d982d9051917be23892848b8300541198fab0a5e0cba2dcc28b1dba40ea06fc6950d02238c06f87208a6b25c44dc86c313790c862dc8535064106ce1d383b7036516e629a8233076246dc1b68639080616a466f90cb1e850db6798836d1a9d158626980870d8114d600a85610a6916463b8876f0d7e1dd22b0c0870a733eac0cb4535802a3eac11984770a5f3e8c9788fac89333c6c24c8f2289f332fc8658f1a88ef3f2c269863688e316fc2d6808519ad0f068138e530b62406a00ac6ff00290df62dc801f05ab017c645418f828a063c72942a1992a3abc98d8eb6831f16c40a2d1491e8501463c580510a5e0512028c7f704ca1f1200ac2a1002a240c1be847700a20b54769870a80a30a847698015109e161c103805107820cd2028c031002e063c028814d02a611c20c7c18f0b010f061f4853486fb11ac0a8847286db419460742d585aa0ce2150c2a10b0e081c19ad01b0cfe017c8988cde85ab1af400f82afa19a3302150c2af0c55037e16a80de84d71c9c14c41eba19a32fa0d9c1db0dad065e26986c0802b00541fd418b8b4e170475240b78b8a02dc2d68eba802b1b640cb8ed3109e06cc018858704660a647e584d307821a64169837d002a062c3e94015802e014400a87d283671b640cb884f0b0e08cc7c481b303d6064a0d9ced303660ce46b3873f184506ce30d81b30ac107ae2c38233032e1b647c481eb04ae213c76990c104d60fa446d87bb1012201c2c88f4a84d7188c30d8561054206ca0cbc58104d6065c15780390466095c09d818f1f96134c28087bf0fea1e3c29c836c855f3dec2c0419784d608cc10386d9032e062c21086a30c5619fc80d80b7055e20ea0cbc26b0466095c0cb83350c56064c19c8f2b1e96359c2d882490f890cd60b7856d066a0e0e35886ab058a17c432643358e220cd20cbc26b04661b640b7856d032e1bec35180c320fe0cd61f486b686430c841c142af8fee0cdc3eb426b855e160c27f86d904d60cd47da81910c561a9a19ac58309fe0cd4325862a866b0abc19c825704b10abe2c184ff0db213e47da8191066a261486182af0bde134c280433596060cd41c144f9a36e160c27f84f905163e748a28635058a19344c2865d0c7118d62c184f9051645147ce84ff0db21b6c4c28b030e7218d432c473981ae0e0a30dc1510c351bee27f864a8db749fc32646d9846e161a36bc6d9210d1b0636d86d710721b0441e46db9056209c35f8824850b2024142880a8d8b12b4580433b8a4a0cea185c31d06150ba636782e8814b002c05246979ef61bea31dc6d30d2d13d6015874682370dac08d44a5877a13d20c3c63b030d099e8398ef2829f053c02c414584ce1ee2069c22b04f626fc08480d301aa0514252842b8db61b143fe4109885604245a547379daa3da40f0819c8e63055491a815a8e5b021465a472387c21ffa38cc0170e223eb464d830300a114b6404880b0a5a201a38bcc9b05311c3e0da8e0682d705ac81b40cd84f6033220bc4170256083464c42d7802e0b5c16381cf2372)) (q (ReplayFast.packedGroup 6 0x136c35a8235032a1a543f4812708d6278c31286cb0c7611044f040e989b621d47268db881cf045409b88b4819b147406f80150d6a136407380e90d3e129c0b480cd0736059a0b4c0e90b5e052e74e90cb1915049e35a80cd13ba0e4c7d58f9d0a0213cc14540e989363c6a073c01501be147427c80e7036e101c1fb8ef281cf039c2038d4481cf045457740df802a147435a8e190d3e136c24f86b518ca434c069c1951055025e619904318e9021e45c8137131101fe103858680673f246fa401b89b621d200ac01b00fe00540698cb8802b006c03f8033002a1e244ff81f9197223746d9407f803600544fe801f07ee3c1a019c01b002a00cc0438f1500fe07e48048cb880ff32e478a86b500fe122c74f40878036021c30e407f81fe047c03f40878036021c0fc900913fa3cd2043c015003600cc04b8087219a3aa2043ca2b010e476a04bc0ff023e1ad403fc3b1168100ce00d801500fe36cc65c803311ba07e2019cf151972039c01990d11d3d00ce65c8b1d163600cc6958e5e80ff006c03f81f913fa3cd46e484af0cde03a4225845e80ff006c03f8cc3225a334203fd0cd00fe021c00d86b50ad6025c09382350762052c06f856b0d6a1b2402e816902fa134c48d414b829605a4484817d846a185475441698426361c8388e68829734ac1864097810e15b4051801b012e049e75490711b25025e00a8049024d01fe043856d0146006c00a8eb70092049c03f4087803616b40438eb7247601fe8648e7680a33eac162832b21f6160200dc07f003600f62d783528037025c0288c8b00a2025c00a807f007a006c1fb8b191d221a7c35a8695020a05a422884731b1e485c930907f029505a6748869f0dde0c6a028c097002a0fdc0288015012e006c3c48161009227fc1fb88dd1752489c6d4401b812e006c74e840700fd006e04b807f003605f20a8c38708a236c200dc01500fe025c0a8816902c201242038c051de63e9478b923b1cba23746d8811f02c6085c2b5801b00ea460406b86d082d3005403f809702a2012401e869f0d6a27e40b48f9d07ca26f20a8c3f7002900f604b801507ee00f4645805180922de49138ca8807b025c0288b190d6a1e2434a8c8b007a10648648e3e80a3025c0a8818500a232da0c2c09702a20584958901f00c5054603f809702a205f62038cb682a30054026809700fe05440b3816993f248ec121840721ba39720a8c5a7164605420b3c4071d3905462d386b5007a27e4019824321ba220204bc07f002a1ad42d680971da63eac07e83f7228e0f8c4dc89bb0d9e25c204bc09700fd052e21289d4824f005435a83b113f200cc91d8f9d0c660fdc1f285348213065449140fd8d623e7409385f481bf20f47698f9d051d01fe03f80df01fa05848148cbe81fb037c03f80150212399407e8cbf0d2a087419191df1d961604040829482131aec07ec4f901bf162c03fc04d0a3a3a9403f8161115e32fa03fc015166208d41d88293037200cc732833102c6037a019c9f904a208d41d8829303b200cc2c28587030a1a0c03f40e593f64ae206fc17d0b09034e8668e9e80a314340b0401580a2034c00a80930d6a037c8668c7881bf1c040044015802a014435a804d001238fc8648c8a81a7014400a86b5165e3a9465f80091ef2399203dc2570f89014635a856d0146002400a807b13fa0142066c9dd1da625f203dc0150d6a15b4051800913fa01ec2518fd92192325203dce49219a320a028ceb71cee3de466840158d6a097c0268009002a1e24028807b186e31e40668cbe80f7014428e861c80a3093c00a805100f61e2423c407b8d6a097c0268009003201447328e5f11021a7c2d3863f13e2213c329842100f501461278050810f16fc2ff405188e2100a00cc6ab1f562a0a00ac6b504be01340048019010e005463c8c37197e014498e80cd873e0582028c019002a021c65c8cbf0d3e32ec2d38050802b021c35a825f009a00240668e5f1e2a005407e40cd810e1ad412f804d0012033400a8161263635148288e5c80a3014441e40cd810e3c6c98d801502c1021e00c808700a217ac04b8594810f006435a825f009a002400a8051010e07e480490c91cd102de8a48f34810f021c04bc5ad247d021e8658edf230639ba028c6b51da61aac7d58f9d20f217c43158fb50521005600c825f009a1ad498e80148033014400c8b79186e419465f4019849e0062028c0190a4a27f40428cc92462334200cc6b504be0134004801500a21ad42388019081101460b085a300a230146038407181901ee16382c504ba0a42028c05109de070c8d59105042630da028ce6520ca344200ac01500a20ec47d5847680a30ec411a852f002900664fa84a3095e354473491ab1e6500560048015003218ac769803d0dcd00664278009002a00f41c1801909a61b8a00cc03d04ae157424c82df128a1b5425d4015846a0ec42c180970d563dec4c240098012014400a807b0d2a19dc19c8019002e021c0f182af003e3f9c1ee82fd0b2621a2043c00900a2005403d86950cee0cd203dc0510012006403d86770672005c1578335003e078c93d8fe680f7095c11b83391f96134c0b440518032005c02881e324f60fea028c01500f6006402880091f561b04232803d102901ee00a80190a720146028807b03c63da476a871680f73e8c38c4051802e) (ReplayFast.packedGroup 6 0x18419c81cb2322337a030c13701ce045403083f5003e3224166807e826f01841fa80e7003e04dc0a1d191196504de073811500c2464400f9149059a3c0a08ac0e700c2045409b801f07ea3a5a09bc0e71ebe0baa08ac0e7026e433408a8402826f44cc073412f875e0e8c16d41158b62336a073c06107f2045407383390992052c92186891e9a058475282df056d049e0ef8a72824b1bcc37b83170e0a0c7a08ac0e70223322c7af8ea281cf018486683f501cd03f665f925d197903ce82c8cbe81cf0fe409340e3824603fc0ad40a5a292007c781409b9922325464790d5191101ce00f8cb280c301ec030807306723254647809b191a2a1c06b8105020204ac9388c488137101c647407380c201cc052914f00e701cc030807b1982026c54380d7020a04040b08c4f00f240c407e8c78813732e465b8445092a026c1fb8ca9084a2a5c0e2843f02ce313a04dccbf186e41a465482cf01cd01ce030807319163244647861f22bd01ce0398061013602968c88cd08137493c56b8cd680e7018403d8cbb198232fc2d5807307ee32e41f08ca9132e109490b89a080e732fc65c8c3700e6133c3448f4d246e313a039ccbf186e092465d85ab083a0452030c07b00c2026c03990cd0672029454380d7020a0c0403140a5814a3aa425480f900be05a423140a587ee0294749844501f22bea052c49d084a163c21f812f0152422482f84f51c8236448c18111025501fe00f8ffa80e701ec03980a50672133c3448f4d00fd029603d807300c202dc0a1840280e7026c0158061014a01460288eb71d520d647594051893a457c039811f00a216a475592551b2901460288eae80e710741fb807307c249444ca8189249102968a780a4813701ec04d80e3016e0ce2071c09b00c201ec2b680a3229e02dc0048f791cf102de2678bee813701842948061013602968c880b68137453c030c07b01360ce47528e9f080e3a7426786891e9a363c543810500c1026e07180a5013601ec0798f31024a03248684125a4c20c1c21c913c81e703cc07ec4fb078503ce26786891e9a04dc0c6409b8136432c78a409b814a038c03d809b1f963c7422280f28137026c0a8812509ea02a407e8fa71b6104960a880fd1cba032490940fd892a032422e409b8056047c4ce83f700e6107412180fd002e13ec27a81e306220a642c28581013605dc11b8685024a09ec0b540fd87ee03f40c18e5d043a299a0c1c425092a075421f816782c202a408840fd82ce087472a40a581c603f403d80a5030605f40c6c16101924082052c10107ee2a1c05240fd81fa038a0c1c3f7014903f620e83f70e45038e03d80e3055e0ce2071d0cd1d4a3a7c2038e9d099e1a247a68d8f01c6114474e84cf0d123d347d88d8e80ff01fc19140a5966a2cdc7928efd1e623cac2d585110132399c00b8009005603f414c87b5037206b40e7853d13da3f1427388b70b0a12040c68183014a27420b4c66500fd038e68f81171b1d01ee0b480e300f6453c75141b1a316317a0d2c01f191106668348e9082d301ec8a780e31ebe322a09cc105099e1a341da815b25161bcc1c78138826f0414267868d076a04dc37981d702d1038e071914f00f5038e071818a832f078c17e418f8392063a0c9d04f16f106468348ca8831f3f4c61b418ba19a32f208ac257127d038e07181c91fa6049a071c0e3249a01ea071c11501c631e48308cbe81c7038c02f4115822a00c40c583dd163d06160c2908483173f4c805411583923f4c08a8b78830b3d8c23f90f880a30144847417d899e04141da81370702459a08acc37003a04520b4d0c306c9059e1338ca8826f133c3468318824304841879262824f30dc6548025022b1cf461b4111876a2aea084c02b00a503a600980a481c7087c1128c7881bf15f492540d3895203ec231407b80f6034c75a92291d6d034e03d80d323223d1a069d13300f707247908d471e463a7c12485a500f5033634f849f0d6a27747698fab07061402043c30b13f63292028c0c91992038c62c401980a2006400a80871e46384c65c8e9f0b5e0e6c04ec247041a09d2028c019002a021c7098cb900a22ccc0fc40518f120142043c019010e014404e86b5002a006c4fe81f916663342043c019002a021a04ec019002a021c09a8cd1232e3722043c9fd1c55014600c808700a23c547688cb880a3006400a808700a216b435a84d9013a2092043c015003238ac4fe8e1280a3445c79a40198032033406f851d002a1ad4043869f01a603a40b083c505ee042402890d31915014635a85af13121ac4861805082131ad40ca890f131216bc33c40e984f221d2069c51d002a037c066801901a5039e0498c7881a7021c34f84a7022200f46c740878d6a3a9465f839b010e434c0ca91ed02c20f14110890e810f3a9425390d307361ad48f68161078a03c4110890710e2242423386b91219006606f851d002a033407481610032021c0cc83f70629021e06680150a3a037c0748161024e1ad434f84a709b6034a00cc51d01be033400a80e902c2049c34f83990d6a039c29285a7021208cc00c8087022a30dc8c18d10821305840ca8109010e045410b8c3681cf09e40748161024e039c1038233010a30dc8218c7881cf03a40b081270d3e0e6425386b5032a260c04280e7186d049e5998cbe81d31ad425380e90d3e))) (q (q (ReplayFast.packedGroup 6 0x287464c41e1960627f46524129828e04a41fb81e1003e453c782414b93fa052a107d14f18d104a68c78147033207ac00f812907ee078456788af196107ae1fb81b483c33d7c1fb81c483ab0fd40da4177803e0fd46a041478332051c0ea808503c205dc0f581d12316341a0f5d1311abd078603380850a4a02dc82781d9831a100a0eac147209e16d20e7c3fd1876173400c8c43150e1a2408283a1093a060c61941478332051c033808502ee0b34898922d1ad905de02f82071eb5051e0e78199209e17ec0a381770805051e61f9243186631040ea8147185d075661f852503a9073e914904f1ebe31020e5c3e3151506660e781cb03b2432c0f0801f03320fdc7814199803e0fdc0cc91311dfd078600f83f71e0107660e7914903b1077e2038ccc83b3007c1fb8caa83ab48ec61e41cf839e0754865904f1aad07562ca81cf839e07468988084839f45248328c3883973d7c9148594838b007c9148cb283870404261812301a249947df40e78ad6039a0d9c5cd076208d408287dd0d2a274c3184129820a0ec42618128835308cc34485d1077a0c1437b8aed051613fc76e86508347007c6584199803e48ec8648e56828f051c0fd8307185606460919266831f0cfc66d418d8bbe16a42df8d6c83172a244404183877a133c37986f7218647cc1924177987a16a4620416b8b3a05ac2d481a882d70ff400c8cd882d333242d48cc482cf430c38f868b06cd050624e8cce824f12747e6404596e6011402e41118d5e033a07ec01f180503ce00f8b7681cf0934822409b849a00040344099846a1a2c2e886df06d5020e896840519b101fe1fe80191605014606880cf061e01f409340218ce613c423083eb0aed005603f83f701e6026401080150b3a020c07380f300fe0fe4015802101fa014404d40fd802a0b742f240f380fe008464583f7004201fc1fc8e9f01323a9400a8e9101e6172419c869f084a1bbc28f843f1d3a02a407e84830016114493540f380423a44752807f07f23a7c86a8ea08107172404183fe80ff008403f809901e600542e48083071503ce010807f0132039c68f8c8b1d4a03cc08882cf20a238fa088d2431d3e066468f40f3804201fc07380991d3a00542e4833909563a9464591291b1e03fc12b82df083a03e443b40998132008408840e78132008407940c583c629ca03fc09900fe0084645407f8042031404c80150bca0b7403f40c5889e008600a859d219a03141fc81c902ce00842e4816a8043008406281c901ce0fdc0158017002a00dc2f287b5099e1a240e780fd150e11ac0a681412272138c37882e30be9059e06281c907f2433400a859d197232fc0bb85c906a63302062c01523ba039c0bb82cf02ce43340108c37195203149218374818b4334654831d0276031465e416782ee43340108c3701ce05841678ca9197e059c8348cb90c1205a20b3c0150042433461b817702c2039c16782570416078c1228453027608f42f188bb0d6a133c47a816711e611d42a68557097a23dc47d87250e6a18420bbd0cd004200542f2817705ba05820bbc4cf1976410465e8689197e3d340b4caa3189d01b6228811700d9059e0c88cb882334abc0d1846c81cf039c010801507ee43340b4811902ce30bc64181770b9227f46424177990643d4640416787ee059c0498c4082cf0fdc0b48119041209140b3809307ba095c2de9243047223ca0b3c3f702d20464122820907ba095c11d88f2823304646419131110104668ac809319ad039e07380150b3a433408c83f9039217240b3816b829627f40a84119a19a039c00a859d02d605dc2e4811882ef007c63b81d1196105ae8668169986e31e41049043197d039e86680e702cf31e40498cbe82a3457c668414ba2be334a08cc01f0a85042602c88531de103f601591d907c20422010c01523ba008204cd1dd0029014e7f68acf044a3262010c02100a61ad41fc855e80a7433461b824504ae10743de4021802a008402981c907f20fdc2e484d31e4a3f2c77e8f1d1982109454981d5087e04343318161015203fc0ab4053804243346608015196e172465e8c370276014c65480fd0189014e00a859d197e159454f82cf18f1008600a859d0042433465d8cbf00a631e404c90d880a70fe465c8cbb0056005c1fb83e10f6a32a402981cf133d008600a859d027643346608cb7186e052c2f08cbf048a107410581610d16095c4a084070ad6125c83886550ad63dbc87c800300420464102414ba19a30dc1ea8cbe81e704ac4578c8a80ff432c74e4061a3b630e200ac0f300fe01841fa801481e703cc03f8061002a052c00f8c8921963a4c921844e829701fc030801501e63a441fc8ea505be3d5c68f4137844209d2079c06123de03ca04ec397013903ce030807f002a03cc9218161072e0fe409b8c371a9a16bc04e413780c201fc00a80f3248605840f59059205232a2079c07f00c200541fc80f30b8a007c12b87c5048a091c6a040f380fe018400a83f901e630dc8658d4481e743340798ca8822b3e0c76a84211ef6462203fc07f235a0182073c01f0a6501fe03f8c8b1d46086c16a807f8316063c03085bb0276019403f831d1fa6083c12285670b6e32ec0628ca907ba2be2062c567048a3d3c834842707da41748b0865b018a046203fc0610b760584111866d1fa615d465f406181ce) (ReplayFast.packedGroup 6 0x3284012c2110049025600383fd006600540e19243190a31d46238881150e106c184824d01ae081c81a406d98fa31d40368c46811345647184081964e1a2c1e48a7c80ff0b846414025812e04b403f4007a31e042401983fd000e097c00a8e352322001e8c7803307fa284c13d806704f6001c012810918da00cc0ed8094804b04246368acf000e09ec012810904f6001c6368081011232c466384a900660ff45098c3f03b605bc06980fb037a1c0c20e866f18ae333c66e812307a20ef426488b319b625d4470836f0b5214540e340818212476c663402582122b3c0128081011300cc08480170266182c66a40818212068a012c10900660ff45098c3f22be333c1ff84b519ba0ef41228c5700f2038404480a9086e41ac7a780311961001e13d8025080604246368c81000e0202012c27b021231b48a481570281001e0b180250762042401983fd142630fc52b80a3000e09140598139999e012e8348cb0804b16740848cd502fa012a003c10900660ff45098c3f0b3a315c03c8007004a32c41fa8139031d055e0848acf1902055c66381090556034c07d81bd0ab219bc0478c57199e33740548123099241ea0abc10919022b3c084803307fa284c61f8a5701460aac2fb8c5700ea333c8348cb1016602d466a40758202130c43d812300ea3bb40ab427b821200cc1fe80151be505060848cc707fe04246408109159e31b425a8109028233741de82ab048a17dc62b41c581ea0d0a084cf5f229e07149148cd081670f7402d80b303d20404084811914b214642594021845203ec0104279899e056a13bc503085109d63358dde84d742c4655405380a63222133c1db00920eb41c485411dba4ad2130d18f18dd07161fa81c484b30b4c8fb42458986447211ec68d251d03561a680d4845712a423e41259e9a049210ec39f160507ee0a18c348323095c729414399320e7c63b40fd8b6216a46f8407f9856410c6234045896e12a467f403f8c7a0e72019c07f226600cc01f8045184901fe03f8033007e463c5e44081a292331a03dd14f1abd00fe8c8801f00f6011401f81fa808b00cc02280fd028602040c8921f10e90646019801f008a2e9c5bb8191232e06d20c8d19100fd050e0228033043902068c88080808b00cc0228b83007e0834022803300be2e0a022d191007d00ce0c88033008a007c0a1419187ee01ec022904f188104d61ca813e81e7024c689408da22e341a03dd191006501168668032807f01fc019804500f617e4046803f01e502362fc83d72316307409a840119d6307a022c07f008a00cc0c8808d07f2019c158408d87ee0ac404282cd22622f241a88c2880ff00cc022807f01020874046801f03f5023608283b1046a1a54531822b09260ffc2ce808d0fd108ae08283b11faa4a2c8d84225820a08d434a8a631faa215c5254223846a059c34585d105ce2c9a10fc2351421087600f8bff21962dda094cb7b0e662db203fc033008a020403d83f700fe019c5c19229170101fe0829243150e0ff403f9131080230742518c2880f7011401983f700f62e0c8658c1680f744c403d403f9ebe00fa040c0810066463c09441fb96ee3d7c6004191806645240c8914f1821064600f83f517fd04a65b78b5100bd03ce7af8bc681030114019804d025202040c880f3229e06a2079c9ff02022a1c1fe80f30013477400441a996fa3d7c60d40f387fa0404543807f03522af48988c2880ff0214079807e83532df45eb8227010901b6184806c83230204019819117f607e42f48ba4832302040948045006622bc5b68b7d061206445b58b8300db0934036419196da2df41848191170208641fb914d162a2dda0c8cb7d07fa07ec5c1888d16fd051e2e683a10d120022079c5cd028d020609484c3035203cc0808123032221ec8dd808120b610bc24841a9808a00cc5ba8bfb07f20742079c1a91ebe00cc0798f5f17060fdc5b5856704322db4184824d040106a60948045006606a45c083f900cd06a610e821f07f208cc2618223042e2e0c4fe8b850d1217448d381a88447018c1118b6a843f087c10883f9043a1234031822396da2e0c1268ab4843f22bc5b8421d964a03845b641b18cda06c20d9c9ad16e906c6114857882bb097416980bd02b904a60198128828f00645c241298b322fcc02e407f810a2dfa03dc0850b310116019804517723f245b9404580662dcc02280331ebe2faa022c04500662dcc0198bed016e1632022c045006701fc1fe803300f60fd4094407ba3ba01ea094c01f1d2e48a474c403380fe0ff40198147036206cc0948385043906ce1fe81b3043b0ce48ee80188367133c3448f4d070a323c6189067189106c603f803307ee007c2e1403380fe06cc0d88033192906ce0a3807f248604ac0d888af192906c60a3807f07f2413c6188199859a16320a3d14900fe007c74983f7209e3482094c1b1191d01fe0a381990252463c1fc83f7036a087400f80b700fe06cc7898f0d157a3c1a0d9c0b7003e100c2d485ad1e1d01fe1fe85cd247600640d989ff00fe23746d7421d87ee01cc1fe83f907ee06d40fd83e5043a052e0b5814a843b174434484cf077a05f437b86f3218608ac10e41fb8b9a48ec00c821f19be32140d989ff160607ec62d421f8b9a1a2426783bd094a1914379858108d6154c20f82910c060944359421d803e)) (q (ReplayFast.packedGroup 6 0x290c1f692a50cae020c26184cf19723304300844d0cd214ec287872e8107001c0408cbd197613ac1e792a48103001c01880d702020414627816100f201ec80e906a80f7001c65e8cbb18f208a49364025800e00940268ca9147a30d46318c890ba6133420783e700f608cc0ed91b7051a0e9c03fc2d704b901ee0038ca90ba61e240a14073a16231aa012c007004a32ec61e806187e213da012c025008b0fc4019d0b121aa30ea012c007216230da00fcc3904d63312007c007186e32ec8588ca88013001c00a8dea800f003c866800907ee001c0394009800e002403d8007001205da007c007001200940078d25003e0fdc74c400f801e14944378032804b001c019802500923252012c007010d004627d84e4800f463c0198025000e0ff4024801523220dc2003d18f229e0ff40198025009200540088007232206646f74025a31e004403f824f001d004601284b723d200441fb8033002201240d24025814a00468c78011008a00942d88080808b0114008800f0012001c01983fd0b9a30b461c8019263a020c6218c33185e4b2c2b5816304220dca022c011001200cc1fe8061002a009402291e880c300440078009185a30e404180610b5a025c6214011a31e004403fd191004900460078009000e30b400881ce804b002401983fd002a33da008c007001e00240198ee9185a30bc98e8c3303860092007c07f001e00246b2801f07ee3c32007c00f00fe02240198049231e0ff401980150211003e03f8009001e355c046807f00120ff4003800f1aae022401980152106346c0ed823302460762007c00900fe003c8c78d06801f002403f83fd000e02240198015001e00440ed823307ea048c6af818d22bd004600480071a3602dc6b68abd1abe490c8c18d34801f0ff40198015000e002403f80a3002e076c11987b5001e00440cd82a707f6490c43d8d350bee33ca051c07f0112028c05bc3fd0066005400384cf0d1208947a689fb0645028e03f8009031a408a044c089014648e4052c3fd0066012400a81ea814700cc044804900fe3252044c07f010f0024620408187fa00cc00a81b507ee00248ed8cfe80ff463c1fe803300fe005404340618012018203fc033001244c42b1406d8c7e1a7c420400981024334004801f00fe01b40198089059e3a62044c0810a1200268c783fd0066002412f801500fe0222004d18f014a0ff403f8033001200546fa40098012001c03682330066076c03f91491c46048c8d68f428013020403f8007001246b42008ceb1c710026003806d010201942b680a307fa02dc1fa8008814b01fc00f8e9906aa0ff4003803300da005c11983b900fe020400f80a503b63c341f080b70806478446c408187fa00cc040825f002a01fc1304081810201fc036800700660c4c64a408180fe325403f82610102001c03682330066076c03f812307ea05ac0a8408180e601fe8c7808100fe00cc03681b5059e021e07e840280ff021c03f408180fe0194040407fa29201fa041c00700660c4c11981db08a6048c115808280ff0ff40198127002a06d403682cf00fe100a093c13307ea049a099c00700da08cc01981db003e01941fe81b51956048c7748697196a1c1c1f091c2824f001c03680330062049c167814a824f00cc036906b000e08cc0ed80650ba20a3414983a90545048e2e8911880db463c0364109a19a37d2036c06500da042420190c91bc616a42d880851ba50426036806507fa00cc00a8403049e048c084859d07fa00cc00a8065000e15b405180850b7e017406b805f0802081c2498145077a446437a8554821301942d481088247048c2ce83fd006600540328007010a02dc47e82268247001c05b818a82130ff401980d3810a005205aca630e0a0ca2043c06503a102061fe803303a20052036c403010201b41074081880601b40ea407f98de16a4635406d8066001c1fe80150b3a01fc036812701024c740438cc919a207cc652408780660ff400a8007263a0064043821d07fa00cc00a81e9000e4c7496591190486081c05a91731bf102d61cf808787fa00cc00a8007263a049c63d8c7d03e631d2040c033000e0ff400a812702d605a41de80811906334466b84ef088a058c57d845b01ae088c6528087030102060b485a903bd01b61fe80070b3a01fc00c8081016a337c01983fd002a001c98e801916060e7c03640b5800e0ff40198015077a4b2c26786890c8a1bcc1c686b30c062112036c03307fa0054003931d00da321404ac101150d0206003807f00660ff400a859d02d6133c0be86891e9a02046688ca5093a060a040c5a9199a32840fe8c5480ff00cc00383fd002a097c2b6807f012a320c664829d14ba12a40b1808119ae4c74652808701a603ec22e8aa90ce219bc333844709d2171a040c033000e0ff400a859d0b7e337c1de84c9016a0204652409587fa00cc003801500fe01942d485ad012a042498e821d012f0ff4019801503d2001c98e85a90b5a167404a92cb22323b7410382b3012e10743e841098b5a16a41fe8033002a05a466c856b077a13241f6839f089632840718c54812b0ff40198007002a31ec642888109520ef426492cb263a3b7463a841d0566034c4ba833712ad01fe0039243038601fc2d485ad012a001c1fe8033002a490c0328109073e410c0f082070835042600381c32486) (ReplayFast.packedGroup 6 0x13ac05690a50ae60a641039275049a08640358161021a4b4a029c14300a601e6049813280a7050c09784ef00a60a8c2b2859f014d014e0a180cb006f0e7c0b082350ad609340b18695040a429418382991d96040c19e864306d100b672b90691cd1003e00e800f07de025a007c01d001e2dec6558097244e0fc4661400f803a003c04b83df1515007600e8c2d05360fbc14d83f118d241a46314025805e00b4247401d801e014c012801d07de00dc03c8c3507e206ea03cc3f1006e0fbc83e8c8f20d2322201bc3ef16d60fc403a401d899a00942ec8acb07e201e400e8037012201d404a812d20d23132096cfe5244e326204ac1f91fca314a01bd23b020246ec01b8b44803b009426685d907e201e4565801d01232dac0dd8c34803b00740484079876204147ea928b146202f4162825d03cd007626685d9081e2b2c00e818307e2025403c812d20d2313465a810114b21a7c24f82bb0d62256c1558c9883070f0c3448551094904b61f884cd18a602367a687290d1e107c20a837680f304b40fc83c7193100761f88139003a0fc42668565012a023403c808d0452428c3328f4d189a41a4629408d83f241a464c40798452159404690a30cca417c9538cad19a6035c03c91210305001e00386ac85b3001c24242d7800e180216ac00720310b4e00382de8583001c19842b7800e4ac215ac0071e590ace0038f288563001c5954161800e0582157c00714810a960038cbe8547001c65e42a1800e386214ec00716f10a6e0038c648533001c6274295800e3302147c00716610a2e0038f26850b001c605427b800e398a135c0071df109860038f20847b001c797422b800e385a113c0071d45088e0038ea48423001c74e420f800e3c5a0fec0071e3907de0038f1483e7001c65c41eb800e3c920f0c0071c25077e0038c0683b3001c79141d5800e30320e8c0071e35073e0038f30838f001c74f41bd800e37aa0dac0071c3506c60038e10835b001c67441a5800e36e20d1c0071b0506860038db28333001c6dd4193800e2ea20c7c0071b1d06360038f1e8317001c7954185800e3bea0c0c0071de905fe0038ca882fb001c7794177800e3a420b9c0071df905c60038c0482db001c607416b800e2efa0b4c00717c5055e0038e5e82a3001c733414d800e2f4a0a5c0071bb105160038e5c8287001c63c4141800e3992099c007191504be0038cba824f001c5224117800e3532088c00719f904260038d4681fb001c68840e1800e351206fc0071725032e0038c36818f001c6a540b3800e353a04fc0071a3d02562608c76812313341f88acb00eb2ddc8348b7c80ab10944d24053800e30dc0078025032500de0ee83bd0bae149c1488edd0179009601283df12f213341f783f1006e30d461d842d188500de1ef84cd081e17641f883ef12f200dc65a8cad19121a7c24f824912663e744d5403787be133420785cb0bb200dc1f883ef12f2014c0f18017163e3b5c7f9800d086200bc016861900ea0414236913900aa04bc0bf815b13e646fa03acb45226e05340d084fd157211a420f86030d5641a42198cd280a7133420783f100a616748348ccf1f9e323a029cc7d05823214212849f012100960038015148a30dc520805307ba2b0c0598c79189e009465e856520be0fd465c4053800e32a400a81e900a631e491d8cbd20d232e42618075076204141dd8a1902b501d6003856502c2027c12682190d9a0802029c007004a0d1465e4025800e005498e85cd02c20aac01285f70032313c04a8cc0804b001c15585f700ea313a007c025001e30e48278b7a803f095c3de400f804a003c00f83db1515007e00f8025801e009402940a587de318a029c3ef18d630b48588c62804b00940078053187a32441f79059195d014e007802507de014c61880a3986a020e2d58a8e80a70fbc26690b1191209242d5805307e232b412b87c50f7e173c0414053991216ac658856509d649b40298105014a01860c28cac804b003c0128061187a413c5bf408987de30d2030c3ef099a0f9c1f89289081e200c03088070a2232b4041c49f196901868e281ad0a8e1982012c00f07de0094022cc35008a30f2012c00f07de018400783ef04be009400783ef010e003c04184cd0aca167c2758573040e15c433292a708d6035c29181708107003c1f7808300c301846574083801e0fbc12f8025001e0fbc54d8083010f42c465840838b3e0204051811d020a08a48588c98810342c463b400f812e001c0078c6480f7001c5f1809317a5003e0038c371976003c03d8007191600540b98b7880f7001c61b8193000e01ec61b808104660fd400b81db1972048c6608601022a093434f87c71f3a2102040c0070326001c65d8cbd0b3e159401881db20d602a493684eb07da020c103874903ee090c2b8859b00d60a941bd847f088618fc316407b800e30dc65d8c7900f646ac5bc407b800e30dc03d803107ea32e412680870112313c035810d150e428408892671982180400590c30d3e412440d87ab0cf501ee0038193000e31e465d8cbd09da167c060926d01be204c03d8081040e17740b0823d0a4d02de2d3904a814b46a47df40a3a5564a9204bc007196d02362d081b08113114408b800700f2031c06580e1060e05b40b04087800e035c0809057189d020e0038cbd197613ac2cf8565147e)))) (q (q (q (ReplayFast.packedGroup 6 0x841f885d3003a00dc09283ef083a0184071807507be2a5498e81e900b6103c6fd81530afe41e410e8f9d12ed038e4bc807589ee1c1a030c3ef0076125403080750b4e2714205899680eb41a465a4061892a1344408403ba16232b2010c01d00f600dc092803b00c2107409b85d900420f645659289252e01d45c08cdd199e056406d8153132e1b4c4b740758aca043c8448cd2804300845c08cb1244e0fc466740218bb2107409280ff00ea008408c85a10cd6272c38e84f1139100862b285d9098e0484838802118b62c0c4f780e280eb01d45c284c70243168425589c481ff15942ec84d1077a04a41f880ff211232b207fd22720e2008462981f9024203fc862815f25161922094c0750252008407181b2826f33542b2802107da328483884450762315466680ff0bf904660bc8cb4821f168433589971f0a26ea030c41d00c217641ef897903d2043c207805b10a6053c0a9814920f2033c7ce8997111225bc4cd86c706c50186060852b102500ee01b81250232107401d91ab170100ee29280c10aca13b42cf89c91326176c20689c300c20fb4255845500762e1208cc525024a42c408c83db158104961f880b798fa0fbc8348c7680f701ec0a59051053501ee00e807b2192432c0a2407b806e050c126856b073e101c0b1820520e205840f98307053e0a6200ed04f08a6007405b807b2192189a08ed0cd02d103767af828480f7114c00e807b016e047406e90c9087503761ef84cd081e172c4bc8125020a4a9c236869326463e5411d819f01b904961168ff7168904768668008810307a404040b780f6114c127801c81030f7c2ec83ef00b2103c04084cd16a501ee229801d0af64194229801d023a02dc03d8183024a04dc0498bb8826f07c4266847b020a490c43a80c9026e09240df825710c104de0648be720ae2e8a092cbcd176e09242d584cd024a490c43a8bd721e22e82092c4cd179e04dc1c9839717be1a242e78124830741940c182cb01262faa0c1cbcd1fa62f6a03dc07b05a6418a0abc4cd0ba61caa08ec453003a02dc08e845320a2007208ec881023a055c21d411da19a04720abc3ef002904768588e3c816f114c00e9051016d041e11a8ecb0d2a040c1d891bb0242298c7bf8629043e0b1c15c40ed820213342e992a70e52296434780ed083d039e8c18160816f114c00e811d016e041c0cb8107076209140ab806711fa18142ce80e702a102de05b8183032f133411280668307068c033924321ca055a08ec88102960fbc8588dd6820f040405384cd254e1ca452c862100ce107c2e980ed8c0e0cf42839318816f220405383ef07e24a6c80690b10381029e0b082b72019028e058825705a602e43a840618b3e0472022c5d903ba005c81c8f6507be1c3476b840f005e131414b86190c8e34da01bc0371872025c0228cc307de297a022c3f1012d00de007803700c20112048d07d191d02265be8b7f032a1a5c05b8b8480c301841f884b1011101861f780ed07de018461a83f10961018609d809101460f7c03084fb0b96078c4348241014e065c12b85cb049224e445f82711255029e2e583c50dd21602030c3ef014e0fc482c8060814f02440c140a38122029c61883ef014630f2053c3ef01220fc405381bb191101860308cb0814f42c421a4091802e076c81c80a70122174c11983f105260ee4870884f1da6011c0838c351876481c62140478466076c2e9828d05260dfc12f804714a601fa083d0b1195a02dc65a4091814e40e40ed8017012230f461f8c350a2215942cf926d040e1a1c2cb83b904860a3414485db109e310c25c863f0d3e275c25f8c3a81230244053d03903b6005c1ef85d90e1a3b5c017808081230fc404880170bb604541f89039014e32bc6568cb5094218fc8e340a787e242c427b4091a072076c08390b1012232c465682bd0b3e039c65a4091a16232c464c8565015a09340534045806e003c02281e707e20fbc04841e787de03b61f8848900e9011601b800f008a03b41f7819707e241640ddc6a51959065e1f78183991241a41f88c8e81db30c40498c2e80a70fbc6444045806e003c09d805301da0fbc0224053806e003c09d805301db0f7c1f785d903d201645a98081852e0c0c6d34053806e014c07685d30f120202029c03700a60202076c0ed07de04661a28cb081db0fbc63b405380a6174c3c440538796014c1a2804e810300dc04083ef03f5020604090b1073e3282040c3cb009d014e8588cd4809f02044404037801e032c01b8133012a014c0658133009e0b3c82c817e812b41f414e40538286032c0998209208500de01b80cb20ca0a7201bc00f006e013c77482a30aca005c0f480cb0276014c0bf83dd032e093409681610462429414c8103155602ec1338edd02324b448c94053815a429414c824d014e45840b0810d0462040c93a80ce806f003c0658143006e050c1a282a2809f032c0298183012a04cc124813b0266005c09780ad214a0a6412b87bb0ea21ef402791e501da1e1c3e38aab0a6202ec88487c3058e152a076c13b02c20e5407687630f720b244f5418382760a741f48af0812b014c0658095046602b485282990ad6093409681610d2a040c26f849303060b5c22141838d2a0ecc8858167013104b605680a781da400c047800503fe0c9c102409583b604bc15185650b3e) (ReplayFast.packedGroup 6 0xfc497784d7014900ce012814300ca00dc00e8525068a00b607780ad095a11746ef808f08920aac36282e9027d00960128065003a00dc2568453000a00b42b683ef009e00cc3db8a51149a32bc22e8463015a400c04781c50d8a0f44224844700ee0aa415682e90a2a144c09e85ed02261c52019c49b07e200ea016c05300ca00dc229841d003a12b4060852b1386001401687b7211e333413f84c519b100b629580c1083a167c560840d13910096032801d004700dc09790b102fe126c1fa81f2804300140398c62801b0f7c2ec870d004a3b5a002c0052196008a002d04f005a00fc002800d00ca00cc011849508a6019420e803f0042095c1268931081624f2019cb7d07de01846568033199900fe8278021002a0a72010d065000a003403280210ba600b4119923b0096016c044402d8276019401640218046114c002800d0276019401081f3053a08cc24a81db0626048c16b80e309a610744e34023a09e008c01f806d02760194125800e804701d4266803f02760194007800500ba017c0648875004501d6032813b001e01b401f904f023900fe03a800502760194010823300da003401f85d3012248ec20e805b032a413c60c8c130d3e169c4e6403f80da00fc8278170807f0014032813b001e0084036825f009a00340a383e9010a08cc2b6813b00ba035c07b8a8702c21a5c1d886950e3e202c3f9880d101e190401f4075800a04ec032802100da003403a809120ca304203ac00d00da41940ef406d800a04ec032800f004201b4050806107de021c8668074810f04ec032800f219a01b42668005027601940078021014202541f780b7010e21d48728d8c816f41a404a40a180ca012a04ac06d012a001409d8065001e0084030800d07de43340874095800a04ec0328021009601b609d8065001e0084002800d0142005411981db0246038c04a806d041e2cfc26981fd083a42ca036c095002a04ec032800f00420284002823303b6048c071800d07f600c483580a9010a093405b815302920a247ce806d1f4e066493a90a0816f005411981db024602dc24f869f0c7e27847ce8942816f0054018906b015208cc0ed81231f4e066443a927506ed025600280150276019400780210466076c09180a1001a07dc0f5818d0c7e42c40c0803120d602a47d3844324ea0684249887506ed024691d815680c325e41ef85cb09f6078c7f988691ed21602025c2330ba6076c8db9279051a0edc1d3802f83b608cc00b806121c50016048800d000a00bc04a8407009502560488005001a101c667409182760194002802f001e43340328067209e2faa025c065183641f40338eb4805f00bc865800502760194010800d199e0244167804a8123001404a805387de01ea017c02f012a001409d8065001e014c86683ef20d23a5a029c095001a3ad41f790591e0900be002813b00ca008404a800d2072019c09c40059ebe00bc00281190aca0034844809116f900162b2813b00ca3d7c0079089027601940108053012a17647af800f005e00340d481dd24f207e40d380fb22360efc002854f077a081c879829080a7019409d8f5f001e00bc2b28021012a00341f68445199a13ac2cf81e50ae2334c339805303f100be04a800d005e046405b83df08a62a2a05bc56507de422407f80b6823304ec0328f5f001d03fe7e9810e805f159409d80650042025400690391ebe00bc0079089016f32b48588ccc80a708c42688052805f076c81c801712f20f7c3868f650bb23fcc0178619052d025605b825f002a433404a40b7816e03fc09940b782760194006806703e6003c24382a280c306bc12e400d8276019403090cd027601940068061219602da08ad00902c103fe7af8226801b019409d800c81330ecc04c40e3802e0452069c475003102de1f880b7209e05a205bc067209e05c492180a6801b018400683f101431494069400d803a018400683f108a600540ed841d016e00c483580a9010a019c1198123014214dc83992750332085c6538160816f00540ed8017010a0f843da806711aa00bc11981230a4204544ca853113310036030801d07e20032043c12b082e403203aceab21623a4a006c3f5002a076c00b808507c2019c7f9800d0466438c92190b102f90186030808700ea0252043c25f07e2005203dc08719a9018603083f500f5014e2ed92bf057a0734029407b87e238ec389829c80c30fd4026803708a6007403d80b7098e01144bc8061067102de85e817e80f700dc1f8801708a6049c00a83e102fe04bc747851105a2148420e899480a73b740ae401d803a0084029802d219601ea052c259052101ee1278360805b00b40108037080e31a2029c02d004201ec00e805301c6432c05b83ef0149038e6ed81891bb902de7bc8dec814b108c704405380f6008463590b10149008603d802d0042433404980b68043007403d8021005a014c071905101fd043e75990b11d2903fe0c48e4281c741447204053991e41a4029407587de38ec7b740618956478a016c3f100f5008603d801d0042093c016405ba3664a22020c5a70c7e1a7c41c9147107900b61f890cb00ce174c0169051083a220473885a7102900b61f782c3005a108c8c18ec2804301ec01b81250042016c1f784071c760fc42e98b7d015e01040dc920f20ea44640fc8cd30cde03ec855405b80f6)) (q (ReplayFast.packedGroup 6 0x3be0018c3a81db000c6af40e780063492072c0031ad9038e0018d0681c3000c6ab40df8006045a06cc0031a51035e0018cf881ab000c67f40d180060442065c0031a75031e0018d00818b000c08440c380062e5a060c0031ac102ee0018d3c816f000c67d40b58006350a059c003173102960018d668143000c67a409f8006343a04ec0031a25026e0018b9e812f000c68a409580060382047c00301bd02260018a24810f000c065407f8006031a03dc003016501de0018a0280eb000c04f4073a1920542036c06d01920a6a036c0d901920a62022c003008a000c03680150222032c039816101e2408404f4073800601b400a80cb022201cc8cb81ac80e7000c03680150196000c0818111013e02b4075874b15562d4c05d8b5d058a0bfc3b3876104ca094c3b1406d8006032c02e8003019603ac00180cb014e093c0018045000601b407e823103b6044403980b30246019a039c00300da03f435a80e300ce000c088810500da03f411883b10d2a490c0b3832880db000c088806d016601cc063806500ea0ec411a931d0d2a0414921871f016901d60b080032306032a039c00300e501b600180cb00da3d7c063406d8ba201b2039cf5f019501b60018111077a05bc03284cf11fa1a240b086f30dee416c0eb80c280d70a1c0c2406983c20a1c0ec40538006014c0348d2107e60842034c00300b201240708c3910de0fbc69c90d507e23542029c00300b201ac029804507e6000c03480170b4a01b46a98003048e038413980830372474469c406d800603841ef824704be4842034c00300d203ca035c05900a6000c02283f3000601ac6aa800301c2097c03685cf1ab2095c0498d1300e608dc696809d187101ce123879c80db097c0c8406b800616ac12f806901c2354c1ef82570e3501a61f9806580060112030c00326250166001817107e62e52029c00300a6083461c4053841a0fcc04b404fa2f2499a025c5652579011e1278156808b001c07090cb019500fe15a81b704d5001e00383f70092072a01dc29b05460a1c1524031854a06dc0bf402d854206dc387402383c207645948180801f007c0bf4007800e003c0d88fc9012d003e00381c9001e06f47688132801f432c016802300620a948528299015a03bc256856d007604c4007812f1472403c6ef834f011e11240e9813e801f429414c8093028608dc007888501aa033a01dd08f03e500c6848829c805b433414d40238046088c1fc8407038d008e01183f903c213541fb84950e1e104c4084007800e025c8668210800f001c0e4401fa44e07ca003c0072196007c1528015053a08dc0578b050532101c0f98ca7230a49d200fc133003b0a940498142800f0074003801524460a7200ec161022a0844110800700c5003e27d80c48007413c00140058cca2612001c00321960012001c00f0006007475790cd19910076002801d0076007c01284cd011a0592012c695020a4a9a007c01f00760074001806507e200b40078f3507de0092007c01f003a00ec00184cd044a003c0728b82801f007c00e803b07de0fc404080ed001e007c00e803b099a08941f88003019200c48c081f921ca3692018c0031cee43946c4402d805a012c60b402d8466174c04888fd236e076c016828c803f007c00182a52196000c01d801d054a074401880c9007e07640e8924302c20bec152403f8006069487282a4806300740e18003007600740808a87039e005415281ef051e01940ec801920d2127c2e68185056600c431f8443015241ac08380e7028100ee01d83ef000600fc788906907e23d1a01fcf5f000900ee00182b51ebe0a92019c163042a4532017c01503bd0076001801d05420fc400e80031c56000c00e82a107de41a47074025a0d23c0a007c003001e3342011c16101ea12b4056813480433f240bf401f8006413c0ea401d9f920016002800307e20a92007d069196500160018cd100060a9483483ef1965000e00e8065000a000c007401d800a019400e400588a61074126800500ca007a00ecfc9006d003607590d0800b0014001c56b049a0174035806901ae03240868003165a0342002d04f001a019400e8023006e0084256845302de097c002841d017202b4077884702160c74118884d004a2e0411785d306be1174384885d16fe11243a18ddf011e169c4e0402580ca008c01b8021095a001400680b908a61074056885b01de423c5be84c504ea2e12006c023003a40e40ed806504be0134002800d004a174c1198293051a0dfc02390b1147a01fa016c37f1dba00ba006d03903b6005c0064025803a008c81c807b003a00940108065006e05bc0778065006e423c25680ad1bbe422c22e9003011e19ac22380770d8a0b9430990b104ed009600e80232072076c00b8005001a019400e8023006e0084256903902f601ea010c065003a008c01b800516de40e42b5908918d201140104023803a00940328037000a0a6c25680ef004608fc1d04023800a0a6c0328022804b009429282a3003a019401b8005053605bc07780ad095a377c047866b0ce60b94362402580ca00dc002829b0546159409784eb07da4a9422b809b20050076032803708a60074256802500661494002841d00762dc405c80ad10b600b4077827f211e2e142628b7c8077019401b84530bb200141ef81e9081e01645a983ef052e) (ReplayFast.packedGroup 6 0x40248017016200ec05c803c807f00040348260806f22bc14d40078002009c08f83bd000e040413c402b807e0002014c7590ea609c43a6402787e60002012c3f700010016000803b1ebe3f24115400387f2000601390cb000600ac02080af004e01747e4871300c6017c0308001040e022c02182a7037205d404e819d000a4014091897b20e90016079808509f6048c7e98130800700ac0128037004e0fbc04280030052005c7d28004805300dc012802b008a009c1f78028808b009401b8057009e00ac0718047004d00de0128067004d0096012802700be009c10680890251009602b802b00a6016c01b80250089016e013820d006d015e7e48026809f0fc4015404580ae04aa015c045010e00aa022c08d012a023c06280df0056011402d807b0d3e02bc038849f00ea41fc027407590561d7c232825b02a60ca202dc08d012a016c344802b099e3d34038c1172246009a022c071004e011404285250ba901c601b8075041a009a02dc05b004d00a600180290109018e86580d480c303e407b811480b3181c2f9841e80a70294013404180a60382014c02700820fc42e9921b004a00a403c80e48053009c22c88af03f1000e01385d3023a000c00b83f10102032c05d8041016a00a42d380ad099a0332020c689099643841038ff88053032c25080bb004e047405a863f0b4e1a7c014809f09de14fc36e850503720e4c06c82350525000e08e80270ba600e404280030182032c02080b4808f174c06380850182010407f402984661a5c0ca8c708007009c001808d010e0182001cf5f000612fc02c8525010e11d400280171f9204947fe80fd059a43242e9802901fe011c27085a70c7e08cc34a8921042e035a001c0270006016e7af807e80070234013809500b2021c0688525002e02c41f482cd0eaa000c8e44059804e02141f88005010e03440518016808f025c04380a0800b009c0028fc901c5001600280e1219a039c06f8047219a019c0734005a19a039c033800520120462002c0df219a039c2e98235010a149476880e3010e016c1d8907501da06540728421000a036a01ec0eb1091005e078805f007a005c10d820d17d500f601e829d002e037201ec3f3004e019c00bc01700c600f400883f3002e018c0878ed101e900f601e8077040e08cc02c8071201a2dc203bc01700c6004401e85d323da005c0318011020e005c031801107e6005c0318b3301e901660388233046a2f3a01ec01700c601dc0084017802e00f4032829d02c2020c26786891e9a064c02c8569016d020e01e806f007a0754043802f0d3e016405b85af092d016601e81d50ad6005c14e8161042e021c0178065011e27fc0c980f705aa1144809403d87e604d404380c300e204242038059012201da00bc017010e077c1f980c2802f03bc0128071007a2f545068a0b0212005c1fb8bd0807b03bc07d809b0d22021c7d5810b0106097c01e408381f6021c05b85d324f20ec48928fb507e6020c0598c710269042e07780fb1852101c02c409b81de03ec36c85d3007b0fcc05b809b007a04d207dc0710b9e1a2c1f986d9021103be0328105150e0194038814d046e041434a808700de1c7c00c80ef02d248ec1d88697065103be12f8071029a08dc03286950ade1622038c0fb01de01c207dc21301f641cc02c40fb80e20fcc07a80fb0406018a07dc071004a01c407d810787e60432038c0fb02c20a740088063010e00bc0328695020a05bc038819301920c8c2289001040e0c1c178858880e307540088063053a01940479261060e01c207dd18301e3009c1f9829c81df0fcc01340c189962fba03bc3ef07e602dc03b80631f9203d203bc08707e603d403b810b0222030c00b810f004a40a408640b782420fcc0b4408f808a023a056c3ef016d029602f820d01f9023686580268113086c013408787f2009c86583f9010e0fc404a408787f2009c1f884c307f23d7c03f9243010e023408b4087a48623740b040838136030c34f813480f30f7c1ed80b5014a43541f880c080df05b400880150369018e08383f302d500de02f8026802b00dc00a402f805e00dc0ef4057842e009a028c039017100de0248044805704e40684029a45647fc79b402781f600a40898087006e009c1f880ee80530fbc0434027811204dc00bc425092a111481f83cd21fa120c21e843f08b60004013802906f6195430782ef2112104438a84dd0bd900467e480f1008a0124032806302c204ec09982a5015a284c03c812d02fe005c036808301264664097814300220a5200bc2af008a012409981270056040c0418093025e050c0f184fb002e08dc02b806f1f720142096c0f107ee011203cc0f1008a0fdc07880451426018c0b08079028608dc032869507c213ec2c4407981e20114152804900f103c67e4829c80c7018c599829c80c7018c02280490279018e7ee82a500c615ac123812c80c70114024813301e2018c09ec217041604ca09ccfc9010d000e00182d8826f000c514413580062e72098c0031aa904a60018d22824b000c682412380063482090c003171904760018d408233000c69a4117800606b208ac0031a59044e0018c348223000c5c8410f80062e52086c003171d042e0018a068213000c5c5410780062e2207fc0031a1103f60018cf681f7000c62040f580062daa079c0031aa5))) (q (q (ReplayFast.packedGroup 5 0x3d345518298807340a40f940318d1200c45818027006500d60018018803f06ac00f402b804e00d434485870b0213ec01540358006058400c8033915e0a52018c003004e0062017c0110276014480a402380220a6a010c2c7058a00ca00fc0390041005e01c801e8027004c0024015810e00ba005c02700890016002800b00c9001601c80110009002e0058015224600c200ac025002e011401e8023205600d404380010086040401d90c301d22a1c023869f002e008c8158035010e00ec1f180548027083414d4009802a004a002c005001101260028ffe808f001419c4001a4c20002022c001000a0722021d1df000101060028f9a807f00142f2403d800a088a01dc005038d00d600281bc8067001412a4031800a063a016c005078900ae0028238804700140bb4021800a07d200fc00503d9002e0998005801600140b2401b830e219c23788a0801700041f9800a8027005c043801e80170004012817f0026021c024801f002d0016002800a802700940094005804e0014053400b80160002009c0310001002e00580270092005c1fb8007825e05fc7d282a4800b00040058005004e001c08180030026047c00d85dd007a00fc01084db093e033401d82a0803700040138013023e001c00180050035004e00080070206033c1fb807d000a2a74183800b004e012401183b1068e2aec12180bd05ea0bfc8fd85dd24f20a4c10380128047000c002802709b621d401140218b660ad42d3828a8017009c03280010042002c01581dd24f227fa015c001005600841a38243004e021c002802d052a0a94151804b03e500b6000802b001600841a382510486477c03e9261060e047c01a825f004e013400982070436274c15882da8057000400580210f1227fa009c02b0ad60802005c00100420d1c13e828123be004c005811f02020a0c0aa807d009202f417a819b004e17349308307005a0a8c0198142805b0004010834704fa0a048ef80130016047c080828302aa01f40ad8049017a0bd40cd80270b9a0fdc016846507c62444109821b04f500b6000834704fa0a048ef80130016047c080828302aa01f402480bd05ea066c18180a9000a021c93086a1004e298c15b811a80570ad40a082c125a9008601280210b9a008e0008027005a012400b902b005500860008025004e00b402480170006008c8158020807b00040028027036a073c143823c80430004013802d000a05cc069802a800f009c0324005804e01940108027000e0012010c0030ba21a2401082350766040c0b3836b01320afc8d381d68043009c0038161006e009400080270092005c815802080570004035802a8077) (ReplayFast.packedGroup 4 0x600b8011000a00040378ffd03150006043801100263b4c00f81050d2a005c1d78653003600048f64017803e021c34a8419003a006400b400186920004064401d803a0012009c011002600a400b82948053021c00c4017803e1a5420c801100e5004e00b801f0022001434a91ed0b0208dc7bd89850025005e00f8105010e004434a907f0e3e1ac41b282370b020b147cf4013839e024c0a84011803e0b74009802b003e0014008802f0162014400b8759046e09bc3a74017800a004401780b100a200a43ac82690ea200840d580168057007c1da802b00270a6c009805e8057007c1da831d00220e9435a80050d2a15b422980b100a21d743ac85e70e821cec39a8745005a21d4036874b06b61d3c131826d005500b637686e50eb61d7c176837900571d340248750803f15b42298031006604ec0138011000600b435a8037016201443ae875900721bb4372802b0eb61d7c30786550cea1d0439d87350e8a0eac1bc874d0ea20be400f40398276004402880b1000a05843ab84a1202207ca01bc033004e00140b08395005d00b6019813b004e00140b08395005a00ba019c027006600140b08037010e00e201bc03300060782019c027007611d40b08019006e133c0194037806e058201dc031004e0584002803b0062138201dc2a50536)) (q (ReplayFast.packedGroup 2 0x26097817f0046005421282a507c2429c4c780590a35001e00085cb000e00940bf4007800600042e580090045000e00080070b960094001800e800f009401380068003009c00280110002004c01a800d0369004e0028295054a0a6c01185af048e02ac3e287590042010405f40018022021c00080190529) (ReplayFast.packedGroup 1 0x2700ca002c0138005219a009c0038003000200fc0118087099e009400492172225))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27977 : (runProg 6 (evenMask 217) (s27977,get4 s27977 0) p27977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h70 h72 h74 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s27977 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),(R Z5954 u70 70),(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168),Z6853,(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168),(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u168 168)⟩,⟨(R u121 Z2939 121),Z7441,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z450 65),Z5127,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1234,Z6166,Z1234,Z1234⟩,⟨Z2401,(R Z6956 u70 70),Z2401,Z2401⟩,⟨Z3192,Z7634,Z3192,Z3192⟩⟩,⟨⟨Z701,Z5441,Z701,Z701⟩,⟨(R u91 Z1429 91),(R Z6526 u119 119),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2588 u98 98),Z7077,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3508,Z7784,Z3508,Z3508⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z5736,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u91 Z1585 91),(R Z6728 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2800 u102 102) u117 117),Z7306,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4880 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1109,(R Z6022 u119 119),Z1109,Z1109⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6878,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2978 121),Z7476,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z555 91),Z5187,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6318,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2442 44),(R Z6988 u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3233,Z7663,Z3233,Z3233⟩⟩,⟨⟨Z753,Z5503,Z753,Z753⟩,⟨Z1502,Z6614,Z1502,Z1502⟩,⟨(R Z2645 u119 119),Z7112,(R Z2645 u119 119),(R Z2645 u119 119)⟩,⟨Z3620,Z7809,Z3620,Z3620⟩⟩,⟨⟨Z933,(R Z5764 u36 36),Z933,Z933⟩,⟨Z1634,Z6765,Z1634,Z1634⟩,⟨Z2861,Z7348,Z2861,Z2861⟩,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R (R Z4902 u8 8) u72 72),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R Z1147 u70 70),(R Z6070 u70 70),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R Z6899 u70 70) u119 119),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u44 Z3072 44),Z7506,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5333,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1377 27),Z6386,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2464,(R Z7015 u70 70),Z2464,Z2464⟩,⟨Z3270,Z7697,Z3270,Z3270⟩⟩,⟨⟨Z804,(R Z5557 u42 42),Z804,Z804⟩,⟨Z1518,(R Z6665 u119 119),Z1518,Z1518⟩,⟨Z2674,(R Z7143 u119 119),Z2674,Z2674⟩,⟨Z3876,Z7841,Z3876,Z3876⟩⟩,⟨⟨Z1004,(R Z5793 u42 42),Z1004,Z1004⟩,⟨Z1654,Z6787,Z1654,Z1654⟩,⟨Z2877,Z7385,Z2877,Z2877⟩,(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),Z5074,(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨Z1202,(R Z6098 u70 70),Z1202,Z1202⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),(R Z6935 u70 70),(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z3144 121),Z7542,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z677 10),(R Z5383 u42 42),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1396 27),Z6472,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2516 121),Z7053,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3294,Z7722,Z3294,Z3294⟩⟩,⟨⟨Z830,Z5656,Z830,Z830⟩,⟨Z1547,(R Z6704 u119 119),Z1547,Z1547⟩,⟨Z2698,Z7166,Z2698,Z2698⟩,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z1030,Z5851,Z1030,Z1030⟩,⟨(R (R Z1865 u98 98) u108 108),Z6818,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2908 u119 119),Z7408,(R Z2908 u119 119),(R Z2908 u119 119)⟩,(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1096 21),Z5969,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6859,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2943 121),Z7455,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z5148 u36 36) u42 42),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1248 u72 72),Z6240,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2407 u39 39) u175 175),(R Z6973 u70 70),(R (R Z2407 u39 39) u175 175),(R (R Z2407 u39 39) u175 175)⟩,⟨Z3198,Z7639,Z3198,Z3198⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z5460,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u21 Z1455 21),Z6570,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2592 u98 98),Z7081,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3534,Z7790,Z3534,Z3534⟩⟩,⟨⟨Z918,Z5749,Z918,Z918⟩,⟨(R u91 Z1592 91),Z6733,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z7318 u119 119),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4887 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1113,(R Z6031 u70 70),Z1113,Z1113⟩,⟨Z2196,(R Z6883 u119 119),Z2196,Z2196⟩,⟨(R u121 Z2982 121),Z7480,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z5191,Z565,Z565⟩,⟨(R u10 Z1321 10),Z6340,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2446 44),(R Z7001 u70 70),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3253,Z7673,Z3253,Z3253⟩⟩,⟨⟨Z759,Z5508,Z759,Z759⟩,⟨Z1506,Z6619,Z1506,Z1506⟩,⟨Z2649,Z7119,Z2649,Z2649⟩,⟨Z3776,(R Z7813 u119 119),Z3776,Z3776⟩⟩,⟨⟨(R u27 Z945 27),(R Z5772 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z6771,Z1641,Z1641⟩,⟨Z2865,Z7362,Z2865,Z2865⟩,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z4914,Z181,Z181⟩,⟨Z1158,(R Z6082 u70 70),Z1158,Z1158⟩,⟨(R u37 Z2284 37),(R Z6920 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3096,(R Z7510 u119 119),Z3096,Z3096⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z5339,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u91 Z1381 91),Z6392,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2471,(R (R Z7025 u70 70) u119 119),Z2471,Z2471⟩,⟨Z3274,Z7702,Z3274,Z3274⟩⟩,⟨⟨Z810,Z5591,Z810,Z810⟩,⟨Z1528,Z6688,Z1528,Z1528⟩,⟨Z2679,Z7148,Z2679,Z2679⟩,⟨Z3883,Z7847,Z3883,Z3883⟩⟩,⟨⟨Z1013,(R Z5803 u42 42),Z1013,Z1013⟩,⟨Z1658,(R Z6791 u119 119),Z1658,Z1658⟩,⟨Z2896,(R Z7390 u119 119),Z2896,Z2896⟩,(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),Z5084,(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z1210,Z6122,Z1210,Z1210⟩,⟨Z2374,(R Z6941 u70 70),Z2374,Z2374⟩,⟨Z3169,Z7552,Z3169,Z3169⟩⟩,⟨⟨Z681,Z5405,Z681,Z681⟩,⟨(R u27 Z1401 27),(R Z6485 u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u34 Z2551 34),Z7060,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3303,Z7726,Z3303,Z3303⟩⟩,⟨⟨(R u65 Z859 65),(R Z5668 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,(R Z6710 u119 119),Z1551,Z1551⟩,⟨(R u37 Z2714 37),(R Z7170 u119 119),(R u37 Z2714 37),(R u37 Z2714 37)⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z1034,Z5857,Z1034,Z1034⟩,⟨(R (R Z1870 u98 98) u108 108),Z6825,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u57 Z2918 57),Z7425,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4844 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4869 u8 8) u42 42) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1100 21),Z5994,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z6869,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨(R u57 Z2948 57),Z7462,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z512,(R Z5154 u36 36),Z512,Z512⟩,⟨(R Z1252 u72 72),Z6276,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2431 u109 109),(R Z6978 u70 70),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3202,Z7652,Z3202,Z3202⟩⟩,⟨⟨Z728,(R (R Z5464 u36 36) u42 42),Z728,Z728⟩,⟨Z1483,(R Z6593 u119 119),Z1483,Z1483⟩,⟨Z2600,Z7087,Z2600,Z2600⟩,⟨Z3572,(R Z7794 u119 119),Z3572,Z3572⟩⟩,⟨⟨Z924,(R (R Z5754 u36 36) u42 42),Z924,Z924⟩,⟨Z1603,Z6739,Z1603,Z1603⟩,⟨Z2813,Z7337,Z2813,Z2813⟩,(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4891 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,(R Z6044 u70 70),Z1132,Z1132⟩,⟨(R Z2221 u108 108),(R Z6889 u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7484 u119 119),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u44 Z583 44),(R Z5274 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1344,Z6358,Z1344,Z1344⟩,⟨Z2450,(R Z7006 u70 70),Z2450,Z2450⟩,⟨(R Z3262 u119 119),Z7677,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z765,(R (R Z5542 u36 36) u42 42),Z765,Z765⟩,⟨Z1510,(R Z6624 u119 119),Z1510,Z1510⟩,⟨Z2656,Z7124,Z2656,Z2656⟩,⟨Z3841,(R Z7817 u119 119),Z3841,Z3841⟩⟩,⟨⟨(R u91 Z977 91),(R Z5776 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,Z6776,Z1646,Z1646⟩,⟨Z2869,Z7371,Z2869,Z2869⟩,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5012 u36 36) u42 42),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1182,(R Z6087 u70 70),Z1182,Z1182⟩,⟨(R u37 Z2291 37),(R Z6926 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3102 u108 108),Z7519,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5352,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1387 91),Z6450,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2481,(R (R Z7029 u70 70) u119 119),Z2481,Z2481⟩,⟨Z3278,Z7708,Z3278,Z3278⟩⟩,⟨⟨Z819,Z5604,Z819,Z819⟩,⟨Z1534,Z6692,Z1534,Z1534⟩,⟨Z2687,Z7158,Z2687,Z2687⟩,(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z1019,Z5828,Z1019,Z1019⟩,⟨(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163),Z6797,(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163),(R (R (R (R Z1788 u33 33) u36 36) u39 39) u163 163)⟩,⟨Z2900,Z7396,Z2900,Z2900⟩,(R (R (R Z4829 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u103 Z346 103),Z5091,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1219,Z6138,Z1219,Z1219⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z6945 u70 70),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3177,Z7556,Z3177,Z3177⟩⟩,⟨⟨Z685,Z5412,Z685,Z685⟩,⟨(R u91 Z1421 91),Z6504,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u34 Z2560 34),Z7065,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3313,(R Z7732 u119 119),Z3313,Z3313⟩⟩,⟨⟨Z884,(R Z5713 u36 36),Z884,Z884⟩,⟨(R u27 Z1560 27),(R Z6717 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2774 u38 38) u182 182),Z7295,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z1038,Z5870,Z1038,Z1038⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6831,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2931 121),Z7430,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4848 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z4874 u8 8) u42 42) u72 72),(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨(R u21 Z1104 21),Z6016,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6873,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2974 121),(R Z7466 u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z5161 u42 42),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6296,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2438,(R Z6983 u70 70),Z2438,Z2438⟩,⟨Z3206,(R Z7658 u119 119),Z3206,Z3206⟩⟩,⟨⟨Z747,(R Z5470 u36 36),Z747,Z747⟩,⟨(R Z1498 u85 85),Z6609,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2630,Z7092,Z2630,Z2630⟩,⟨Z3595,Z7805,Z3595,Z3595⟩⟩,⟨⟨Z929,(R (R Z5758 u36 36) u42 42),Z929,Z929⟩,⟨Z1622,Z6744,Z1622,Z1622⟩,⟨(R (R Z2829 u39 39) u183 183),Z7342,(R (R Z2829 u39 39) u183 183),(R (R Z2829 u39 39) u183 183)⟩,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z4898 u8 8) u72 72),Z141,Z141⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z6060 u70 70),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u44 Z2233 44),(R Z6895 u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7488 u119 119),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5309,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1357 u74 74),Z6377,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2454 44),(R Z7011 u70 70),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3266,Z7681,Z3266,Z3266⟩⟩,⟨⟨Z776,(R Z5547 u36 36),Z776,Z776⟩,⟨Z1514,Z6657,Z1514,Z1514⟩,⟨Z2665,Z7139,Z2665,Z2665⟩,⟨Z3864,Z7837,Z3864,Z3864⟩⟩,⟨⟨Z989,(R Z5783 u36 36),Z989,Z989⟩,⟨Z1650,Z6781,Z1650,Z1650⟩,⟨Z2873,(R Z7375 u119 119),Z2873,Z2873⟩,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5021 u42 42),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1198 u85 85) u119 119),(R (R Z6093 u70 70) u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2345,(R (R Z6930 u70 70) u119 119),Z2345,Z2345⟩,⟨(R u57 Z3112 57),Z7535,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z672 10),(R Z5377 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1391 91),Z6462,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2485,(R Z7033 u70 70),Z2485,Z2485⟩,⟨Z3282,Z7718,Z3282,Z3282⟩⟩,⟨⟨Z826,Z5636,Z826,Z826⟩,⟨Z1539,Z6697,Z1539,Z1539⟩,⟨Z2692,Z7162,Z2692,Z2692⟩,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z1026,Z5847,Z1026,Z1026⟩,⟨Z1850,Z6802,Z1850,Z1850⟩,⟨Z2904,Z7403,Z2904,Z2904⟩,(R (R Z4835 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z5110,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1228,Z6158,Z1228,Z1228⟩,⟨Z2389,(R Z6951 u70 70),Z2389,Z2389⟩,⟨Z3181,Z7560,Z3181,Z3181⟩⟩,⟨⟨(R u10 Z689 10),Z5426,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1425 91),Z6522,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2574,Z7071,Z2574,Z2574⟩,⟨Z3339,Z7773,Z3339,Z3339⟩⟩,⟨⟨Z898,(R Z5723 u42 42),Z898,Z898⟩,⟨(R u27 Z1571 27),(R Z6723 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2779 u38 38) u182 182),Z7301,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u21 Z1043 21),Z5894,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6836,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2935 121),Z7436,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4856 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),Z5957,(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168),(R Z6854 u119 119),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u168 168)⟩,⟨(R u121 Z2940 121),(R Z7442 u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z455 u74 74),(R Z5128 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1236,Z6233,Z1236,Z1236⟩,⟨(R (R Z2403 u39 39) u175 175),(R (R Z6957 u70 70) u119 119),(R (R Z2403 u39 39) u175 175),(R (R Z2403 u39 39) u175 175)⟩,⟨Z3193,Z7635,Z3193,Z3193⟩⟩,⟨⟨Z707,Z5443,Z707,Z707⟩,⟨(R u91 Z1430 91),Z6530,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2589,Z7078,Z2589,Z2589⟩,⟨Z3509,(R Z7785 u119 119),Z3509,Z3509⟩⟩,⟨⟨Z910,Z5737,Z910,Z910⟩,⟨(R u91 Z1586 91),(R (R Z6729 u70 70) u119 119),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2801 u117 117),Z7312,(R Z2801 u117 117),(R Z2801 u117 117)⟩,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4882 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,Z6026,Z1110,Z1110⟩,⟨Z2170,Z6880,Z2170,Z2170⟩,⟨(R u121 Z2979 121),(R Z7477 u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),Z5188,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6325,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2443,(R Z6989 u70 70),Z2443,Z2443⟩,⟨Z3234,Z7664,Z3234,Z3234⟩⟩,⟨⟨Z754,Z5505,Z754,Z754⟩,⟨Z1503,Z6616,Z1503,Z1503⟩,⟨(R Z2646 u119 119),Z7115,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3724,(R Z7810 u119 119),Z3724,Z3724⟩⟩,⟨⟨Z934,(R Z5765 u36 36),Z934,Z934⟩,⟨Z1635,Z6767,Z1635,Z1635⟩,⟨Z2862,Z7349,Z2862,Z2862⟩,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R Z4903 u8 8) u72 72),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1148,(R Z6071 u70 70),Z1148,Z1148⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R Z6900 u70 70),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨Z3074,Z7507,Z3074,Z3074⟩⟩,⟨⟨Z621,Z5334,Z621,Z621⟩,⟨(R u91 Z1378 91),Z6387,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2465,(R Z7022 u70 70),Z2465,Z2465⟩,⟨Z3271,Z7699,Z3271,Z3271⟩⟩,⟨⟨Z806,Z5569,Z806,Z806⟩,⟨Z1519,(R Z6668 u119 119),Z1519,Z1519⟩,⟨Z2676,Z7144,Z2676,Z2676⟩,⟨Z3879,(R Z7842 u119 119),Z3879,Z3879⟩⟩,⟨⟨Z1005,(R Z5796 u42 42),Z1005,Z1005⟩,⟨Z1655,Z6788,Z1655,Z1655⟩,⟨Z2878,(R Z7386 u119 119),Z2878,Z2878⟩,(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R Z5078 u36 36),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨Z1205,Z6113,Z1205,Z1205⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R Z6937 u70 70),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7543,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u10 Z678 10),(R Z5387 u42 42),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1397 27),Z6474,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2529 121),Z7056,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3298,Z7723,Z3298,Z3298⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5659,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1548,Z6706,Z1548,Z1548⟩,⟨Z2699,Z7167,Z2699,Z2699⟩,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z1031,Z5852,Z1031,Z1031⟩,⟨(R (R Z1866 u98 98) u108 108),Z6821,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2909 u119 119),(R Z7409 u119 119),(R Z2909 u119 119),(R Z2909 u119 119)⟩,(R (R (R Z4840 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1097 21),Z5973,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u103 Z2042 103),Z6860,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u121 Z2944 121),Z7457,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z5149 u36 36),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1249,Z6246,Z1249,Z1249⟩,⟨(R u103 Z2416 103),(R Z6974 u70 70),(R u103 Z2416 103),(R u103 Z2416 103)⟩,⟨Z3199,Z7640,Z3199,Z3199⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5461,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u21 Z1461 21),Z6586,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2593 u98 98),Z7083,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3563,Z7791,Z3563,Z3563⟩⟩,⟨⟨Z920,Z5750,Z920,Z920⟩,⟨(R u91 Z1596 91),Z6734,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2805 u102 102),Z7332,(R Z2805 u102 102),(R Z2805 u102 102)⟩,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4888 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z6038 u70 70),Z1114,Z1114⟩,⟨(R Z2217 u108 108),(R Z6885 u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7481 u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z576 10),Z5192,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u10 Z1324 10),(R Z6341 u119 119),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2447 44),(R Z7003 u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3258 u119 119),Z7674,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z760,(R Z5532 u36 36),Z760,Z760⟩,⟨Z1507,Z6620,Z1507,Z1507⟩,⟨Z2651,Z7120,Z2651,Z2651⟩,⟨Z3828,Z7814,Z3828,Z3828⟩⟩,⟨⟨(R u91 Z967 91),(R Z5773 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,Z6773,Z1642,Z1642⟩,⟨Z2866,Z7364,Z2866,Z2866⟩,(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z4923,Z182,Z182⟩,⟨(R u21 Z1163 21),(R Z6084 u70 70),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z2285 37),(R Z6921 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3099 u108 108),Z7513,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z5340,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u91 Z1383 91),(R Z6393 u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2475,(R Z7026 u70 70),Z2475,Z2475⟩,⟨Z3275,Z7704,Z3275,Z3275⟩⟩,⟨⟨Z813,Z5594,Z813,Z813⟩,⟨Z1530,Z6689,Z1530,Z1530⟩,⟨Z2680,Z7149,Z2680,Z2680⟩,⟨(R (R Z4733 u8 8) u72 72),(R Z7851 u119 119),(R (R Z4733 u8 8) u72 72),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨Z1014,(R Z5812 u42 42),Z1014,Z1014⟩,⟨Z1765,Z6792,Z1765,Z1765⟩,⟨Z2897,Z7391,Z2897,Z2897⟩,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),Z5085,(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z1212,Z6125,Z1212,Z1212⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z6942 u70 70),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3172,Z7553,Z3172,Z3172⟩⟩,⟨⟨(R u10 Z682 10),Z5408,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1402 27),(R Z6486 u119 119),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u34 Z2553 34),Z7062,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3306,Z7727,Z3306,Z3306⟩⟩,⟨⟨(R u65 Z866 65),Z5691,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,(R Z6713 u70 70),Z1552,Z1552⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7171,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,(R (R (R Z4759 u8 8) u42 42) u72 72)⟩,⟨⟨Z1035,Z5863,Z1035,Z1035⟩,⟨(R u37 Z1885 37),Z6826,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2927 57),Z7426,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4845 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4870 u8 8) u42 42) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1101 21),Z5997,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2093 121),Z6870,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),Z7463,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z5156 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1253 u72 72),Z6282,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2435,(R Z6979 u70 70),Z2435,Z2435⟩,⟨Z3203,Z7654,Z3203,Z3203⟩⟩,⟨⟨Z732,(R Z5465 u36 36),Z732,Z732⟩,⟨(R Z1494 u85 85),(R Z6594 u119 119),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2606,Z7089,Z2606,Z2606⟩,⟨Z3574,(R Z7796 u119 119),Z3574,Z3574⟩⟩,⟨⟨Z925,(R (R Z5755 u36 36) u42 42),Z925,Z925⟩,⟨Z1606,Z6740,Z1606,Z1606⟩,⟨Z2815,Z7338,Z2815,Z2815⟩,(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4893 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,(R Z6046 u70 70),Z1134,Z1134⟩,⟨Z2222,(R Z6890 u70 70),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7485,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z596,(R Z5278 u42 42),Z596,Z596⟩,⟨(R Z1354 u74 74),Z6366,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2451,(R (R Z7007 u70 70) u119 119),Z2451,Z2451⟩,⟨(R Z3263 u119 119),Z7678,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z771,(R Z5544 u36 36),Z771,Z771⟩,⟨Z1511,Z6625,Z1511,Z1511⟩,⟨Z2658,Z7125,Z2658,Z2658⟩,⟨Z3859,Z7833,Z3859,Z3859⟩⟩,⟨⟨(R u91 Z980 91),(R Z5779 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,(R Z6777 u119 119),Z1647,Z1647⟩,⟨Z2870,Z7372,Z2870,Z2870⟩,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5013 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1195 u85 85),(R Z6088 u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2329,(R Z6927 u70 70),Z2329,Z2329⟩,⟨(R Z3103 u108 108),(R Z7520 u119 119),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5361,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1388 91),Z6452,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2482 u108 108),(R Z7030 u70 70),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3279,Z7709,Z3279,Z3279⟩⟩,⟨⟨Z822,Z5606,Z822,Z822⟩,⟨Z1536,(R Z6693 u119 119),Z1536,Z1536⟩,⟨Z2688,Z7159,Z2688,Z2688⟩,(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z1021,Z5829,Z1021,Z1021⟩,⟨Z1799,Z6798,Z1799,Z1799⟩,⟨Z2901,Z7399,Z2901,Z2901⟩,(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5100,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1224 u8 8) u152 152),Z6145,(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z6947 u70 70),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3178,Z7557,Z3178,Z3178⟩⟩,⟨⟨Z686,(R Z5421 u36 36),Z686,Z686⟩,⟨(R u91 Z1422 91),Z6509,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2563,(R Z7066 u119 119),Z2563,Z2563⟩,⟨Z3314,Z7770,Z3314,Z3314⟩⟩,⟨⟨Z888,(R Z5714 u36 36),Z888,Z888⟩,⟨(R u27 Z1564 27),(R Z6719 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2776 u38 38) u182 182),Z7296,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1039,Z5871,Z1039,Z1039⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6833,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2932 121),Z7431,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R Z4875 u8 8) u42 42) u72 72),Z88,Z88⟩,⟨(R u21 Z1105 21),Z6018,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6875,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2975 121),Z7467,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z5162 u42 42),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6302,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2439,(R Z6984 u70 70),Z2439,Z2439⟩,⟨Z3207,Z7659,Z3207,Z3207⟩⟩,⟨⟨Z749,Z5490,Z749,Z749⟩,⟨(R Z1499 u85 85),Z6610,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2641 u119 119),(R Z7093 u119 119),(R Z2641 u119 119),(R Z2641 u119 119)⟩,⟨Z3614,(R Z7806 u119 119),Z3614,Z3614⟩⟩,⟨⟨Z930,(R (R Z5760 u36 36) u42 42),Z930,Z930⟩,⟨Z1626,Z6745,Z1626,Z1626⟩,⟨(R (R Z2830 u39 39) u183 183),Z7344,(R (R Z2830 u39 39) u183 183),(R (R Z2830 u39 39) u183 183)⟩,(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R Z4899 u8 8) u72 72),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z6066 u70 70),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u44 Z2242 44),(R Z6896 u70 70),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3052,Z7501,Z3052,Z3052⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5313,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1358 u74 74),Z6378,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2455,(R Z7012 u70 70),Z2455,Z2455⟩,⟨Z3267,(R Z7683 u119 119),Z3267,Z3267⟩⟩,⟨⟨Z777,(R Z5548 u36 36),Z777,Z777⟩,⟨Z1515,Z6659,Z1515,Z1515⟩,⟨(R (R Z2668 u36 36) u180 180),Z7140,(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩,⟨Z3873,(R Z7838 u119 119),Z3873,Z3873⟩⟩,⟨⟨Z993,(R Z5784 u36 36),Z993,Z993⟩,⟨Z1651,Z6782,Z1651,Z1651⟩,⟨Z2874,Z7376,Z2874,Z2874⟩,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5022 u42 42),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1199 u119 119),(R (R Z6094 u70 70) u119 119),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),(R Z6931 u70 70),(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u57 Z3124 57),Z7536,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z673,(R Z5378 u36 36),Z673,Z673⟩,⟨(R u91 Z1393 91),Z6469,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2486 u108 108),(R (R Z7034 u70 70) u119 119),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3284,Z7719,Z3284,Z3284⟩⟩,⟨⟨(R Z827 u72 72),Z5637,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1540,Z6700,Z1540,Z1540⟩,⟨Z2695,Z7163,Z2695,Z2695⟩,(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z1027,Z5848,Z1027,Z1027⟩,⟨Z1851,Z6803,Z1851,Z1851⟩,⟨Z2905,Z7405,Z2905,Z2905⟩,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z5115,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1229,Z6160,Z1229,Z1229⟩,⟨Z2392,(R Z6953 u70 70),Z2392,Z2392⟩,⟨Z3182,(R Z7562 u119 119),Z3182,Z3182⟩⟩,⟨⟨(R u10 Z690 10),Z5428,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1426 91),Z6523,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2580,Z7073,Z2580,Z2580⟩,⟨Z3341,(R Z7774 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R Z5724 u42 42),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R u27 Z1572 27),(R Z6725 u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2790,Z7303,Z2790,Z2790⟩,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u21 Z1051 21),Z5918,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R u103 Z2009 103) u119 119),(R Z6837 u119 119),(R (R u103 Z2009 103) u119 119),(R (R u103 Z2009 103) u119 119)⟩,⟨(R u121 Z2936 121),Z7438,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4857 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z5958,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168),Z6857,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u168 168)⟩,⟨(R u121 Z2941 121),Z7443,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z460 10),Z5135,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1242,Z6234,Z1242,Z1242⟩,⟨(R (R Z2404 u39 39) u175 175),(R Z6958 u70 70),(R (R Z2404 u39 39) u175 175),(R (R Z2404 u39 39) u175 175)⟩,⟨Z3195,Z7637,Z3195,Z3195⟩⟩,⟨⟨Z713,Z5452,Z713,Z713⟩,⟨Z1446,Z6532,Z1446,Z1446⟩,⟨(R Z2590 u98 98),Z7079,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3510,Z7788,Z3510,Z3510⟩⟩,⟨⟨Z913,Z5747,Z913,Z913⟩,⟨(R u91 Z1590 91),(R Z6730 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2802 u102 102) u117 117),Z7314,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4885 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R Z6029 u70 70),Z1111,Z1111⟩,⟨(R u44 Z2175 44),(R Z6881 u119 119),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2980 121),Z7478,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z558 91),Z5189,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6333,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2444,(R (R Z6990 u70 70) u119 119),Z2444,Z2444⟩,⟨Z3236,(R Z7665 u119 119),Z3236,Z3236⟩⟩,⟨⟨Z755,Z5506,Z755,Z755⟩,⟨Z1504,Z6617,Z1504,Z1504⟩,⟨Z2647,(R Z7116 u119 119),Z2647,Z2647⟩,⟨Z3760,Z7811,Z3760,Z3760⟩⟩,⟨⟨Z935,(R Z5767 u36 36),Z935,Z935⟩,⟨Z1636,Z6768,Z1636,Z1636⟩,⟨Z2863,(R Z7351 u119 119),Z2863,Z2863⟩,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z176,Z4906,Z176,Z176⟩,⟨(R u21 Z1151 21),(R Z6072 u70 70),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z2278 37),(R Z6917 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3089,Z7508,Z3089,Z3089⟩⟩,⟨⟨Z634,Z5335,Z634,Z634⟩,⟨(R u91 Z1379 91),Z6388,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2469,(R Z7023 u70 70),Z2469,Z2469⟩,⟨Z3272,Z7700,Z3272,Z3272⟩⟩,⟨⟨Z807,Z5582,Z807,Z807⟩,⟨Z1520,Z6678,Z1520,Z1520⟩,⟨Z2677,Z7146,Z2677,Z2677⟩,⟨Z3880,(R Z7844 u119 119),Z3880,Z3880⟩⟩,⟨⟨Z1008,(R Z5798 u42 42),Z1008,Z1008⟩,⟨Z1656,Z6789,Z1656,Z1656⟩,⟨Z2879,Z7387,Z2879,Z2879⟩,(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R Z5079 u42 42),Z300,Z300⟩,⟨Z1206,Z6114,Z1206,Z1206⟩,⟨Z2367,(R Z6938 u70 70),Z2367,Z2367⟩,⟨Z3158,(R Z7544 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z679,Z5403,Z679,Z679⟩,⟨(R u27 Z1398 27),Z6478,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7057,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3300,Z7724,Z3300,Z3300⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5661,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1549,Z6708,Z1549,Z1549⟩,⟨(R u37 Z2703 37),(R Z7168 u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z1032,Z5853,Z1032,Z1032⟩,⟨(R Z1867 u98 98),Z6823,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2910 u119 119),Z7410,(R Z2910 u119 119),(R Z2910 u119 119)⟩,(R (R Z4842 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1098 21),Z5975,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2054,(R Z6861 u119 119),Z2054,Z2054⟩,⟨(R u121 Z2945 121),Z7458,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z5150 u36 36),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1250 u72 72),Z6262,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u103 Z2417 103),(R Z6976 u70 70),(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨Z3200,(R Z7641 u119 119),Z3200,Z3200⟩⟩,⟨⟨Z724,Z5462,Z724,Z724⟩,⟨Z1470,Z6587,Z1470,Z1470⟩,⟨Z2594,Z7084,Z2594,Z2594⟩,⟨Z3564,(R Z7792 u119 119),Z3564,Z3564⟩⟩,⟨⟨Z921,Z5751,Z921,Z921⟩,⟨(R u91 Z1597 91),Z6736,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2808,Z7334,Z2808,Z2808⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4889 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,(R Z6040 u70 70),Z1115,Z1115⟩,⟨(R Z2219 u108 108),(R Z6886 u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7482,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5248 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u10 Z1327 10),Z6354,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u44 Z2448 44),(R Z7004 u70 70),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R Z3259 u119 119),Z7675,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z761,Z5540,Z761,Z761⟩,⟨Z1508,(R Z6621 u119 119),Z1508,Z1508⟩,⟨Z2652,Z7122,Z2652,Z2652⟩,⟨Z3835,(R Z7815 u119 119),Z3835,Z3835⟩⟩,⟨⟨(R u91 Z971 91),(R Z5774 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,Z6774,Z1643,Z1643⟩,⟨Z2867,Z7367,Z2867,Z2867⟩,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,(R Z4957 u42 42),Z183,Z183⟩,⟨(R u21 Z1164 21),(R Z6085 u70 70),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2287 37),(R Z6923 u70 70),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3100,Z7514,Z3100,Z3100⟩⟩,⟨⟨(R Z665 u69 69),Z5341,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),(R Z6394 u119 119),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2476,(R Z7027 u70 70),Z2476,Z2476⟩,⟨Z3276,Z7706,Z3276,Z3276⟩⟩,⟨⟨Z815,Z5596,Z815,Z815⟩,⟨Z1532,Z6690,Z1532,Z1532⟩,⟨Z2685,(R Z7150 u119 119),Z2685,Z2685⟩,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1016,(R Z5813 u42 42),Z1016,Z1016⟩,⟨(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163),Z6794,(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163),(R (R (R (R Z1786 u33 33) u36 36) u39 39) u163 163)⟩,⟨Z2898,Z7394,Z2898,Z2898⟩,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z326 u5 5) u39 39) u135 135),Z5089,(R (R (R Z326 u5 5) u39 39) u135 135),(R (R (R Z326 u5 5) u39 39) u135 135)⟩,⟨Z1214,Z6134,Z1214,Z1214⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z6943 u70 70),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3173,Z7554,Z3173,Z3173⟩⟩,⟨⟨(R u10 Z683 10),Z5409,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1403 27),Z6490,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2554,Z7063,Z2554,Z2554⟩,⟨Z3309,Z7729,Z3309,Z3309⟩⟩,⟨⟨(R Z878 u85 85),Z5703,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1558 27),(R Z6715 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2753,(R Z7172 u119 119),Z2753,Z2753⟩,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1036,Z5865,Z1036,Z1036⟩,⟨(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u165 165),(R Z6827 u119 119),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u165 165),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u165 165)⟩,⟨(R u57 Z2929 57),Z7428,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z4872 u8 8) u42 42) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1102 21),Z5998,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2100 121),Z6871,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),Z7464,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z5158 u42 42),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1254,(R Z6285 u119 119),Z1254,Z1254⟩,⟨(R u44 Z2436 44),(R (R Z6980 u70 70) u119 119),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3204,Z7655,Z3204,Z3204⟩⟩,⟨⟨Z733,(R Z5466 u36 36),Z733,Z733⟩,⟨(R Z1495 u85 85),Z6605,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2613,Z7090,Z2613,Z2613⟩,⟨Z3579,Z7803,Z3579,Z3579⟩⟩,⟨⟨Z926,(R (R Z5756 u36 36) u42 42),Z926,Z926⟩,⟨Z1620,Z6742,Z1620,Z1620⟩,⟨Z2824,Z7339,Z2824,Z2824⟩,(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4894 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1136,(R Z6054 u70 70),Z1136,Z1136⟩,⟨(R u44 Z2229 44),(R Z6892 u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7486 u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z608,Z5297,Z608,Z608⟩,⟨Z1355,Z6369,Z1355,Z1355⟩,⟨(R u44 Z2452 44),(R Z7008 u70 70),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3264,Z7679,Z3264,Z3264⟩⟩,⟨⟨Z773,(R Z5545 u36 36),Z773,Z773⟩,⟨Z1512,Z6626,Z1512,Z1512⟩,⟨Z2660,(R Z7126 u119 119),Z2660,Z2660⟩,⟨Z3860,(R Z7835 u119 119),Z3860,Z3860⟩⟩,⟨⟨(R u91 Z982 91),(R Z5780 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1648,Z6778,Z1648,Z1648⟩,⟨Z2871,Z7373,Z2871,Z2871⟩,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5014 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z6090 u70 70),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2333,(R Z6928 u70 70),Z2333,Z2333⟩,⟨(R u57 Z3106 57),Z7531,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z5373 u36 36) u42 42),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1389 91),Z6458,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2483 u108 108),(R Z7031 u70 70),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3280,(R Z7710 u119 119),Z3280,Z3280⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z5608 u36 36) u42 42),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1537,(R Z6694 u119 119),Z1537,Z1537⟩,⟨Z2689,Z7160,Z2689,Z2689⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z1022,Z5834,Z1022,Z1022⟩,⟨(R u103 Z1808 103),Z6800,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2902,Z7400,Z2902,Z2902⟩,(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨Z406,(R Z5105 u36 36),Z406,Z406⟩,⟨(R (R Z1225 u8 8) u152 152),Z6153,(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨Z2382,(R Z6948 u70 70),Z2382,Z2382⟩,⟨Z3179,Z7558,Z3179,Z3179⟩⟩,⟨⟨Z687,Z5424,Z687,Z687⟩,⟨(R u91 Z1423 91),Z6518,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2568,Z7068,Z2568,Z2568⟩,⟨Z3315,Z7771,Z3315,Z3315⟩⟩,⟨⟨Z894,(R Z5718 u42 42),Z894,Z894⟩,⟨(R u27 Z1565 27),(R Z6720 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2777 u38 38) u182 182),Z7298,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1040,Z5874,Z1040,Z1040⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6834,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2933 121),(R Z7432 u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4876 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,Z6020,Z1107,Z1107⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z6876 u119 119),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2976 121),Z7474,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z550 91),Z5183,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6313,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2440 44),(R Z6986 u70 70),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3211,Z7661,Z3211,Z3211⟩⟩,⟨⟨Z751,Z5491,Z751,Z751⟩,⟨Z1500,Z6612,Z1500,Z1500⟩,⟨(R Z2642 u119 119),Z7107,(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3616,Z7807,Z3616,Z3616⟩⟩,⟨⟨Z931,(R Z5761 u36 36),Z931,Z931⟩,⟨Z1629,(R Z6746 u119 119),Z1629,Z1629⟩,⟨Z2859,Z7345,Z2859,Z2859⟩,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R Z4900 u8 8) u72 72),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z6068 u70 70),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R Z6897 u70 70),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u44 Z3066 44),Z7503,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5322,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1362 27),Z6384,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2459,(R Z7013 u70 70),Z2459,Z2459⟩,⟨Z3268,(R Z7685 u119 119),Z3268,Z3268⟩⟩,⟨⟨(R Z800 u144 144),(R Z5552 u42 42),(R Z800 u144 144),(R Z800 u144 144)⟩,⟨Z1516,Z6660,Z1516,Z1516⟩,⟨(R (R Z2670 u36 36) u180 180),Z7141,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,⟨Z3874,Z7839,Z3874,Z3874⟩⟩,⟨⟨Z1001,(R Z5785 u36 36),Z1001,Z1001⟩,⟨Z1652,Z6784,Z1652,Z1652⟩,⟨Z2875,Z7383,Z2875,Z2875⟩,(R (R (R Z4817 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R Z5025 u42 42),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z6095 u70 70) u119 119),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R Z6932 u70 70),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u121 Z3132 121),Z7540,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z674,(R Z5379 u36 36),Z674,Z674⟩,⟨Z1394,Z6470,Z1394,Z1394⟩,⟨(R u57 Z2499 57),(R Z7035 u70 70),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3289 u192 192),Z7720,(R Z3289 u192 192),(R Z3289 u192 192)⟩⟩,⟨⟨(R Z828 u72 72),Z5639,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1544,(R Z6701 u119 119),Z1544,Z1544⟩,⟨Z2696,Z7164,Z2696,Z2696⟩,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z1028,Z5849,Z1028,Z1028⟩,⟨Z1854,(R Z6804 u119 119),Z1854,Z1854⟩,⟨(R Z2906 u119 119),Z7406,(R Z2906 u119 119),(R Z2906 u119 119)⟩,(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5116,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1231,(R Z6161 u119 119),Z1231,Z1231⟩,⟨Z2394,(R Z6954 u70 70),Z2394,Z2394⟩,⟨Z3184,Z7565,Z3184,Z3184⟩⟩,⟨⟨Z691,Z5431,Z691,Z691⟩,⟨(R u91 Z1427 91),Z6524,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2582,Z7074,Z2582,Z2582⟩,⟨Z3460,Z7775,Z3460,Z3460⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5734,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u91 Z1580 91),(R Z6726 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2792,Z7304,Z2792,Z2792⟩,(R (R Z4778 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),Z5930,(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨Z2011,Z6838,Z2011,Z2011⟩,⟨(R u121 Z2937 121),Z7439,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4858 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨Z1095,Z5959,Z1095,Z1095⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168),Z6858,(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u168 168)⟩,⟨(R u121 Z2942 121),Z7453,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z471 10),(R Z5138 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1245,Z6238,Z1245,Z1245⟩,⟨(R (R Z2406 u39 39) u175 175),(R Z6971 u70 70),(R (R Z2406 u39 39) u175 175),(R (R Z2406 u39 39) u175 175)⟩,⟨Z3196,Z7638,Z3196,Z3196⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5457,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1447,Z6569,Z1447,Z1447⟩,⟨(R Z2591 u98 98),(R Z7080 u119 119),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3515,(R Z7789 u119 119),Z3515,Z3515⟩⟩,⟨⟨Z914,Z5748,Z914,Z914⟩,⟨(R u91 Z1591 91),Z6732,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7315,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4886 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1112,(R Z6030 u70 70),Z1112,Z1112⟩,⟨(R u44 Z2179 44),Z6882,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2981 121),Z7479,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z5190,Z560,Z560⟩,⟨Z1307,Z6338,Z1307,Z1307⟩,⟨Z2445,(R Z6991 u70 70),Z2445,Z2445⟩,⟨Z3240,Z7666,Z3240,Z3240⟩⟩,⟨⟨Z758,Z5507,Z758,Z758⟩,⟨Z1505,Z6618,Z1505,Z1505⟩,⟨Z2648,Z7117,Z2648,Z2648⟩,⟨Z3763,Z7812,Z3763,Z3763⟩⟩,⟨⟨(R u27 Z941 27),(R Z5771 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z6770,Z1640,Z1640⟩,⟨Z2864,Z7352,Z2864,Z2864⟩,(R (R (R Z4804 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨Z177,(R Z4912 u42 42),Z177,Z177⟩,⟨(R u21 Z1152 21),(R Z6078 u70 70),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z2281 37),(R Z6918 u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3093,Z7509,Z3093,Z3093⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z5337,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u91 Z1380 91),Z6390,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2470,(R Z7024 u70 70),Z2470,Z2470⟩,⟨Z3273,Z7701,Z3273,Z3273⟩⟩,⟨⟨Z809,Z5587,Z809,Z809⟩,⟨Z1527,(R Z6682 u119 119),Z1527,Z1527⟩,⟨Z2678,Z7147,Z2678,Z2678⟩,⟨Z3881,(R Z7846 u119 119),Z3881,Z3881⟩⟩,⟨⟨Z1011,(R Z5799 u42 42),Z1011,Z1011⟩,⟨Z1657,Z6790,Z1657,Z1657⟩,⟨Z2881,Z7389,Z2881,Z2881⟩,(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),Z5083,(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z1208,Z6121,Z1208,Z1208⟩,⟨Z2371,(R Z6940 u70 70),Z2371,Z2371⟩,⟨Z3168,Z7545,Z3168,Z3168⟩⟩,⟨⟨Z680,Z5404,Z680,Z680⟩,⟨(R u27 Z1399 27),Z6482,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2541,Z7059,Z2541,Z2541⟩,⟨Z3302,(R Z7725 u119 119),Z3302,Z3302⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5665 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1550,(R Z6709 u119 119),Z1550,Z1550⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7169,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1033,Z5854,Z1033,Z1033⟩,⟨(R (R Z1868 u98 98) u108 108),Z6824,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),Z7423,(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R (R Z4843 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1099 21),Z5982,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2063 u72 72) u102 102),Z6862,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u57 Z2947 57),(R Z7459 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z5153 u36 36),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1251 u72 72),Z6269,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2425 103),(R Z6977 u70 70),(R u103 Z2425 103),(R u103 Z2425 103)⟩,⟨Z3201,Z7642,Z3201,Z3201⟩⟩,⟨⟨Z726,Z5463,Z726,Z726⟩,⟨Z1476,Z6590,Z1476,Z1476⟩,⟨Z2595,Z7086,Z2595,Z2595⟩,⟨Z3570,Z7793,Z3570,Z3570⟩⟩,⟨⟨Z922,(R (R Z5753 u36 36) u42 42),Z922,Z922⟩,⟨(R u91 Z1598 91),Z6737,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2811,Z7335,Z2811,Z2811⟩,(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4890 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1121,(R Z6042 u70 70),Z1121,Z1121⟩,⟨(R Z2220 u108 108),(R Z6887 u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7483,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5273 u36 36),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1329,Z6357,Z1329,Z1329⟩,⟨Z2449,(R Z7005 u70 70),Z2449,Z2449⟩,⟨Z3260,(R Z7676 u119 119),Z3260,Z3260⟩⟩,⟨⟨Z764,Z5541,Z764,Z764⟩,⟨Z1509,(R Z6622 u119 119),Z1509,Z1509⟩,⟨Z2654,Z7123,Z2654,Z2654⟩,⟨Z3837,Z7816,Z3837,Z3837⟩⟩,⟨⟨(R u91 Z973 91),(R Z5775 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1644,Z6775,Z1644,Z1644⟩,⟨Z2868,Z7369,Z2868,Z2868⟩,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5001,Z187,Z187⟩,⟨Z1180,(R Z6086 u70 70),Z1180,Z1180⟩,⟨(R u37 Z2290 37),(R Z6924 u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3101 u108 108),Z7517,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5350,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),Z6449,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2477,(R Z7028 u70 70),Z2477,Z2477⟩,⟨Z3277,Z7707,Z3277,Z3277⟩⟩,⟨⟨Z816,Z5601,Z816,Z816⟩,⟨Z1533,Z6691,Z1533,Z1533⟩,⟨Z2686,Z7151,Z2686,Z2686⟩,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1018,(R Z5816 u42 42),Z1018,Z1018⟩,⟨(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163),Z6795,(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163),(R (R (R (R Z1787 u33 33) u36 36) u39 39) u163 163)⟩,⟨Z2899,(R Z7395 u119 119),Z2899,Z2899⟩,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u103 Z345 103),Z5090,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1216,Z6137,Z1216,Z1216⟩,⟨(R Z2378 u109 109),(R (R Z6944 u70 70) u119 119),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3174,(R Z7555 u119 119),Z3174,Z3174⟩⟩,⟨⟨(R u10 Z684 10),Z5410,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1404 27),Z6502,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u34 Z2557 34),Z7064,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3312,(R Z7730 u119 119),Z3312,Z3312⟩⟩,⟨⟨Z883,(R (R Z5708 u36 36) u42 42),Z883,Z883⟩,⟨(R u27 Z1559 27),(R Z6716 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2771,Z7293,Z2771,Z2771⟩,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z1037,Z5869,Z1037,Z1037⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6830,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u121 Z2930 121),Z7429,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R (R Z4873 u8 8) u42 42) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1103 21),Z6014,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2106 121),(R Z6872 u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2973 121),Z7465,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z5160 u42 42),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6294,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2437,(R Z6981 u70 70),Z2437,Z2437⟩,⟨Z3205,Z7657,Z3205,Z3205⟩⟩,⟨⟨Z739,(R Z5468 u36 36),Z739,Z739⟩,⟨Z1496,Z6606,Z1496,Z1496⟩,⟨Z2623,Z7091,Z2623,Z2623⟩,⟨Z3589,Z7804,Z3589,Z3589⟩⟩,⟨⟨Z927,(R (R Z5757 u36 36) u42 42),Z927,Z927⟩,⟨Z1621,Z6743,Z1621,Z1621⟩,⟨(R (R Z2827 u39 39) u183 183),Z7340,(R (R Z2827 u39 39) u183 183),(R (R Z2827 u39 39) u183 183)⟩,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4895 u8 8) u72 72),Z139,Z139⟩,⟨Z1139,(R Z6058 u70 70),Z1139,Z1139⟩,⟨(R u44 Z2230 44),(R Z6893 u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7487,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z612 u74 74),Z5303,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1356 u74 74),Z6370,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2453 44),(R Z7010 u70 70),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3265,(R Z7680 u119 119),Z3265,Z3265⟩⟩,⟨⟨Z775,(R Z5546 u36 36),Z775,Z775⟩,⟨Z1513,Z6628,Z1513,Z1513⟩,⟨Z2662,Z7127,Z2662,Z2662⟩,⟨Z3861,Z7836,Z3861,Z3861⟩⟩,⟨⟨Z985,(R Z5781 u36 36),Z985,Z985⟩,⟨Z1649,Z6779,Z1649,Z1649⟩,⟨Z2872,Z7374,Z2872,Z2872⟩,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R Z5018 u36 36),Z191,Z191⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z6092 u70 70),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2339,(R Z6929 u70 70),Z2339,Z2339⟩,⟨(R u57 Z3111 57),Z7533,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z671,(R Z5376 u36 36),Z671,Z671⟩,⟨(R u91 Z1390 91),Z6461,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2484 u108 108),(R (R Z7032 u70 70) u119 119),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3281,Z7711,Z3281,Z3281⟩⟩,⟨⟨(R Z825 u72 72),(R Z5618 u42 42),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1538,(R Z6696 u119 119),Z1538,Z1538⟩,⟨Z2690,(R Z7161 u119 119),Z2690,Z2690⟩,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z1025,Z5844,Z1025,Z1025⟩,⟨(R Z1815 u97 97),Z6801,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2903,Z7402,Z2903,Z2903⟩,(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R Z5106 u42 42),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R (R Z1227 u8 8) u152 152),Z6154,(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,⟨Z2388,(R Z6950 u70 70),Z2388,Z2388⟩,⟨Z3180,(R Z7559 u119 119),Z3180,Z3180⟩⟩,⟨⟨(R u10 Z688 10),Z5425,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1424 91),Z6521,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2571,Z7070,Z2571,Z2571⟩,⟨Z3316,Z7772,Z3316,Z3316⟩⟩,⟨⟨Z896,(R Z5721 u42 42),Z896,Z896⟩,⟨(R u27 Z1570 27),(R Z6722 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2778 u38 38) u182 182),Z7299,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,(R (R (R Z4775 u8 8) u42 42) u72 72)⟩,⟨⟨Z1041,Z5890,Z1041,Z1041⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6835,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2934 121),Z7435,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4855 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z4879 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,(R Z6021 u119 119),Z1108,Z1108⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6877,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2977 121),Z7475,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z554 91),Z5184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6317,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2441 44),(R Z6987 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3219,Z7662,Z3219,Z3219⟩⟩,⟨⟨Z752,Z5493,Z752,Z752⟩,⟨Z1501,Z6613,Z1501,Z1501⟩,⟨Z2644,Z7110,Z2644,Z2644⟩,⟨Z3619,Z7808,Z3619,Z3619⟩⟩,⟨⟨Z932,(R Z5763 u36 36),Z932,Z932⟩,⟨Z1631,Z6747,Z1631,Z1631⟩,⟨Z2860,Z7347,Z2860,Z2860⟩,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R Z4901 u8 8) u72 72),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z6069 u70 70),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R Z6898 u70 70),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u44 Z3069 44),Z7504,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z616 u108 108),(R Z5330 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1368 27),Z6385,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2463,(R (R Z7014 u70 70) u119 119),Z2463,Z2463⟩,⟨Z3269,Z7686,Z3269,Z3269⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z5555 u42 42),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1517,Z6664,Z1517,Z1517⟩,⟨(R (R Z2673 u36 36) u180 180),Z7142,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,⟨Z3875,(R Z7840 u119 119),Z3875,Z3875⟩⟩,⟨⟨Z1002,(R Z5789 u42 42),Z1002,Z1002⟩,⟨Z1653,Z6785,Z1653,Z1653⟩,⟨Z2876,Z7384,Z2876,Z2876⟩,(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R Z5026 u42 42),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨Z1201,(R (R Z6096 u70 70) u119 119),Z1201,Z1201⟩,⟨(R (R Z2353 u38 38) u174 174),(R Z6934 u70 70),(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u121 Z3138 121),Z7541,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z5382 u42 42),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1395 27),Z6471,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2511 u33 33) u177 177),(R (R Z7036 u70 70) u119 119),(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,⟨Z3291,(R Z7721 u119 119),Z3291,Z3291⟩⟩,⟨⟨(R Z829 u72 72),Z5648,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1545,(R Z6702 u119 119),Z1545,Z1545⟩,⟨Z2697,(R Z7165 u119 119),Z2697,Z2697⟩,(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z1029,Z5850,Z1029,Z1029⟩,⟨Z1863,Z6805,Z1863,Z1863⟩,⟨(R Z2907 u119 119),Z7407,(R Z2907 u119 119),(R Z2907 u119 119)⟩,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5117 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1232,(R Z6162 u119 119),Z1232,Z1232⟩,⟨Z2398,(R Z6955 u70 70),Z2398,Z2398⟩,⟨Z3186,(R Z7566 u119 119),Z3186,Z3186⟩⟩,⟨⟨Z700,Z5432,Z700,Z700⟩,⟨(R u91 Z1428 91),(R Z6525 u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2585,Z7076,Z2585,Z2585⟩,⟨Z3465,Z7783,Z3465,Z3465⟩⟩,⟨⟨(R (R Z907 u2 2) u146 146),Z5735,(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R u91 Z1584 91),(R Z6727 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2797,(R Z7305 u119 119),Z2797,Z2797⟩,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R Z5946 u119 119),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168),Z6850,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u168 168)⟩,⟨(R u121 Z2938 121),Z7440,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27977 ok27977)
