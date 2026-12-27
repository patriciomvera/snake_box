import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s34101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 1026922979286351930) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 96766955773972) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584210991) (lf 96768029753380) (lf 7584210991) (lf 7584210991))) (node (node (lf 110511187435657) (lf 878304192119652376) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176731410598) (lf 900814493943660588) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5704818709) (lf 1112497972765573188) (lf 5704818709) (lf 5704818709)) (node (lf 16443416757) (lf 8781650081564498575420) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822122132367603810436) (lf 1144021519279570988) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 1144050655263965304) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 1071953477465128968) (lf 69825498701855) (lf 69825498701855)) (lf 9408965512754617893054)) (node (node (lf 14966579351) (lf 1026943873429831776) (lf 14966579351) (lf 14966579351)) (node (lf 139100906021045) (lf 8855446071655795523656) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911047) (lf 8781541968785162420236) (lf 16040911047) (lf 16040911047)) (lf 3309861))) (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416524453) (lf 1117015862554853472) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575395639430) (lf 84667764465690) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084202577) (lf 999889283538616356) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 112711552966797) (lf 107215269888064) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751733905) (lf 1116988375569465390) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134471) (lf 1062958371697426502) (lf 14430134471) (lf 14430134471)) (node (lf 2040053) (lf 1062957272789778500) (lf 2040053) (lf 2040053))) (node (node (lf 14429708439) (lf 1026927929504596020) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 7084387488397454164012) (lf 4362543129) (lf 4362543129)) (node (lf 6510338129) (lf 999873890375827464) (lf 6510338129) (lf 6510338129)) (lf 70926889394241)) (node (node (lf 11208532131) (lf 1135039060579942512) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 9372026976508780085344) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16175112393) (lf 738671708118220820) (lf 16175112393) (lf 16175112393)) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 7315234853) (lf 9297933715856727310360) (lf 7315234853) (lf 7315234853)) (node (lf 1679555) (lf 999897534573559844) (lf 1679555) (lf 1679555)) (node (lf 2007251) (lf 1062957276011003972) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 1026927928028200990) (lf 11879456905) (lf 11879456905)) (node (lf 1532083) (lf 1144016570403504186) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 1062971569863491678) (lf 16711868569) (lf 16711868569)) (node (lf 9372081034554964132026) (lf 129750962896976) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 6051225687487578062860) (lf 15772442787) (lf 15772442787)) (lf 3383707)) (node (node (lf 99517413499043) (lf 95667981778990) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575583) (lf 891787497708085256) (lf 12953575583) (lf 12953575583)) (node (lf 15906726115) (lf 891794095449096212) (lf 15906726115) (lf 15906726115)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 107214867136570) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 1080950782457413662) (lf 130303739076749) (lf 130303739076749)) (node (lf 909407) (lf 11812134992) (lf 909407) (lf 909407)) (node (lf 8121131061) (lf 7305793462074738245692) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801155093) (lf 1080971124227833896) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 1117010365802020950) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867118911640) (lf 8781316786604770230280) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139104597409980)) (node (node (lf 103914386137229) (lf 1135017070347386952) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026805) (lf 9150485886046581620800) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676933) (lf 999895883695505420) (lf 15906676933) (lf 15906676933)) (lf 3326229)) (node (node (lf 2751782947) (lf 837764098355052588) (lf 2751782947) (lf 2751782947)) (node (lf 106115557171377) (lf 891789696731340812) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104396091597) (lf 846761397710192666) (lf 139104396091597) (lf 139104396091597)) (lf 3408215)))) (node (node (node (node (lf 286739) (lf 3506535) (lf 286739) (lf 286739)) (node (lf 10920724715757726105608) (lf 1116998270368809024) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412670170696942895236) (lf 891811142442729492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203907735783) (lf 7305757420083579682852) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7379454313395251101828) (lf 1008913529116033048) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030849709) (lf 1026915283510263852) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 1112511166905303108) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040503) (lf 8191246189211708604484) (lf 1040503) (lf 1040503))) (node (node (lf 7822230220957885309060) (lf 954870335063883822) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564823) (lf 9371720695450234617886) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 8191201120230085984264) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841345)) (node (node (lf 6509813785) (lf 1135030264486920288) (lf 6509813785) (lf 6509813785)) (node (lf 106115557138605) (lf 9371981927318366765128) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870067985174806694) (lf 1071933684510752780) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (node (lf 11879653513) (lf 1117024658647875696) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453641) (lf 1071941381091909658) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657395039200723024) (lf 8781650068370359042084) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 918828892453732493) (lf 123158389817440) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7084346957107568115856) (lf 864790094971142196) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430036119) (lf 108863664685126) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 1071965570347958342) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910025) (lf 1135014320561684532) (lf 1677910025) (lf 1677910025)) (node (lf 8120639513) (lf 8265006130714777223212) (lf 8120639513) (lf 8120639513)) (node (lf 8657838175) (lf 8707863076682223829000) (lf 8657838175) (lf 8657838175)) (lf 70926084087873)) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9298276037806919712880) (lf 1564735) (lf 1564735)) (node (lf 15369576617) (lf 891809493175287828) (lf 15369576617) (lf 15369576617)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 33538124849165) (lf 9297969744653746339864) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925315) (lf 135800692932644) (lf 1925315) (lf 1925315)) (node (lf 2023603) (lf 1062958375522631750) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1144021518340046878) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 1008916278163537992) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711852233) (lf 5682227753418909384712) (lf 16711852233) (lf 16711852233)) (lf 8658067565)) (node (node (lf 155035032051730) (lf 1035935129564659776) (lf 155035032051730) (lf 155035032051730)) (node (lf 4228341787) (lf 9298167915131978907694) (lf 4228341787) (lf 4228341787)) (node (lf 55531981545509) (lf 792723703766220812) (lf 55531981545509) (lf 55531981545509)) (lf 3326217)) (node (node (lf 125905692598437) (lf 109961632940104) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 135798813491208) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 891794098670321684) (lf 1941613) (lf 1941613)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 117660831580246) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 774711505353801768) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513271053890756680) (lf 129754386006124) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852564565) (lf 8781532987974186729532) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182981059645083369476) (lf 878297596391964716) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002839869819446395028) (lf 1080987066341130336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569883) (lf 8191047997842755108872) (lf 14698569883) (lf 14698569883)) (lf 70927023595583)) (node (node (lf 103364630364300) (lf 1026937276360065108) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723570860085) (lf 9150593972437638709312) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369543845) (lf 7305757406889440149516) (lf 15369543845) (lf 15369543845)) (lf 3490073)) (node (node (lf 3154436103) (lf 1080958478233501740) (lf 3154436103) (lf 3154436103)) (node (lf 106115624304816) (lf 98415686582284) (lf 106115624304816) (lf 106115624304816)) (node (lf 139104127393965) (lf 8781532969282489057306) (lf 139104127393965) (lf 139104127393965)) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 1026930675867746376) (lf 11342766245) (lf 11342766245)) (node (lf 56630687899719) (lf 999897533499818004) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144046262788374758) (lf 882795692287361060) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1155085) (lf 1135014318682636312) (lf 1155085) (lf 1155085)) (node (lf 106114751783057) (lf 1144008873822109740) (lf 106114751783057) (lf 106114751783057)) (node (lf 134704470204565) (lf 108857020432435) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089207) (lf 999906875724660804) (lf 2089207) (lf 2089207))) (node (node (lf 5838725143) (lf 1080971124630487086) (lf 5838725143) (lf 5838725143)) (node (lf 2023575) (lf 8265096200508301541416) (lf 2023575) (lf 2023575)) (node (lf 140202699612319) (lf 8191237149027105013768) (lf 140202699612319) (lf 140202699612319)) (lf 70927023743073)) (node (node (lf 158336117096472) (lf 1117018065000661092) (lf 158336117096472) (lf 158336117096472)) (node (lf 139101174472877) (lf 9372081006510169096264) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023721) (lf 999876091680899084) (lf 15504023721) (lf 15504023721)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 3959808035) (lf 837755302798901272) (lf 3959808035) (lf 3959808035)) (node (lf 110514274869385) (lf 846775147242684452) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177905) (lf 882808892869345340) (lf 16175177905) (lf 16175177905))) (node (node (lf 11745353873) (lf 136352529350776) (lf 11745353873) (lf 11745353873)) (node (lf 8855301943827497287824) (lf 954865386053599290) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150857) (lf 122053777408080) (lf 14430150857) (lf 14430150857)) (node (lf 16980599019) (lf 999907977518104646) (lf 16980599019) (lf 16980599019))) (node (node (lf 84122774184073) (lf 954870335869190202) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 9371810775139363586092) (lf 16711622837) (lf 16711622837)) (node (lf 8657838161) (lf 1071931486695702536) (lf 8657838161) (lf 8657838161)) (lf 3195139)) (node (node (lf 55528357437477) (lf 837753103238774808) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 12013461584) (lf 8523358271) (lf 8523358271)) (node (lf 16711753897) (lf 1071953478270435348) (lf 16711753897) (lf 16711753897)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3309953) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511141) (lf 8265096191712208519192) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 107763951239219) (lf 13758931085) (lf 13758931085)) (node (lf 1859795) (lf 129754184122448) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 878304193193394216) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 1144024266984898632) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101141145) (lf 8190984947447971807240) (lf 15101141145) (lf 15101141145)) (lf 114852675792889672658419772)) (node (node (lf 837756402579759250) (lf 1144021520621748288) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105016045559963) (lf 9371846808334429126708) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134604257418382426148) (lf 738667310071709708) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260685)) (node (node (lf 125906229436549) (lf 125354795728996) (lf 125906229436549) (lf 125906229436549)) (node (lf 9371810785588751483038) (lf 806225706555179020) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 68726792429613) (lf 81372451045396) (lf 68726792429613) (lf 68726792429613)) (lf 3293509))) (node (node (node (lf 9740205152083657170950) (lf 136352529252472) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1360147564766552102) (lf 954855490448949288) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14295916691) (lf 891816092325429308) (lf 14295916691) (lf 14295916691)) (node (lf 16712114405) (lf 8707755018878469062716) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525670547) (lf 900827139401121836) (lf 117108525670547) (lf 117108525670547)) (node (lf 516147) (lf 1135032460892930148) (lf 516147) (lf 516147)) (node (lf 191323345518676) (lf 7231862342004387381256) (lf 191323345518676) (lf 191323345518676)) (lf 140204578824415)) (node (node (lf 2080595991) (lf 1135023667417153620) (lf 2080595991) (lf 2080595991)) (node (lf 68723570810925) (lf 9150666030031676768320) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 882782498147827724) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277083)) (node (node (lf 11342766215) (lf 900818891184865332) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 1062947927746248716) (lf 1630403) (lf 1630403)) (node (lf 9298240007368015970476) (lf 8781541976481743814682) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3293533)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 1144024266179592264) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575462789314) (lf 98418103107610) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144045712696983726) (lf 8191246171619522560036) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 147337511018500) (lf 107213927710764) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318390276241) (lf 963865988238589998) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104422856248672278) (lf 999907980940656710) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623476) (lf 8707863109667572662340) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10268893319) (lf 878307492533633076) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 6862999537914772619308) (lf 3825639465) (lf 3825639465)) (node (lf 1144037465621479582) (lf 8191246156226359771144) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926889590881)) (node (node (lf 1335331) (lf 1117019164512288870) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 9150621006130030886998) (lf 139100905971869) (lf 139100905971869)) (node (lf 16711999689) (lf 7305604288900155785236) (lf 16711999689) (lf 16711999689)) (lf 3440943))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 163831125213218) (lf 6862963498122637312024) (lf 163831125213218) (lf 163831125213218)) (node (lf 1646789) (lf 90165322604580) (lf 1646789) (lf 1646789)) (node (lf 811059) (lf 1071960077219250236) (lf 811059) (lf 811059))) (node (node (lf 11678236816) (lf 878307491057238046) (lf 11678236816) (lf 11678236816)) (node (lf 483379) (lf 1035930179346415674) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 130853897093200) (lf 16711950551) (lf 16711950551)) (node (lf 17114816731) (lf 1062971565098647632) (lf 17114816731) (lf 17114816731))) (node (node (lf 10268876937) (lf 1116999922454822970) (lf 10268876937) (lf 10268876937)) (node (lf 12416524441) (lf 9371909854331165917228) (lf 12416524441) (lf 12416524441)) (node (lf 6778806307) (lf 7305577262904345001996) (lf 6778806307) (lf 6778806307)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 1134990678645768216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 96766150467592) (lf 4228243487) (lf 4228243487)) (node (lf 1117019166727536808) (lf 882786896194338836) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3309885))) (node (node (node (lf 13355786375) (lf 107213659177000) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 783713207050420254) (lf 130304812916909) (lf 130304812916909)) (node (lf 778321) (lf 108863665078342) (lf 778321) (lf 778321)) (node (lf 2007157) (lf 1071978768916922462) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 963877533915988008) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025301) (lf 1117009266290393172) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008923978503880856) (lf 6051198663690790535176) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1139548161054703804)) (node (node (lf 981886983952621714) (lf 1026930679290298440) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 9371846811632964010042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789605) (lf 738667313292935180) (lf 15369789605) (lf 15369789605)) (lf 3490067)) (node (node (lf 8412526037914533249156) (lf 810734804009386014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8657575997) (lf 1112479277309526028) (lf 8657575997) (lf 8657575997)) (node (lf 1639378441399468076) (lf 8781388854094412939290) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3342673))) (node (node (node (lf 84122371432581) (lf 878294296514854936) (lf 84122371432581) (lf 84122371432581)) (node (lf 131404458762415) (lf 783720903631814700) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 135802303152188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 1062952873400860732) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190661) (lf 1035935128222482476) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564857) (lf 1117024659453182064) (lf 1564857) (lf 1564857)) (node (lf 191323345518676) (lf 882802293115224072) (lf 191323345518676) (lf 191323345518676)) (lf 1148555360443678942)) (node (node (lf 122606218076311) (lf 1080981571400237142) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187765) (lf 9372062987713613070400) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400238163494748198) (lf 882782501369053196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3211553)) (node (node (lf 11745419399) (lf 1135006071808557108) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 98415686975500) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574823) (lf 1071941381092147226) (lf 69826572574823) (lf 69826572574823)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 1135009370343440442) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 98418103058452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438291503) (lf 999895885306118180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 110512261177481) (lf 878307490654584856) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524526761) (lf 954857689472204844) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308434414017740820) (lf 107764152664132) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9298276040562678857908) (lf 999902479959965756) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7822230220957885309074) (lf 878300895061114926) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466535) (lf 1144052854287220860) (lf 1466535) (lf 1466535)) (node (lf 6376054815) (lf 7231970428395444469768) (lf 6376054815) (lf 6376054815)) (lf 70927023841401)) (node (node (lf 14966841503) (lf 1035951072684589152) (lf 14966841503) (lf 14966841503)) (node (lf 103916399599773) (lf 9298167929425630068808) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911015) (lf 891789700623810572) (lf 16040911015) (lf 16040911015)) (lf 3375401))) (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (node (lf 11342749833) (lf 1135030261064368224) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 98416626106394) (lf 1646665) (lf 1646665)) (node (lf 70926084186193) (lf 1062939679261327396) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 774704907479523460) (lf 109964250284104) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607913) (lf 1135002774078980142) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134423) (lf 1112518863621029958) (lf 14430134423) (lf 14430134423)) (node (lf 2039993) (lf 1071964472044535876) (lf 2039993) (lf 2039993))) (node (node (lf 14429642887) (lf 1035935128759353396) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 8264979109117012951084) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 1062924286098538504) (lf 8657838175) (lf 8657838175)) (lf 70926621089889)) (node (node (lf 15235063971) (lf 1144046259834699888) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 9298276029010826690656) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16175112361) (lf 8707601874500905631764) (lf 16175112361) (lf 16175112361)) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 4094009357) (lf 9371720692151699734552) (lf 4094009357) (lf 4094009357)) (node (lf 1794253) (lf 1062947929356861476) (lf 1794253) (lf 1794253)) (node (lf 2007219) (lf 1071964475265761348) (lf 2007219) (lf 2007219))) (node (node (lf 97316510998665) (lf 1080971123556745246) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466531) (lf 1008911880117026880) (lf 1466531) (lf 1466531)) (node (lf 15101239497) (lf 1071978764487606323) (lf 15101239497) (lf 15101239497)) (node (lf 2072701) (lf 130850474541136) (lf 2072701) (lf 2072701))) (node (node (lf 1270046982769172498) (lf 963877535526600768) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 4228358203) (lf 9150666019036560490540) (lf 4228358203) (lf 4228358203)) (node (lf 8634112179769926238370) (lf 7305604284502109274124) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178761)) (node (node (lf 125906229436579) (lf 98966516662324) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114341567) (lf 891811141637423112) (lf 17114341567) (lf 17114341567)) (node (lf 16846266603) (lf 8191246162823429537812) (lf 16846266603) (lf 16846266603)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 107215269789760) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 1116979579476443166) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223433) (lf 16577331280) (lf 6510223433) (lf 6510223433)) (node (lf 8389566565) (lf 882808886426894396) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836929063844724740) (lf 1116999921246863400) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 1135024764311535702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070931) (lf 7231817306008113594376) (lf 14967070931) (lf 14967070931)) (lf 2089087)) (node (node (lf 846763051944411276) (lf 1144024269602144328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026797) (lf 9371846814931498893376) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676901) (lf 1062946278478807052) (lf 15906676901) (lf 15906676901)) (lf 3277079)) (node (node (lf 3154452519) (lf 900814493138354220) (lf 3154452519) (lf 3154452519)) (node (lf 869299194305118384) (lf 891811141905858572) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139104396091565) (lf 8781496940485470027802) (lf 139104396091565) (lf 139104396091565)) (lf 3473751)))) (node (node (node (node (lf 1161947396767268868) (lf 3539303) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1333096278779019272) (lf 1135012668878323776) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8412670172895966150788) (lf 98416223453204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058031) (lf 846766895268331556) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7379454317793297612932) (lf 1026927927625547800) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751783081) (lf 1080958479038808108) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416773) (lf 1071964475467087940) (lf 16443416773) (lf 16443416773)) (node (lf 974951) (lf 8707755023276515573828) (lf 974951) (lf 974951))) (node (node (lf 2080579607) (lf 1008913530592428078) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 9371846796239801221150) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 8781496930589865377800) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808625)) (node (node (lf 6510092319) (lf 1144037463741677664) (lf 6510092319) (lf 6510092319)) (node (lf 106115557138589) (lf 9150666034429723279432) (lf 106115557138589) (lf 106115557138589)) (node (lf 16175128805) (lf 76974404534284) (lf 16175128805) (lf 16175128805)) (lf 3522857))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 12416524425) (lf 1144046256412147824) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 96768029515812) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194349) (lf 8781713118765142343716) (lf 16175194349) (lf 16175194349))) (node (node (lf 918828892453707908) (lf 125357413072996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8855301943827497320616) (lf 1135006072613863476) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976631447) (lf 135802974634054) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523833403) (lf 108860241739846) (lf 8523833403) (lf 8523833403))) (node (node (lf 1677893641) (lf 1144021519816441908) (lf 1677893641) (lf 1677893641)) (node (lf 12953526453) (lf 8855301941074556616748) (lf 12953526453) (lf 12953526453)) (node (lf 8657838161) (lf 8781650052977196253192) (lf 8657838161) (lf 8657838161)) (lf 116061638510497148659695712)) (node (node (lf 29139809902627) (lf 85772108693528) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362592315) (lf 9372063014101892137072) (lf 4362592315) (lf 4362592315)) (node (lf 16712081609) (lf 96766956011540) (lf 16712081609) (lf 16712081609)) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 8264979098121896673304) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925339) (lf 103365904662579) (lf 1925339) (lf 1925339)) (node (lf 2056419) (lf 1071965574777389126) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 878296496611885096) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 1080973872201597000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295834777) (lf 6936606350433440595976) (lf 14295834777) (lf 14295834777)) (lf 70926889492541)) (node (node (lf 87421711769747) (lf 1080971125838446656) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254906427) (lf 9298239972726016966702) (lf 8254906427) (lf 8254906427)) (node (lf 64328745918533) (lf 6936714439023520940044) (lf 64328745918533) (lf 64328745918533)) (lf 3178765)) (node (node (lf 125906229469349) (lf 116558702706772) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 999897532694511624) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930661) (lf 999880487445594132) (lf 68727060930661) (lf 68727060930661)) (lf 3195205))) (node (node (node (lf 9740061028098481635332) (lf 123158389719136) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877965025420) (lf 783718704608559144) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5839167571) (lf 11812208691) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 882808889648119868) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981059645284720644) (lf 878300894926897196) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 1117015863360159840) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846119067) (lf 8707556831907562078216) (lf 16846119067) (lf 16846119067)) (lf 115457138711704186634747966)) (node (node (lf 846763051944411276) (lf 1035944475614822484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570860077) (lf 9298167925027583557696) (lf 68723570860077) (lf 68723570860077)) (node (lf 134706081079493) (lf 846753701128798220) (lf 134706081079493) (lf 134706081079493)) (lf 3162395)) (node (node (lf 6912598055) (lf 1135001673762045996) (lf 6912598055) (lf 6912598055)) (node (lf 106115624272048) (lf 135799081926668) (lf 106115624272048) (lf 106115624272048)) (node (lf 9298240007368016167116) (lf 891797393983979546) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195229)))) (node (node (node (node (lf 1597573) (lf 3260781) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 1080973871396290632) (lf 97318121824393) (lf 97318121824393)) (node (lf 56629748359175) (lf 98416223846420) (lf 56629748359175) (lf 56629748359175)) (node (lf 1080995317913796782) (lf 8707745998485074772004) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 17985282052) (lf 1144021517937393688) (lf 17985282052) (lf 17985282052)) (node (lf 132504104607919) (lf 837765198671986734) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098995421161226388) (lf 108863664291910) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023655) (lf 1062957271447371844) (lf 2023655) (lf 2023655))) (node (node (lf 84023517438318590189256710) (lf 1116999921649516590) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361316282518) (lf 8855446054063609479208) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 8707745983091911983112) (lf 140202699579551) (lf 140202699579551)) (lf 70927023743041)) (node (node (lf 1297089473536049176) (lf 1135032463510175844) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 139101174472861) (lf 9298167936022699835476) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712081639) (lf 8781713105571002810380) (lf 16712081639) (lf 16712081639)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 1342104577880981538) (lf 900805697582202904) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1646791) (lf 882803944261713956) (lf 1646791) (lf 1646791)) (node (lf 132507124990128) (lf 891816092124102716) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 95668115996806) (lf 138551552606332) (lf 95668115996806) (lf 95668115996806)) (node (lf 8855301943827363070096) (lf 963872585308356666) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711868629) (lf 135804584968272) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 8781713137456840015942) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893333) (lf 1008913531397734458) (lf 10268893333) (lf 10268893333)) (node (lf 12953526441) (lf 8855337969871575646252) (lf 12953526441) (lf 12953526441)) (node (lf 1843422) (lf 6051198665889813790732) (lf 1843422) (lf 1843422)) (lf 3227907)) (node (node (lf 55528894308389) (lf 900803498022076440) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 806229004821676040) (lf 4228341807) (lf 4228341807)) (node (lf 1117024664420122824) (lf 7305757411287486660628) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3178813))) (node (node (node (lf 1122439) (lf 107212585435160) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 8855446045267516456984) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 107764153450564) (lf 15906480269) (lf 15906480269)) (node (lf 1859763) (lf 130853695766608) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 878307491728326696) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 1008922875233304660) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950489) (lf 8707493781512778776584) (lf 16711950489) (lf 16711950489)) (lf 139105067180221)) (node (node (lf 981871590655615122) (lf 954873085252239432) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001394393243) (lf 8265096207105371308084) (lf 138001394393243) (lf 138001394393243)) (node (lf 13134604253569890156580) (lf 8191093036038052151308) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3293453)) (node (node (lf 6641602578041397330052) (lf 131951865495664) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 1112470481216372748) (lf 1581121) (lf 1581121)) (node (lf 1639378441600868452) (lf 8781650059574266019860) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342661))) (node (node (node (lf 9740205152083657170948) (lf 138551552508028) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702695) (lf 1008898685977493544) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 103359462211635) (lf 14698602707) (lf 14698602707)) (node (lf 16712114389) (lf 8781541995173441486908) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136283283) (lf 954870334929666092) (lf 117110136283283) (lf 117110136283283)) (node (lf 417831) (lf 1080990364876013670) (lf 417831) (lf 417831)) (node (lf 23354671188) (lf 7305649318299359805448) (lf 23354671188) (lf 23354671188)) (lf 140204578824383)) (node (node (lf 4228112411) (lf 1144030866671910996) (lf 4228112411) (lf 4228112411)) (node (lf 11658900736126696767532) (lf 9298239982621621616704) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1892455) (lf 8191237151226128269324) (lf 1892455) (lf 1892455)) (lf 3293467)) (node (node (lf 15503532199) (lf 954862086713409588) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 1112518859728715788) (lf 1728707) (lf 1728707)) (node (lf 9298226494919463764140) (lf 891797397205205018) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342685)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 1008922874427998292) (lf 97318121808009) (lf 97318121808009)) (node (lf 963880284776317062) (lf 882803943590625306) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1974385) (lf 8707755005684329529380) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 107214061928494) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751766673) (lf 1008901984512376878) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 999907976914124870) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872528070710259515448) (lf 8781650085962545086532) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10671546515) (lf 900827139937992756) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 7084360466799689891884) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621446814) (lf 8707754990291166740488) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926889590849)) (node (node (lf 303139) (lf 1135033563021803622) (lf 303139) (lf 303139)) (node (lf 139100905906333) (lf 9298194964217533874272) (lf 139100905906333) (lf 139100905906333)) (node (lf 16711999657) (lf 693635711844433940) (lf 16711999657) (lf 16711999657)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 7084324427007554584600) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 98417297195044) (lf 13490495625) (lf 13490495625)) (node (lf 111830139851395718072385586) (lf 891820490170613828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11678236806) (lf 954870333990141982) (lf 11678236806) (lf 11678236806)) (node (lf 417827) (lf 1080966175620202554) (lf 417827) (lf 417827)) (node (lf 15101255833) (lf 130849870561360) (lf 15101255833) (lf 15101255833)) (node (lf 17114816699) (lf 1071978764487606352) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416393365) (lf 1135014320964337722) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 8855446056262632734764) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 666609716033650700) (lf 15504023779) (lf 15504023779)) (lf 3326211)) (node (node (lf 88255274414894044026257412) (lf 1143997877900525592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 98418102960136) (lf 8523341871) (lf 8523341871)) (node (lf 1117024664419893416) (lf 8191237155624174780436) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3326269))) (node (node (node (lf 1237127) (lf 107213927612460) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 837756402578964510) (lf 130304007577741) (lf 130304007577741)) (node (lf 909393) (lf 135802975027270) (lf 909393) (lf 909393)) (node (lf 8389599349) (lf 122057602891870) (lf 8389599349) (lf 8389599349))) (node (node (lf 7748434236364146507923) (lf 1008913530189774888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 1135023664799907924) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867253227672) (lf 7231790284410349322248) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139105000128700)) (node (node (lf 86322065875085) (lf 1035937878545055816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 9298239979323086733370) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 130307497681093) (lf 882802293383659532) (lf 130307497681093) (lf 130307497681093)) (lf 3178773)) (node (node (lf 8412526040113556504708) (lf 837761899331797032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575993) (lf 98418102992908) (lf 8657575993) (lf 8657575993)) (node (lf 13429788193594314358828) (lf 882802294323183642) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391829))) (node (node (node (lf 92918464454789) (lf 878296495538143256) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040468655) (lf 810742501396086828) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 999902483382517820) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 1071960072789819452) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136316053) (lf 1080971124496269356) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 1135039057962696816) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 891809492369981448) (lf 1826911) (lf 1826911)) (lf 1148555360443678910)) (node (node (lf 12819095707) (lf 1117010368419266646) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187757) (lf 9372081002112122585152) (lf 106115557187757) (lf 106115557187757)) (node (lf 13208400242012120989734) (lf 891789697402585100) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277089)) (node (node (lf 15503581351) (lf 1144013271063314484) (lf 15503581351) (lf 15503581351)) (node (lf 1459212463588810756) (lf 135799082319884) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 62129856897071) (lf 84670985928730) (lf 62129856897071) (lf 62129856897071)) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 10920724715757726105608) (lf 1008911879311720512) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7822338331541218279556) (lf 846775146168942612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523735087) (lf 1062946280089419812) (lf 8523735087) (lf 8523735087))) (node (node (lf 6198790635083801870468) (lf 900827138058944536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751783085) (lf 963864888726962220) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 135802840023108) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 8781713131959281877052) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 878307492130979886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466519) (lf 7895981169550786134046) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 7305757404690416893960) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841393)) (node (node (lf 999903581552459926) (lf 1080987068958376032) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021037) (lf 9371954905720602493000) (lf 139100906021037) (lf 139100906021037)) (node (lf 15503777959) (lf 999876089399083020) (lf 15503777959) (lf 15503777959)) (lf 3408169))) (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 1144037460319125600) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453701) (lf 999883785980239898) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657395039200723052) (lf 1071946878650286116) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 918820095555379332) (lf 116561320050772) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030800529) (lf 1144009973333737518) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967038151) (lf 1071965574978715718) (lf 14967038151) (lf 14967038151)) (node (lf 2056315) (lf 999907975236288582) (lf 2056315) (lf 2056315))) (node (node (lf 7895918115861830975622) (lf 1080971125033140276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 9297996777246626889772) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 1071931485487497224) (lf 794719) (lf 794719)) (lf 70926621089857)) (node (node (lf 15235080355) (lf 1135043458626453624) (lf 15235080355) (lf 15235080355)) (node (lf 9298010295745849426076) (lf 9372063005305799114848) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711983305) (lf 8781388850795878055956) (lf 16711983305) (lf 16711983305)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 7315365933) (lf 8264925054926368129048) (lf 7315365933) (lf 7315365933)) (node (lf 1925325) (lf 1071946878650048548) (lf 1925325) (lf 1925325)) (node (lf 2056439) (lf 108863462965318) (lf 2056439) (lf 2056439))) (node (node (lf 96766755176584) (lf 1116999920575774750) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466515) (lf 1135012669683630144) (lf 1466515) (lf 1466515)) (node (lf 16711950549) (lf 1071978769118249054) (lf 16711950549) (lf 16711950549)) (node (lf 8658067579) (lf 8781713150650979549278) (lf 8658067579) (lf 8658067579))) (node (node (lf 155033153003538) (lf 1008913531800387648) (lf 155033153003538) (lf 155033153003538)) (node (lf 4094124059) (lf 9372026947921477763116) (lf 4094124059) (lf 4094124059)) (node (lf 1876069) (lf 693631313797922828) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 99517413531813) (lf 102265051545658) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 1112497968739041288) (lf 12819325103) (lf 12819325103)) (node (lf 16040943843) (lf 8707754996888236507156) (lf 16040943843) (lf 16040943843)) (lf 3522881))) (node (node (node (lf 1122313) (lf 109964250185800) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 1134993977985957918) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965257) (lf 122057602613299) (lf 7583965257) (lf 7583965257)) (node (lf 8389566549) (lf 8191237177614407335996) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981044251920580612) (lf 1135014319756378152) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424759972) (lf 1144031963566293078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846151899) (lf 7305604282303086018568) (lf 16846151899) (lf 16846151899)) (lf 70927023726687)) (node (node (lf 86321998758028) (lf 963886881576763476) (lf 86321998758028) (lf 86321998758028)) (node (lf 68723839311931) (lf 8412724209487914467392) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 1071953477733564428) (lf 16443547845) (lf 16443547845)) (lf 3375385)) (node (node (lf 6912548903) (lf 1008900884195442732) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118384) (lf 891789700019830796) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 132507057627309) (lf 7305793443383040573466) (lf 132507057627309) (lf 132507057627309)) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 1144019868133081152) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 81371847065620) (lf 1630279) (lf 1630279)) (node (lf 140203907735727) (lf 8707709969688055742500) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7379454317793767399558) (lf 1080971123154092056) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524493969) (lf 1116987276057837612) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295802005) (lf 1112519962998456388) (lf 14295802005) (lf 14295802005)) (node (lf 974935) (lf 8781541999571487998020) (lf 974935) (lf 974935))) (node (node (lf 5838675991) (lf 1026927929101942830) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 8265006128515753967656) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 7305793433487435923464) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808609)) (node (node (lf 6510092313) (lf 1035953271707844708) (lf 6510092313) (lf 6510092313)) (node (lf 139101174472885) (lf 9372026963314640552008) (lf 139101174472885) (lf 139101174472885)) (node (lf 16711999717) (lf 8707863078881247084556) (lf 16711999717) (lf 16711999717)) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 1144050654458658936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512069) (lf 98418103189540) (lf 13490512069) (lf 13490512069)) (node (lf 132507192107185) (lf 1062939680603734052) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671497351) (lf 126456924700774) (lf 10671497351) (lf 10671497351)) (node (lf 8855234388183685070992) (lf 864793393506025530) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798001593970114710) (lf 122052099571763) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1702429936701104186) (lf 8707863110767084290118) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 3825410057) (lf 878307492936286266) (lf 3825410057) (lf 3825410057)) (node (lf 12416622761) (lf 9150449846254446313516) (lf 12416622761) (lf 12416622761)) (node (lf 794705) (lf 999873892657643528) (lf 794705) (lf 794705)) (lf 116061638501487749844697152)) (node (node (lf 55528088969251) (lf 783709907710230552) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592303) (lf 9372081028500401651824) (lf 4362592303) (lf 4362592303)) (node (lf 16712081577) (lf 999895884232376340) (lf 16712081577) (lf 16712081577)) (lf 3506487))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 8265006119719660945432) (lf 59926403915789) (lf 59926403915789)) (node (lf 128657491853506) (lf 103366106939452) (lf 128657491853506) (lf 128657491853506)) (node (lf 2056403) (lf 108863463358534) (lf 2056403) (lf 2056403))) (node (node (lf 82814444134824463330082835) (lf 878297596123529256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 1117002669220626504) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711852185) (lf 7305541231908302716936) (lf 16711852185) (lf 16711852185)) (lf 8658067517)) (node (node (lf 102815008792731) (lf 1116999922857476160) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 8265006135112823734324) (lf 8254873627) (lf 8254873627)) (node (lf 59930162274341) (lf 7231862344203410636812) (lf 59930162274341) (lf 59930162274341)) (lf 3195149)) (node (node (lf 99517413499013) (lf 117658214334550) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 1112511162878771208) (lf 17114325167) (lf 17114325167)) (node (lf 62129722662957) (lf 1062930883168305172) (lf 62129722662957) (lf 62129722662957)) (lf 3227973))) (node (node (node (lf 9740205143286557491204) (lf 125357412974692) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 837761900137103400) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 12013928576) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 891816085681651772) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 878304193461829676) (lf 99516071190675) (lf 99516071190675)) (node (lf 466995) (lf 1135030261869674592) (lf 466995) (lf 466995)) (node (lf 1126021967331868826) (lf 8781343808202534502408) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 115457138711704186634616894)) (node (node (lf 103364630315148) (lf 1080980471888609364) (lf 103364630315148) (lf 103364630315148)) (node (lf 35738221977645) (lf 9371954901322555981888) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497435301) (lf 8191201122429109239820) (lf 130307497435301) (lf 130307497435301)) (lf 3195163)) (node (node (lf 11342766243) (lf 837768496401563700) (lf 11342766243) (lf 11342766243)) (node (lf 106115490054320) (lf 999897532962947084) (lf 106115490054320) (lf 106115490054320)) (node (lf 9298240007368016167084) (lf 8191246166121964421146) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 1117002668415320136) (lf 11879653543) (lf 11879653543)) (node (lf 12027736550504451858438) (lf 806234503587856410) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1144046262788374702) (lf 8781532974780047196196) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 147337511018500) (lf 107212988186654) (lf 147337511018500) (lf 147337511018500)) (node (lf 132503030849681) (lf 900815593455288366) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 108859637760070) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 1071964470836330564) (lf 2023639) (lf 2023639))) (node (node (lf 10268893331) (lf 1135014320159031342) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 9298167911833444024360) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 8781532959386884407304) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70927023611969)) (node (node (lf 158336117375006) (lf 1144039662764933220) (lf 158336117375006) (lf 158336117375006)) (node (lf 103915996946589) (lf 9298239993616737894484) (lf 103915996946589) (lf 103915996946589)) (node (lf 16175128777) (lf 1062926486464200716) (lf 16175128777) (lf 16175128777)) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 163830319906850) (lf 1008892088639291416) (lf 163830319906850) (lf 163830319906850)) (node (lf 13490512009) (lf 1112496871106445348) (lf 13490512009) (lf 13490512009)) (node (lf 958563) (lf 103365904826428) (lf 958563) (lf 958563))) (node (node (lf 10604380294) (lf 139651064234110) (lf 10604380294) (lf 10604380294)) (node (lf 1466419) (lf 1008908581582143546) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 129754385449040) (lf 14430150809) (lf 14430150809)) (node (lf 16980598971) (lf 1062958372301406278) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 1026927929907249210) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 9371846803936382615596) (lf 12953526425) (lf 12953526425)) (node (lf 1859683) (lf 792714907673067532) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 55528894341157) (lf 1008889889079164952) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 806234502379896840) (lf 4228341791) (lf 4228341791)) (node (lf 1117024664420122792) (lf 846758099175309332) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3244349))) (node (node (node (lf 10134560903) (lf 13087506576) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 9371954879332323426328) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131000460) (lf 107763951657028) (lf 129756131000460) (lf 129756131000460)) (node (lf 1728691) (lf 11812208720) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 900827139132686376) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 1026937273742819412) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711753881) (lf 8781280757807751200776) (lf 16711753881) (lf 16711753881)) (lf 139104664527037)) (node (node (lf 981886983952629915) (lf 963880284506996808) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855787295844221082) (lf 8855446060660679245876) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906676963) (lf 8707601870102859120652) (lf 15906676963) (lf 15906676963)) (lf 3326221)) (node (node (lf 8412526040113757855906) (lf 136349912006776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592317) (lf 1112473779751305228) (lf 4362592317) (lf 4362592317)) (node (lf 1639371844329701420) (lf 7231862351899992031258) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3162439))) (node (node (node (lf 84122371432583) (lf 139651064135806) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403519221927) (lf 1080956280015552552) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 103366106153020) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 891816088902877244) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516339658901) (lf 1008913530458210348) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123072213014) (lf 1135033560404557926) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 23354900576) (lf 738665111048454152) (lf 23354900576) (lf 23354900576)) (lf 140204578693311)) (node (node (lf 6375596059) (lf 1008923977362178134) (lf 6375596059) (lf 6375596059)) (node (lf 11658900734477227950124) (lf 9372026958916594040896) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 13208400242012121219142) (lf 8707745985290935238668) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3326235)) (node (node (lf 11745419427) (lf 1008905282241953844) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 1071955127001006092) (lf 1859779) (lf 1859779)) (node (lf 9298240007367613317292) (lf 999883785980477466) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162463)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 1026943870007279712) (lf 11879653541) (lf 11879653541)) (node (lf 1035937878814244998) (lf 891797393312735258) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 70926084202605) (lf 8781541981979301953572) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 95118293082253) (lf 107214464581684) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607917) (lf 1035923582276649006) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248573974) (lf 1062958370958917683) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693419988264583224) (lf 999906878006476868) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14429642899) (lf 954870335466537012) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 8264952087519248678956) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088606) (lf 8781541966586139164680) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926889525345)) (node (node (lf 319523) (lf 1144040762276560998) (lf 319523) (lf 319523)) (node (lf 7084401006900703232156) (lf 9150666047623862812768) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15503794345) (lf 792723704303091732) (lf 15503794345) (lf 15503794345)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 4094009381) (lf 8264916047727113371672) (lf 4094009381) (lf 4094009381)) (node (lf 13490495625) (lf 90167940087844) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 107763951337540) (lf 2023669) (lf 2023669))) (node (node (lf 9731940489) (lf 963877533244899358) (lf 9731940489) (lf 9731940489)) (node (lf 417811) (lf 1116994972639232058) (lf 417811) (lf 417811)) (node (lf 16711868617) (lf 135805658841168) (lf 16711868617) (lf 16711868617)) (node (lf 16846250171) (lf 122054381387856) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393353) (lf 1144021520219095098) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 9150593961442522431532) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 8707529812508821061644) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 88255274414894044227608580) (lf 92369446895656) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 846775145363636232) (lf 12953575611) (lf 12953575611)) (node (lf 1117024664285675688) (lf 8707745989688981749780) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3350935))) (node (node (node (lf 1368199) (lf 107214061830190) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 963857192145567774) (lf 103915460010125) (lf 103915460010125)) (node (lf 778311) (lf 11811815475) (lf 778311) (lf 778311)) (node (lf 8121131109) (lf 1071986465498316908) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 1026927928699289640) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 1008923974744932438) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117010369560772760) (lf 7305577260705321746440) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 139105000063164)) (node (node (lf 103914386186389) (lf 1080973874818842696) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004372998078618) (lf 8265042170506912530496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 125909316706469) (lf 891809492638416908) (lf 125909316706469) (lf 125909316706469)) (lf 3227925)) (node (node (lf 8412526040113757855876) (lf 900812294115098664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806492703664705601592) (lf 882803942651101196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104396091621) (lf 891809493577941018) (lf 139104396091621) (lf 139104396091621)) (lf 3490133))) (node (node (node (lf 110511187370117) (lf 878297595049787416) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452263) (lf 837764099160358956) (lf 16040452263) (lf 16040452263)) (node (lf 5704933445) (lf 1071960072789655603) (lf 5704933445) (lf 5704933445)) (node (lf 16443547861) (lf 103362683600956) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136348821) (lf 1116999921515298860) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515671) (lf 1144046257217454192) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 96766150705160) (lf 69825498701911) (lf 69825498701911)) (lf 1148555360443547838)) (node (node (lf 14966579355) (lf 1135024766928781398) (lf 14966579355) (lf 14966579355)) (node (lf 106115557187741) (lf 9371900862525073948744) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911075) (lf 8191246158425383026700) (lf 16040911075) (lf 16040911075)) (lf 3326241)) (node (node (lf 15503515783) (lf 864793392700719162) (lf 15503515783) (lf 15503515783)) (node (lf 1459221259681832964) (lf 806234503185203220) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 8523751535) (lf 882802294994272292) (lf 8523751535) (lf 8523751535)) (lf 3391845))))) (node (node (node (node (node (lf 286727) (lf 3457383) (lf 286727) (lf 286727)) (node (lf 1333096278779019300) (lf 1080969473349779520) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8412634141899923931268) (lf 882803943187972116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203907735787) (lf 7231970443788607258660) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7379382255801213173892) (lf 954870333587488792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524526737) (lf 1008900885000749100) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916693) (lf 999906881429028932) (lf 14295916693) (lf 14295916693)) (node (lf 991351) (lf 891820483728162884) (lf 991351) (lf 991351))) (node (node (lf 7822230220957683957892) (lf 900827139535339566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564839) (lf 8264916051025648255006) (lf 1564839) (lf 1564839)) (node (lf 12913288357932668993566) (lf 846751502105542664) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 70927023841377)) (node (node (lf 4362330137) (lf 1117015865977405536) (lf 4362330137) (lf 4362330137)) (node (lf 139100906021021) (lf 9371972920119112007752) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407143297191) (lf 1062926485121794060) (lf 131407143297191) (lf 131407143297191)) (lf 3424553))) (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (node (lf 12416589993) (lf 1080989264559079524) (lf 12416589993) (lf 12416589993)) (node (lf 40136939708425) (lf 1112511164086730778) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792662171728) (lf 90168544067620) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 918828891648401540) (lf 117660831678550) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607889) (lf 837768497206870068) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038103) (lf 1112519963132674118) (lf 14967038103) (lf 14967038103)) (node (lf 8523849851) (lf 1062958370958999622) (lf 8523849851) (lf 8523849851))) (node (node (lf 1253401) (lf 1116999922052169780) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 7379562415175108132908) (lf 8120639529) (lf 8120639529)) (node (lf 6510338129) (lf 74775381278728) (lf 6510338129) (lf 6510338129)) (lf 70926620958785)) (node (node (lf 1017911383462019235) (lf 1144050657881211000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808193998979228) (lf 9372081019704308629600) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16711983273) (lf 882802293920530452) (lf 16711983273) (lf 16711983273)) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 7315234829) (lf 6862999526919656341528) (lf 7315234829) (lf 7315234829)) (node (lf 1794243) (lf 1071955128611618852) (lf 1794243) (lf 1794243)) (node (lf 2023651) (lf 999907980739330118) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1135014319085289502) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 954873082634993736) (lf 1482805) (lf 1482805)) (node (lf 15101239449) (lf 129754385612908) (lf 15101239449) (lf 15101239449)) (node (lf 8389615677) (lf 1071978765695696990) (lf 8389615677) (lf 8389615677))) (node (node (lf 155035032076315) (lf 1026927930309902400) (lf 155035032076315) (lf 155035032076315)) (node (lf 8254890043) (lf 9371846805035894243374) (lf 8254890043) (lf 8254890043)) (node (lf 59930162520133) (lf 8191048000041778364428) (lf 59930162520133) (lf 59930162520133)) (lf 3227913)) (node (node (lf 95119098552453) (lf 105563586428992) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325087) (lf 98415418146824) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 8781541973183208931348) (lf 16846282987) (lf 16846282987)) (lf 3547567))) (node (node (node (lf 40134925950983) (lf 116561319952468) (lf 40134925950983) (lf 40134925950983)) (node (lf 1062952877965025444) (lf 1144001177240715294) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 62128917192777) (lf 122057804611678) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566517) (lf 8707746011679214305340) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981059645284720658) (lf 1144021519011135528) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9002857885867424759956) (lf 1026943870812586080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070875) (lf 693629114774667272) (lf 14967070875) (lf 14967070875)) (lf 70927023726655)) (node (node (lf 103364630364308) (lf 1008922877850550356) (lf 103364630364308) (lf 103364630364308)) (node (lf 33539064504365) (lf 8855446067257749012544) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443547813) (lf 7231970430594467725324) (lf 16443547813) (lf 16443547813)) (lf 3408153)) (node (node (lf 3154436131) (lf 1026915282704957484) (lf 3154436131) (lf 3154436131)) (node (lf 106115624304824) (lf 1112497969007476748) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104127590573) (lf 882790194729222170) (lf 139104127590573) (lf 139104127590573)) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 1008916277358231624) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839069255) (lf 135799618797588) (lf 5839069255) (lf 5839069255)) (node (lf 140203773452463) (lf 7305793448880598712356) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7379454317793767399556) (lf 1116999920173121560) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132503030849705) (lf 1135001674567352364) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416725) (lf 107764153057348) (lf 16443416725) (lf 16443416725)) (node (lf 2040055) (lf 891820486949388356) (lf 2040055) (lf 2040055))) (node (node (lf 5838659603) (lf 1035935128356700206) (lf 5838659603) (lf 5838659603)) (node (lf 2023591) (lf 9371846801737359360040) (lf 2023591) (lf 2023591)) (node (lf 140202699612375) (lf 882780299124572168) (lf 140202699612375) (lf 140202699612375)) (lf 70927023808577)) (node (node (lf 158333969612824) (lf 1080989267981631588) (lf 158333969612824) (lf 158333969612824)) (node (lf 106115557073053) (lf 9372062992111659581512) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023753) (lf 8781650055176219508748) (lf 15504023753) (lf 15504023753)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 3959808045) (lf 774704908015599640) (lf 3959808045) (lf 3959808045)) (node (lf 13490512069) (lf 846766893926080548) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 1071946879858491428) (lf 16175194289) (lf 16175194289))) (node (node (lf 11745239175) (lf 131954482839664) (lf 11745239175) (lf 11745239175)) (node (lf 8855301943827497320592) (lf 900822190525055034) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255893) (lf 122057803939920) (lf 15101255893) (lf 15101255893)) (node (lf 17114833147) (lf 8781650087062056714310) (lf 17114833147) (lf 17114833147))) (node (node (lf 10330428896601853558792) (lf 900827140340645946) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 9298023798844391161900) (lf 12416622745) (lf 12416622745)) (node (lf 1056865) (lf 8781713103371979554824) (lf 1056865) (lf 1056865)) (lf 3162371)) (node (node (lf 29140078370853) (lf 810731505474502680) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 9372081032898448162936) (lf 4362592287) (lf 4362592287)) (node (lf 16174882985) (lf 1062946279015677972) (lf 16174882985) (lf 16174882985)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3211649) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 9371846792941266337816) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480325) (lf 135802303938620) (lf 15906480325) (lf 15906480325)) (node (lf 2056371) (lf 122057602613328) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 878300894658461736) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 1135017067730141256) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711950537) (lf 630578719991365640) (lf 16711950537) (lf 16711950537)) (lf 8389500989)) (node (node (lf 120407194837147) (lf 1135014321366990912) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 9298023803242437673012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13134604257418382426180) (lf 7305649320498383061004) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244301)) (node (node (lf 125906229502117) (lf 123155772473440) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1071955126732570632) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930605) (lf 1071938082557263892) (lf 68727060930605) (lf 68727060930605)) (lf 3260741))) (node (node (node (lf 9740205152082650513412) (lf 131954482741360) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 900812294920405032) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 882808893070671932) (lf 14698586323) (lf 14698586323)) (node (lf 16980582645) (lf 8191246184813662093372) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516339626131) (lf 878307491996762156) (lf 99516339626131) (lf 99516339626131)) (node (lf 466983) (lf 1144037461124431968) (lf 466983) (lf 466983)) (node (lf 8389402709) (lf 792723703497785352) (lf 8389402709) (lf 8389402709)) (lf 115457101795695841518534718)) (node (node (lf 1302559) (lf 1117009268907638868) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 9298185939426093072448) (lf 68723839311925) (lf 68723839311925)) (node (lf 134705543946405) (lf 7305793435686459179020) (lf 134705543946405) (lf 134705543946405)) (lf 3244315)) (node (node (lf 11745435815) (lf 864790094165835828) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 1112511163147206668) (lf 1614019) (lf 1614019)) (node (lf 8855504637150434525356) (lf 8707755000186771390490) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 1135017066924834888) (lf 11342766217) (lf 11342766217)) (node (lf 127008023044231) (lf 96767358427162) (lf 127008023044231) (lf 127008023044231)) (node (lf 1144046262788341934) (lf 891802891542118436) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 17985536013) (lf 107213659275304) (lf 17985536013) (lf 17985536013)) (node (lf 106114751766697) (lf 954858788983832622) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641372183) (lf 135802974240838) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 107760730112068) (lf 2039929) (lf 2039929))) (node (node (lf 10671562903) (lf 1144021519413788718) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 9371954888128416448552) (lf 4362543157) (lf 4362543157)) (node (lf 1008928926708973726) (lf 891787498379329544) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889590897)) (node (node (lf 158336117375000) (lf 1080990367493259366) (lf 158336117375000) (lf 158336117375000)) (node (lf 139100905971885) (lf 9298167937122211463254) (lf 139100905971885) (lf 139100905971885)) (node (lf 16175128745) (lf 1071933685718958092) (lf 16175128745) (lf 16175128745)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 163831125229612) (lf 6641602569237720039448) (lf 163831125229612) (lf 163831125229612)) (node (lf 13490512009) (lf 891811143516471332) (lf 13490512009) (lf 13490512009)) (node (lf 958515) (lf 999902483181191228) (lf 958515) (lf 958515))) (node (node (lf 11678122118) (lf 878294296917508126) (lf 11678122118) (lf 11678122118)) (node (lf 434227) (lf 1026922980091658298) (lf 434227) (lf 434227)) (node (lf 15101255881) (lf 130849266335795) (lf 15101255881) (lf 15101255881)) (node (lf 17114816747) (lf 1071965571556163654) (lf 17114816747) (lf 17114816747))) (node (node (lf 101715094446217) (lf 1080971125435793466) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 8265105209906579554348) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 7231790286609372577804) (lf 6913040483) (lf 6913040483)) (lf 3260675)) (node (node (lf 88253503491431971867082756) (lf 1080947483117223960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 1112479277041090568) (lf 8523341883) (lf 8523341883)) (node (lf 1080990369708572840) (lf 7305793440084505690132) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3277117))) (node (node (node (lf 11208302727) (lf 107212988088350) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 774706007795662878) (lf 103915728511117) (lf 103915728511117)) (node (lf 663623) (lf 135802840809540) (lf 663623) (lf 663623)) (node (lf 9224480056518695862450) (lf 1062971569662165086) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 954870334661230632) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 1080980469271363668) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867253227720) (lf 630578723212591112) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105000128748)) (node (node (lf 981886983818403986) (lf 1008916280780783688) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126004373065261234) (lf 8265006138411358617658) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789637) (lf 8781388846397831544844) (lf 15369789637) (lf 15369789637)) (lf 3391763)) (node (node (lf 8412490009117514285188) (lf 138548935262332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8657575999) (lf 806234502648332300) (lf 8657575999) (lf 8657575999)) (node (lf 1639378441600868396) (lf 738675006653104154) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3211601))) (node (node (node (lf 110511187370119) (lf 107212853936152) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819243183) (lf 1134999475544096808) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 103362079621180) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 999902477678149692) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525703317) (lf 1026927928967725100) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515699) (lf 1144040759659315302) (lf 1515699) (lf 1515699)) (node (lf 23354900564) (lf 8707601867903835865096) (lf 23354900564) (lf 23354900564)) (lf 140203773386943)) (node (node (lf 10671579287) (lf 1026938375871692886) (lf 10671579287) (lf 10671579287)) (node (lf 11658900736126696718380) (lf 9298276011418640646208) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 13208400242012121219110) (lf 8781532961585907662860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178785)) (node (node (lf 15503515811) (lf 1116991673299042356) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 1112519959240359948) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1062934181703188506) (lf 1957999) (lf 1957999)) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 1080987065535823968) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 891811142845382682) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946257) (lf 891802894763343908) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552868493) (lf 107214867234874) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 1080959578550435886) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038163) (lf 1062958375723958342) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756623416) (lf 8781713136357328388164) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10671546503) (lf 1008913530995081268) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 9297969755648862617644) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 891787501600555016) (lf 1843297) (lf 1843297)) (lf 70926889525313)) (node (node (lf 811043) (lf 1117024662070427760) (lf 811043) (lf 811043)) (node (lf 9298023808194401697964) (lf 9298240000213807661152) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16712081637) (lf 7231862348601457147924) (lf 16712081637) (lf 16712081637)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3309947) (lf 13221568645) (lf 13221568645)) (node (lf 3020201997) (lf 8412490000317058220056) (lf 3020201997) (lf 3020201997)) (node (lf 1646729) (lf 135800692539428) (lf 1646729) (lf 1646729)) (node (lf 2056437) (lf 999906881227702340) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 1008913529518686238) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 1135009371148746810) (lf 1482931) (lf 1482931)) (node (lf 14430052505) (lf 12013535312) (lf 14430052505) (lf 14430052505)) (node (lf 16846119099) (lf 1071986461069115472) (lf 16846119099) (lf 16846119099))) (node (node (lf 828746454143238280) (lf 900827140743299136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9150449853405299277976) (lf 9298167914032467279916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504007331) (lf 666609719254876172) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 95119098552483) (lf 94568470151212) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575599) (lf 882803942382665736) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 8781532965983954173972) (lf 16040960235) (lf 16040960235)) (lf 3375425))) (node (node (node (lf 1630343) (lf 107214464483380) (lf 1630343) (lf 1630343)) (node (lf 130304812884133) (lf 1008893188419354654) (lf 130304812884133) (lf 130304812884133)) (node (lf 909383) (lf 12013928528) (lf 909383) (lf 909383)) (node (lf 8121131093) (lf 130853695914094) (lf 8121131093) (lf 8121131093))) (node (node (lf 46732801122323) (lf 1035935127954047016) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859460757) (lf 1080981568782991446) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867253129368) (lf 666607517010395144) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1139548161054703804)) (node (node (lf 103914386186381) (lf 1117002671837872200) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 8855337980866691924032) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 96766419140620) (lf 16443613413) (lf 16443613413)) (lf 3277077)) (node (node (lf 1368103) (lf 1080956279210246184) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 1112496869495832588) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507057823917) (lf 96767358664730) (lf 132507057823917) (lf 132507057823917)) (lf 3359063))) (node (node (node (lf 92919001391241) (lf 878300893584719896) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040583343) (lf 864785696924631084) (lf 16040583343) (lf 16040583343)) (node (lf 7852433477) (lf 891820490371940420) (lf 7852433477) (lf 7852433477)) (node (lf 16443547829) (lf 8707863105269526151228) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 1135014320024813612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023609) (lf 1135043456009207928) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 999895883427069960) (lf 53332690001951) (lf 53332690001951)) (lf 1148553160883421374)) (node (node (lf 122608365592731) (lf 1144031966183538774) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 9371909869724328706120) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504007367) (lf 8707754992490189996044) (lf 15504007367) (lf 15504007367)) (lf 3227941)) (node (node (lf 8486285992611741450374) (lf 1008908580776837178) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221260487139332) (lf 1112479277846396948) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 69826572574767) (lf 891809494249029668) (lf 69826572574767) (lf 69826572574767)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p34101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x417e4a289510e1a25323f7c7ef10321f3a82ec15320b7005405a502d8d721bf23c6d02d0f194166029803b01090d6616083c706b12b163678ac4a0af02744315055941a28143868a08a0a71b34828c52f09e9413e1608358a09b0bec140476b8ed6039441d875aa0971b3c82150498ad20762823c5a103b1175e36785d6a08b003481a446d88da195a821cffd0bad41063648e7c904b209431d4fef868a01ca562cfef158940fe0a4903d801208e281dc04102b603440835039868a37ea81bc01703ad40d600b81d280e70dcc0a38ee50f6501c600c844c800301cc0008070a0671d443bd819681d303a43aec82b0eb940c60648148a05f1dac816c83b0f9140ae0f7828086af0b041ab47778ed620ec3bb502980a602f405b502780a600e405e80888efb1ef43be50258b8e171432b4ffb9ff60d14811c79120431dc40a3501f83b20b54189501da0363aa42308ea4a037116c3edc4591d5d1d9e3b387daa03304ac01390178192038a80ac01d0899404e0938100a0231bdc28c500f8d6a0d5a806c3f50cad402e29184f4837b041416381bca0130ccc1f2500785aa0412802cf151019400e23d81048f6f20643db5001868a0dca3aac7bd0ea91dee40c877a9fff20f43f54ffd90263c2427a4ffb868a08da7fcc0b90176014c0624ff780a602f405a4ff5804a3b8a7f9c0d11fe3139c0a94fef965e02745054fed804a02527f5c6950d2214727f4c4351e413f9e012806e9fcb3f440648fa68ee320643b84fe3807e022a7f0c059086210727efc1a904d13b8e77180949fbb175c7edc8150fe13f6616282c300413b8e77185d69faf1604217841c9fab1fcc2794fa380623e8a7e9c22b026e022a7e8c02d01253f3e0f281c69f9b14b42344fcb81323b8c2ea48158fee20527e4c45101553f1e02584089f8b181c2264f558d220f247aa46fd8d221bf27e1c03f087610227e0c6a70d121c142ff86ea9f7f0afc07a832f05cd0d5616083549f7b066c7704fbb8b0607fa7dcc7cb0fad0d561e383549f6f0cdc1e183e48e8f20ac3a34fb587260fa2407c83d101d1f063e082cc9f6712ec28e4fb187860cdc1f5434f85720d3a423c849108d3ebe18483ea9f5b03240a24fab9f4202527d4c093000605123e5c83d0f953e9e0a28fa59dca1d2a7d1c09307f63e863aa87bd0fa53e7e09c80868f3f20cc3cf4f9d81c20b323d8c8490f611a7e343869e9f3704447be45558aaa195a7ccc11108d6126a7cbcf6705993e561cd85ee9f271a4428586fd061212b27b4c2b70cc23da27c8c3c107d53da6343831d1ed13e3e1168f8d860e0faa7c5c3cd0c253df6343865f1dbe1a743efcf7d0fbd3bc610382f51de21e0a7c4c1e31ee50b3615b82cc9f0f1a4435786f89f0b210c3ed4f759eea04ba7c1c51d0a653e0615f838d065619ec1734f7f853e09a27bec84910593dee3438f7a9ee70c9c3438f728f1320843c447a585821aec1ae474185ea1e943a08f7b905a1a727bcc5e30db93dde3e18831906620c27bac73d106d0bae15f82ea9ebb0b047ae4f7384161a747b8c789104220d27b7c2bf06560b9a7b6c55903ad3dae1938687056e19840d78f698d3a0b2c7b3c79d105d3d960c8874d1ec720f43bc4f618c961b5a3e2c67b0db51cfe39f87c49ebf0f0c1f54f5d877a0d527adc7e3100f2084403476790861d9a411c741104618ea7accf330ec93d5e3ce87668f831f043cec8430f393d5635d86fc9ea71d043d282f48f0f1f0c419878690072124401481f9042207a7a8c5ef0dad3d3e32783129e9b160c1894f4b8cfe0ba27a4c691079a1bf437f864f04ea0c4a7a3c42517853d1635786d704b21b6a3b4c1d30ae11cf639e87689db30b0476c4f4385821a4435d865685cb0afc17242e9857e0ba27a0c6af0dad3cfe3648e409e7b04e40454d63847e09046b14ed98d763b626a4ce05048e352279dc41107f238ea79cc4111a193cde0d882069e6b200c42487829e6721243ef4f318d5e1bea67bc24719ed3cbe3af80e49e5b06840ff475f8f9e1b8640c875e85c70afc17146dd8dc218fc36e43ed85820d521f4c3ed05f20fa2795cb6d17421c945d24f2996e22ea43848baa9e4f2ca43878b409e4b0f0c37e4f2380820292790c4a508353c7e13084530086029a76ac8110f9b20ac3e6449d8d1a12723d4c0451da91e6613882f50f3220cc3d4441d87e2107278ec04508a2029a78dc253014d3c66162811b1db53c5e05a80b70112021c09083cb06723b6a78ac83b0f193c4e04a87358e9e1cd43e683fc9e230cac1f34f0f812e3c3627a8f0b8ea23c2640c87ee9e0f15341fe47938a9a00dc1fe47398e721e4a782c5bf08991e063fb87809e071acc36d4f0189c6195a77fc3cb06253bf6273844c9dc300bc77080949df708a40444ef9866a0faa77bc4990c761f8477ac84310491f5641d87d49de70bd43cd8ef190921e92777c21b01113bb609581909dd71e3441d874a9dd3088c0444ee7879e1abc76e4ee590761daa771c8150fee1d4a770c1b90e9e1dfe415877e9dbf11ac24c4edd8d22143437e4edb8d2607cc1894ed987920d7276bc3c90d760d6276ac451080d183e348860f1da707ec2c44ed18a6e1542767c09d02d93b3618b82b7036a0db41654ecb844e08541894b998d161a345cc4ec9862e0d841ee41c78a6e15da0dfc1bf038e008234cc6870d31) (ReplayFast.packedGroup 6 0x14403681270f9a0ff42a28fa308f643dc6da874b1dca011c87e8101018a0054063814502de02d279acd071ad60094049874f0e8e014403681271dea0c947d1847b21ee36d43e683fd0e961f5463a8c791cf242047058f35008e12548a480d1020a0b5422e8e7702fa139c28e8159229a0f248a7c05b00ba0c4a8a6ce791a0e35ac01280930e9e1d1c0368127024a056471a8d6b004a024c3a7874700da04a463a8c7318ee31e48a58313075244c40f08832a29709cc05d51499ad643dc6da8e792102382c023802501261d3c3a3805100da049c77a82010f9a0ff42a28fa308f61d2c7728de102d2040400a801b018e075c0a2816f016a02ec143826aa0e705ec8394f35882a117c0f28f351031451e33a86a305c945160cd872ea28738d412a81d6a283113c89fc48d08091dde3bb8190a27b066c898513b802e076289ccf530f06082a89bc6150b16186289ac341033244ba899c13b02660c4a898c341225f091c11c8eeb012d44b61f88f04a25700ec79e512980c60c4a893c0c901c9449601d81390201448e31885eea243127c23c511f8b7e3bf288ec3c70f8d446e2198e6c8e6b1cd40495119825601b21a6c349069a1e9a88bc45304c2010c05551159f42403a889c6e10ea144462c2841e9f87113c7e1510f812a27c40d789dca21b0efc1f2510b8b8644262e08656a20f1b0c27851058a8a0ff2881c3ef089e1132880c20100dd418622790609de316fc3158ef0a107006c0eb50618ada4182084d08305cd040e084800f020543fe2748656a1fb095410e90fb808e075c00d8100a1f30f143e35063a0c6024a87bc4811f4543d636d86af0c2943ce12d8e34a1e312040724fc38ac23f0a877c48107f543b62b084390f5143ae12d8f1c9faf3f5c73d50e98d8617aa873c74b013143962178406a1c7012c2b6840a8aab157c2aa50dfa1be39ea870c3cd0df5437e1f884331e42118473b50dd88663c8286dc8070ead4366024856121a9435e7758234a1ab123420550d38d8613da868c439080d433e2df862d0bdd43362df862b0bdd42ee85d90cb8b861704864c4850916195a863c7d3218b1d5404950c38062109c77a81b107f943062b181d6a17f18c42b185eea17b19e436d50bb889e18c42b085eea15f42bc7d650b98082041a85bc04304a6028a84cc035213142d623880daa1671ce411a50b18236047c01050afa05e403a856c19b046941063e8881520821762855c6510ae142a62c08418a14f10ec20250a5880a021c25a841aa147129420c50a1820219fc0e7832f05c9427e21383faa13b1534213907aa1371fa427950998baa3b5480750978ec2205a84ac451008a0292764c1a31d91424e3fb8804a12309dc1ab508f8342008280ec4890cad406e01680988adf160c309455d8aba15bc32b500f89020ffa7e9c57d1e853f3e01e821b01093e9e06881529f3300940494f179d960ac2778c5810c253b7e13d80b89d9315642be854290a3017c05d48498446022a421c6bb07920d5a420c433083920fe2c0841c907b017c7eb421384260894189483b80be02d2419c0251de120ae0298f16905300c47894827805a3e9a412c03b1fa520863468f9890331a2c7e741c78d16071a2bcc68b0af115ee345857a8aeb1a2c2ba45778d1615da24cc68d09311ffe3468ede8d371a1c34d469d8d0e1a7224dc68d09351bb634486ec8ddf1a2437746eb8d121baa165c2b705950b3e15b82ce8ff30eac76447c78582403a3ded01d08ae406a3c5c7c70f151d6641987588e771ef439d47bb8f7a1eea3cac7bd0f291dd63de87748ec31ef43b04731907a1cc2066c7f901991f963fc87e48fbb1fe43ee47fd90421ffa3fbc84310491cde42187368feb210c42047b990861ff23cbc8490f2d1ab63fb86ac8f5b1fdc42847ab8fee1ee2089c81902251cce41587328e5f20ec397476390761fd2356c83f0d5918ee414863a8eb3209c31d42f58f5a0bd23abc7ab05e9044e3b18112819b1d6406647378eae0332005c73700151cc6398800a8e771cec00547338e66002a397c72f00153f0e01f84069f830fbc7e143bb87763f02798c6911e613f1e1f78fc69e4b1a44792442187e2108220cc3f108311be634886f886bb0b041ae435b85820d6a380c6910e011bee34886fa88f30fcc23c440587de101237fc6910dfd036e16280da85cf0afc1734ed38d263b4a2c4c6930b113b363358ecc883f0fc420f441b87e2106a2a1c3f50a85100e1f7840288170fbc205440987de1022203c3ef080d069e16181a6895b1a542564b998d0e2e623d4c3ef0f513e9e0648fa70131423610e81d6a11709cc796508984e60c4a843c5570aca195a0d5c1ab01c5421613d8612a107011c0eb50818062093483fc54d1e2541f612380949de33f9c03683251de13cd679a8206a0f70ff476a85d48e931ef43a4408f84520236046800d011d41e636784f49deb01447f347a785ea18ec77a87a683bb088418941d583ba00440ea507780ba09f405b50758cee1b7a237c46f09d941ce0bb8312a03b407422e845f1d7541c621f8086a0df3f6c2ec506d84560c4a835c10502cd1ebe17a87c70f5d1db641e876c9ec720c434c47eb9ec61faa834c5bd0b7614ec2c450678cde1b62832c03d0446077282ec4e702fa4172831c7450e9b20f43a6506187de012c2034e6b8d9239aa76bc2c11dad)) (q (ReplayFast.packedGroup 6 0x17c6da8d0702560334022845107de44c4202841b1e4212d42578e770a4a15ac4da5131885a14e668380cd008a11447368439080a11ec6da812b019a114463a8c7908be39ec89891351cee1cdc06687f30efa14e476f8e34a26b0fbc77e85c70b8a4322898c0cd02ce42542b5c0bf1c69156e2ad856b0cad3b7e05f8edea1bf07dc29f81a6a13710dc41f44bd80a603045198213097935ae18984bd826e4162066ce35097a066c6b584bd005e033402980c1016e08fc04c8eeb229941b610b906ca11304f409a8312a027446c2928ee5213528ce05a8a33016d3f5e19782e69e7b1d843f944bd819a382c01e8053097a398c7eb90131e7a35ac01880cd1c1600f40298db51fa21d3c3a8875d0f9a1dec0b6900f0a8a088c04581270a7242240a88153017613ac861c3c506ad42461fc8946a113006c06381d9058e038a809ce0b1fae12f47319013019a00f40298f3d84463cf2809cd6b0062378404987511e121d3c3ae874b1dca36d406484811f5a13cc0c480e4a00f09f413f83129f9f014c0608fce9faf10fc0664f358302060c1894a338796422225ec0cd097a38d4400c03d00a6030477747378a4a13ca25ec43b01991256068815683c311340ab86bd06ad06ae0b780ba819b341c25e81e1019a398c2138494819b07840668d07097a0fbc0d58e6d00be3c8473b84611fad126611f81bd833645320d5cd6b004a024c3a8877b0ea61e040288499035636d4246804901a2101420491410886151473c824d037a14e489e8158837b049c03481bc835735ac01280930ea21dec3a7875d0e8e1d2c63a8c7901ba04ac0b6806b035638d4063853902a6054422186bf0aae003484880ba8aaf10142038557219114e60b7817d0322149473b449980a235ac01280930e9e1d743a3874b0ea61e046f0816922a612646da80492282102473c8545049a45140638009020e0b1c0dd449980a204ac06481ab00d5078625e81e1092b39b402f90de83c335ac0668d07097a078473190811cf20094049874f0f9a0ff42a283fb08fa43dc3a3874b0faa31cc0288ef5218601b471a8201035a050409486310e5e16dc39b85730fc212620f0cd6b004a024c3a88f090ef61d2c77287530f020fbc0f08e6d00be3c8420d8e770a4a28cc2798db508f601248a08405081239e42218545049a12540688021033244d40dd8159058e05bc0828127032112566f08169202507860d48d6b004a024c3a787470e961f543a9881500a23bd488c806d040236d4093848d009245042048e790a8a159412681e102d2034408282e50662137424a84150ae6175430d85ba83c309b454040cd9ad6341c01280930e9e1f343a3874b0faa31d46398c7718f2382c8a481412262398c400800d002e013c02f805b00ba39b42138ef51e6a0fec1fe90f700da080423f847d0a8a36d4094812d03b2033416a872f0626078429c83a90aa21ff43ab48019c1644c47318d07097a456470591311cc645246b58d07004a024c3a8877b0e9e1f3425e8c7518f20fec1fe90f708f615146da80d1008e200473683f11e42106c0108e77095206842929007107602ec0628277052a0a348aac3130d4616f2803c04701a205bc0bd81910626049c80348019c1635ac8988e631a0e43dc6da80472292034401280930e9e1f341fe854507f611f423f81410e8e1d2c3ea84bd18e6014477a806d040204a479a8e79019a1cbc0cc802103ae219412a80c4819b033439b88010fc2154429b84989e6b172479a51319a0e12f48a490611cf2012c6b5802501261d3c3ae85691f8e101c23d848d088605b46da812b01ca031c004913102ad28ce06e812b02da28cc25d8ac88387070c01051499a0e12f48a490611cc6455402f8e6d084e430a8aac4bd229241847318d0722b245528adcf21107e39dc8abc4611cf5455625e914920c2398c0b48de11ad6341c01280930ea21dec3a787cd0e963b941fd88a321ee11ec6da8047202639dc79090c31cd9452625e8d0722aa398c8ab805f1cda109c8a45157a2ae45662138e6d21bf20fc86f515782d237846b5802501261d443bd874f0f9a1d2c77283fb2292228c87b847b1cda36d47908047202639da8aacde11ad6341c01280930e9e1d7425e91530ad23f1a809c52502ea446c7d68191018e404c6da515388f612346da91518256449a8a5c2f90309446e0ba8144835706ac3975063a0c6446225ec4bd2235202609d9006897b341c21c8e63084635ac7d1847d004a024c3a787cd07fa43dc3a3874b0faa31cc0288ef500da04a48618141097a06b439780cd0e6e20243f0849908be206224cc41508ba126225ec4230872398c86184bd02fa450e22e8e76897b35ac2118d070872398c87b8db51c160094049874f0e8e011c79a8ef504021f341fe8545097a005c8a150fd84fe3fe225ecd6b0846341c21c8e6321ee36d4705802501261d3c3a3805100da049c20690c301a23e8c23d8047020a0b5479a8ef504021f341fe85451c6a31d463c863104aa452c0eb80bb034609ec13b8589062616d425e8124a187341c6b5802501261d3c3a3805100da04a40938ef5064a1f341fe8fa308fa11fc23d90f71b6a1d2c77287530e7231cc63b8de102d243f47058549218606b4101872f018e0404006914d017605bc1a68146a29b09bc11a50fd9bc205a479a8d071ad60094049874f0e8e) (ReplayFast.packedGroup 6 0x47e622b8dc700be116486e8dcb08b6374a8fbc1110ffd44460319110a253018489451f588a210128f9c3cf02b147c603f8339027d47be0be8158a3db20e434e5009854240228f5c045081547a6028842700d9479e10e81d4a3cb081c8f1cf710d39478604e826aa3bf0a9c1f451dd8782475a3d3c5370f4d1f663ec8000a3b7017c20d51d9854216f28ebc33507cd475615385bca3a71a743dc882ea3a306c40d98376a02b40540ab51cf807202928e6c00d2275472e14d83e8a393011c082801b03b1471e1f4833ea38b092404c49c99392272c1fc89d0965f197c34d4b258cf21b5a590c50d079e1bfa4f1c9e508ce278a58fca7d14f60d8453f484180be210258dcb191636090c11e8d549637091458ccb19165e2c7c1b08b2496332c64590836916352c661b2836f163146e607d91b8a387337c4138ce6822b046408a8020a38310ac015806ca37f00c404a50b9857e0b1485c51bd805600a4619473580621cd28ddc11d004146e634082e8a36f00d41fd51b58cc2459a7d5c0311f560fea8d9c44b23631a4c3488610a35f018420e51ad808e03fa8d5c4690baa108c2a28408a3533f448d3cf0b09e546961e5828086b31ad41ac513d810e02240f79088905700e489e4431807e10c441551a38fde13da3ddc7bb0fe546863ba87f2a33f0fec3f784f2a33b114c791519b8062024a89ec4532279466621a808b0982106a7abc2cf1eae04ba8cbc1e5041146562cf81d68beb197434c45ed8bda11142fa519380d23dca8c8c50b1e49463e273815483eb00847ec81f506253bfe327864503f63bfa8c4c6b10d6611328a0c049085a45028c2c00d002e076a8bcc42b105145ce330869ca09f0ef4827515b87160f9a8abc05f016d453635386eaa2930f343068f30a2870e647df4f078cbe1c3c7834359829a0d622f0c5e10db944262df85f0a1431abc37e5093849a0252736c62d0c25172e0428e6d0b96115c6824f7784a602aa380c3cf0e01172e211802b0b96115c22d8e331ce609ec05f80b71e36003470480a70476096c7388e750a9a188c83d4f1b80863c6a0cfc19b033e06747bb45cb8056108c22b845b1ad238cc739862f0a5a3e643a787510e9a1f3478487d707fa13d47e685450d86172c73885bf0bd5418e8498818a0830b2c103901d8f121e827f9d1491f4d3dde10385519eee15427dec44b0bdd3dde3dc87849e0f1a6c7bb83dc9cf7009c88c4e7989224072736c0850872398e22b8e609c6b1a3c2da4e0b8bea17bc35891089a0f087412a82b298f315848664c7584de02e23ecc7490fb131ce11f8fbc8f1b01442b5c02520c514e62b682550816432c2f741b9833606e2141c0370f1a3c1a10fc5bf0c2906fe0be8ff2819b011485040cb8cfe45e2042c0cd18ea31e429c8041019615ac6838053017a3c8c051844108a63fdc81491750506087c04281bf04cd087e2b58d07027214e20dfc21f041e06fc0678312850712f4141811720b115ae2b58e7918e603322b5c56b00be0fc48ad8e35230a382c731456b8196033429c80411cda39e4229856b014939b67368e35230a398c2138e0b8056032c0668539008202fc73b80a31c1608ec2a6904107f939de05f90b6835709bc0d540cb9cf6017c0658e77086620fc8ab5071827241c2879c6b5209d40d609381049cf739b406591429bc3123408240cb98f231d40658539019a45cc7fb8181017a41b463bc13920b1032e8ae80cd019639e4639d0f3019a114c29c80410ad6029a154c74900dd032e8c28e631a0e39b421380510056033429c815b1bc231cc63b8e35055208ec1298e0b0a9a066c1fe91890fa21f243e9816f0f021ce4772872f0e92051c0dc823508be032c0368349064a080c3cc42a9a30a398c68384270056033405f82a91c161534120819b13ce0ff483d89e30fa2186c2d48739229a0ab2154c0cd017e46147318d07084e014401585390082463c3e9874908be01b40378e7b024e080413d82a9016e03f481a518f819a02fc0158539008231d463c83fd0a8a08740ea81d705aa005c8c6ca332317060405a42a9819a02fc8c28e631a0e109c028802b0a72010463a8c790fa61d2422f806f1cf6080476f907704f60aa40c18181062602dc1958015020946260668edf08be39ea8c3c4e509c6156a8c2c0cd0a72460e0208451227d4606272844ca2ff00dc2a683fea2fb12a420d517b894a10cc85450a181a240ec8508fc8a2f3073c1724fc3887a3f0a89fc439227d45de0448087026a41b48bacff7079640a28b9c1831fed44760ab911d02a545c611181d8a2df10d4415516ba2d60fea415c059083a20ac20d4fe980b20fc47f4509b80b2426a8b6c481214a45ae3f78736a2d31b2429784f8a2cf0c7434d4db5861a0a0229cc539019a3fdc05e8053007236d408b90709b6b03347fb9029079602f4029803918ea31e421f906d011114e629c8e631b6a341c09590ef1cda0fc402f916722b7108c8ad5167890200d485291658f9e1f4c370874922c3458407250ef806a01448775163886620fa8b0c00500d9457e35e90c2a2bb017c86ec3f121b94566064911aa2a71aec1e486faa2930f1c0ab50ef884e44643a287cb214b00d48774539819a11440228539017a02940b391451cee429422e8e6ca14b014c21890a4a28b05f47fb513d818644d612d80a6a2630f4c0c945398a72))) (q (q (ReplayFast.packedGroup 6 0x47c074854518964b1c2b18c2a81d3047c0a481bf023e31742a2811f006203a48cd80d102ba1d3c39a87cd08560ffc5dc847b224906fe08f8c5d023e06fc4ed8c4b0d9a31aa4f0cfb908d103a60748c008293052460b41bf93c2047c0df8c5c9403110c22585f2837f186c0a481bf23364b243a6804f0fae115c22c8fcd183a30942119200837f047c0748c0102ba06fc22c8c6493c3047c2f686c318ba276e8cd852d1e1918e635a87c48c6f004c00f81d2823f18c408f455185a207521c0c0d102b10bce33f82e485e31a54090831285db0e7c0a683a6857b1a4c71a411f857a0bc417682f30c6e18e415c85c9023e06a42b1821d0bda0ab413b87c713c2276c50085511e6d0af6178811f0ac6341c10e85ed071a075208fc2b505e2047c15e92c9009e02cc1378c44857b0ad417882bd023f09ec2df91b12472185415680b9023e0f3c76542f185e20e042b185ed0d8630a46174c7d865649b2617c2b9056e00c497380930ea61eac22d92e118f930a62b185ed043a075433d827b0b7e43d21c0c2f100624a4c15c82bb006230bc11f922e85e30bc41c08563043a17b40ea838d05551e1e2c092d487030bc41c087869843013c05d438187020af60b782bd057200c404987530e961ce47728143258632dc614817d08b2330a1c0c2f10b7e4b548d886150b02160c1c08787a59602ea1c0c2b502de0f3c1c0817723fd0e0615e82b90062024c3a58ee50286308422b8c1c85e30d7c137827704f60a441468c450352158c2f681d51e620e641c082ed05e60bc415c8abb158229b455682070e261e1c1ee4c458062311404987530e724b0e22d8c39047e4b0a622c2b90576311411f92e323354b9e01880852527090c94992d0a5cb04c482c52e39dd608ca970c24306e94b7e2a292dd8d8617b296dc2db03a94b6606080b6a4d3090c9344f5786363d5a783c3231e0d155e21c8556a15f00d485747df8cc21f7a8ccc0592331033606691ea9ecf0c747b3528f8e2e4a3a96bc65d0d39341e3188d06a2b70cac8ad52d584f639b285fc255217d403e01a900ea583114c96052238076488a939c3b724e5486e330921aa27f012489f5173863a45ca890c4e322414b4e0c183cd0175499e1c59266a50f0e3494351f5808a47d28f5c45123d546e619791b8a28719ec8a14ec98b8a3b22084c10903a948be04a922f0ea54b1e0188249258e0252968c2b90576090c11c52cf877e475a891c54522454b3619583eaa58f1d4c3c092c6a0e300ec83852cb809e4b220a4d19b1f4a0af415c8148a5930af415d803125913e2e7c58610a5931cbc3a5919a81d300c415e82b71fa212040745229808e48a288ac031222a3f42963c2bb056e00bc0dd40e981d21d3a962c48122fd44662288f1a8e871cbc3a191189f9301147e452938e724a4a961c2b9057608e2960c263014d4afe29291a89ddf00f47774fa19f42406a95ed089011510f601f843d1df545de01c9176a57703b401052b99d960aca806c05f22c539f61f9900c9ceb39d473e4e8384c217ca73ac45908ae3a0c8ae8e74a2c302fc91c47618a5a10ac015848102563f543a4876122c14ade0ad81bea56b017c79052b38a8a100a86ac04921a94ac622b8084a55f113c21692ad8ac2100a871c44f21c54aae0aa815901a205b2944c04101550aa615487d2a2cf014c0609238870b0e1487c47df821a459c3ef849c9ecf4a247b391b4a553114c05552a781a20542847c3f100c6423a952c66b05994a8e3358367252d4a563319294a54313fc8fb529f8d0203ec7eb529d83d617ec0e3529b8cba4a66193869aa52f06d416552958ba21aa41b586d0965f0ca4597469f864e1a7a7b1c7c310621a7a422cf6310894a4e3a98094a52301a4105528f8cb61a6a946c1e3040d4a2e33382cca5131984165528786564a1633d82e4a50736541208d58a5030f3437f527f878a185293ec66f1e8949ee78a8236a4f31fd441750938062424c7d0917ea4ef108c7d55275828a3e9404b52738d561bb2938c32d0cfe072c174526f8a8a1cd2936c3c107cd49ae19882e6a4d30d1404c83750f6e1d42933c68101fa3dba932c86b004144f61e5913c9f3f00ec7cf526386720c4a930c38f07d1497e2c28f2ca4bb108c913525b80be008292cc2d10442074a92bc15b1e4549460219250a4ab0d14916800918e9494e2248618a4a30974055524f8c1a18ca926c3d3074d492e186822ca4930cbc171523ba4763902923c3450471491613d9243817e455a920ce8b1d3e48fe13d9156a47b19d47df523b9d2618bc22d8e9ea47309ec05b4e679aea090c733523782de0f4c0ca5037801a40da91ac02f246708fc04a5231875a1e623b9c773245f1ce411c522d868a0522915c32d05c548a616d81d2a44f017c41f522582ba06fa911c0cf02620412910cf0b012d487e22d84591d353ef62218fbca43b00fc204521b863a0b3a1dac2b9076a1eba90cc1e50af314dc2bc521787221b7280ac4eb06a6405290ac56308a60984866521388a6098c05450a78072114485352118a4a41e263acee51e2a051c119816f18e9483e015842b07f5483601883faa3f347e46e744f18fde13c2905c5630bd9482627a90c5a18a1fca903c0d908f1469e8d380989e430fc42168f20a40b3e94049520380be48061f88f20a3ff3b2c18991fd87c20aaa8fdd1a7012d) (ReplayFast.packedGroup 6 0x4bd299dd33f08d311a499d900d0c464d22234d00d26be091c01880950e9a1f5c22b84690a6239329b5c32b06254d8e9b18fe9201a4da622c936788b639629b2c4591d894d8e039935f25ea014c048908108ae37fc62d8c59087e2124774845925f2391a9b0c54510514d7e22b8e489dd300f4774535d80be10748d2d15703f646929add00d1bd54d660038234a62308049885323a2ee46847d653098c3e4c8a97ac45b08ae392a907d0a50fdf1fbc8bbc48109e5405e29584689acb1a8c18947c98d1e137a20fc3bf050101ce20f91771aca483c67e8e5100e638042a6802b04824d5c3648e5487ab04ac164901680e701cc727846108ba394c8068e4480e733f472891651b564adc6ef87c9010a1b3c03987451ffe13d42978e5480e739448b28dab256e377c3e4808518ba3184015824522ba3914028845f00da01bc096812900e60f540c38ffb03c61e623e4c02b26121f243e787d31dca3c243a492f4a6af0ff476aced50bb14c0e8068e1680e71b3c1a28373260601ca9aacdcf26a740346e053038f5606243f89078a5eb050412e816105b64bd4928847b088613cc27b851f0d864c0c1d38341077a051c1ae816f0d76146277bc47f08fa3bda8b2c02b025642942409164a5eb0b6c0b080430206041c093801b0002080497a530987fa0fec2a2847b26111d7e852875f21e14d469088084a69f0f0c37f531788664c5a907cd651abd034e24380d28f771eec1bb4d65a2ee107c6b2920f08b64d3622b8e4b00be116486e8e58a68b4574725533d8fae3f32907d20f201a4c72907d33d241e45ec9a486230a6211a43eb84570f961e4c6ff520fa2f64d1499e84570a5a483c3eb84692697188c726520f88ae1d846d4852d00563ffc3e5920f07fa11ec2a2930920f238ca9a4c4571c994d168069344a68f429424084f0a68b115c67d5343893e195a9a0c6bd06b54cf622b8e4900be4cf299fc45b1cb94cf622c90dd1cad4cee22b9339a01a392299ac3451801034e06991208fcf0ed43f34e85a66a3a128e4c47b23914cde1a28aaca66b458c73852eb80864baa999c34106e54cc602f84a508414cbe02f845b08b2437469553278de21b02984c04304ba058416d81070036076a24ac15b092935966b2932700be4c22993c45722c63572987c2d5239109ae023826a9ef7200c7bd4ed19da2071c40187faa06b06440639034a2ef45dc63191771f72115c62d5177883e45dc6af8e51264e38043c987d10e724c3c814507180a641c2996c7d10e724bca141c28325e54cae1ca81d8909300f421f88489b6b0c246da53298fa220542ed5327887e088c813532586de3d9a991c54d20f54c867b8869aa63f0afc16181d8a63b115c98dc4591c8d4bae12e9312a2ef107c8bb92eaa63310fc81353178c66284a8bbc43f22ed4c5622d84571d654c4e0b080a2a2ef00e405e805322ee21947ec5003818e400a988c54504d54c3e13792f2a61b409430a530b887e44aa975d2eb2613115c6ae530782ba055a135c1d703b20b6c13552ff887e4af2098c131019e0492975c05307e24bac05e80391fb245ba979c241215934061e28280978b006c0e9441f9a02107c7dc8bc51792109c64b4bc5885610945e2441f9a02318c34a86930846014c20f842518b543c6015812b019243c282dc17d20b60562680cd0118be108c21584251776194c32183f700a64bcc5f18c9f017a00e48138fd9044630dc2b8854d10d94bce02983f11fb200e45ed4d019a024bcc97f9300a60b14bc75547eb832e1fac27c530384ba0b6c0b083a4a60333f42138e44a5ef41cc2c192f6a5ff108c8bb92f31abd4bf613f818301754be697c8ff925f709fc13e9088a5f3088c029818301624bc484452f7a0e602c479652f584ba48a20eec21103b9035606a8158a1fb45dc11190fca5e710942158d0119f64bcc2119176a5e710946808d5ca1fb014c01e808b0446014c87e827d25e3160c79650fd827a422483990fc9a03017c68090dd25e11dae095915901921daa7eed2110d9e3f72978c423244e4bbe72984611c9d46b6068815d23594bb612e8550a5d3120439b438189ce0e02680d2e90856108c913845b1a01469641d91a522ad4bae7f484591ac14ba62119177244e359622d8d64a2ef014c05e9176a5cf00f413447878b7e1e1a971c52f07b20652970c053007a3f62157c27701720f0415741c383a2070a96cc1d51f020aca841c00f21054b5610c82d503a944060279101206d4b2e1a28df8a217056416280d922154b1e02992d8a58705b41c08168a52700c427a922f9e1602628c5c05b231547fe11f8c3aa30b05f4892c0bb002a056287ac443089617c282cc05d146540be13b80b89f731a4c34a805f08413e860188345245d3bee852902f1f5938d622d8d2d88ae3472683c5210a5634b2623c23f188d330e11382b298d7115c22c8d1898cb3e848524c4b8a1a144c26d44bd80b6060425380cf0266049209bc2290182455c13b827310760fc4029803b25ca41647ec8137097a0bc4622c693084130be0ea9185054a0a3c05b4c2b825639ec00280e2985318c49054c258432154260ecfcf027a305e02980c1231930060ba81469773014c060803b1df5276e16282c102ad0aee22d91f8837f02d40bb8a3281d303a411d82b9057600c4917414982fa02d414380ba823f13ac87f40e9837e)) (q (ReplayFast.packedGroup 6 0x1a1404285470c5e4bc415e912f181e30e422e9353008e034498f93a4987332bc9d08dca981f00c404a874b1dca1d4c39c81431bea11749ad454782de00c404a87511e121dec3a7875d0e8e3eac2a3817b02ee44bc60792111d75303e23d9211195e32cc6e5804701a22024189908f181b117c7524685843a1d3c3ae8747006209449b881d5058e30ac6e5935f08ba4d521a5c16f006202543a787cd0e8e1d4c39c88290a8a4204137827304f60d2c042854725a208d411b8007033a0d0c036812910661a145d89073239215ac6064547812a1d2c77287530e72050c6fc84611be90d2e13d826f012a1d4c39c9371046a001c2b5935f1b9d0d260b7821d006202543a787cd0eba1d1c3a58ee50ea61ce4414854502fa151c13d862f25e20af41a48085069601442b581431b36308c8e48f348a8f00c44148545012a1d2c772874f0e8e1d740be816f0ea61ce42a38c0f010a0d2c22f81431bf1303e10e825126e20d2488081d524be0b1c6158dcf0a97117c6e04547806220a42a280950e963b943a787470eba08740be816f0ea61ce41378273069202141a5845f259649ea1a5c14322ba37aa1a4c25126e24e4c0ea82bf058e3cd46158c0e85bf3094123834b210230fc61d8031012a1d3c3a387530f563eac23d834910a2385c028934900da049c2a38e2108be12f471280bb0c5e0054006805d020a0b1c16980852736389a169c2df05a637b22a3cc25048e42041a5834910a2117470b4349a102309412383491c42151c8408c2508ba4c0a2a3d08108c238921a4c16f210230f461c8031012a1d3c3a3874b1dca1d4c39c817d1bae457470b8051269601b40948147028a0d2400493ab10650d2e8408c3d187200c404a874f0e8e1d4c39c88290a8e152c7d5826f046e08d4003819d1fce01b40968129040e20cc3c1834b273d45e616a82e11bdb4c341894c25984a4e8c1238031012a1d343eb901708ae347a6e1d36126e130960188247012a1d3422b87d72746405c9d4827b1bda309405d804f0ad63722612c24722f21514018809508ae4e8c3a687d7202e11648408e1f043a4ea413d862f25e20af46128ded02de1d443bd874f0eba1d1c7d592c91b8639bc897c12b185644bc0c752c9a102091c018809508ae4e8c3a687d7202e116470f821d22f215149d4862f04f64bc43a987390e963b9415e8c2502de05f473a814326e9309612881d5184a0afc79a8eb09bdb091c8bc8545210200c404a845727461d343eb901708b2387c10e93a90c5e0af413d92f10e9e1f343a3874b1dca1d4c39c804726e24c7c8e48ded0176005c027805b03b201bc8e0831305c204a41d492c9261a326c9d6c833033a4eae0f182349bdb05bc8398f351cde050c6f651c985aa04ec8e453a9806202543a687d7202e116c9d3c4571d6d4c3637b80d326194e964049072a5e3017497853a3848e403401880950e9a1f5c22c901708b6457476353a1a0e603444044143868a08e40048142a73f11f4411539d87860cdc1f3539b8d960f641bb53998dc64154387871514414e5e9cb8eab084e349a9cbc4250856347a9cac4ed08990546275835702a14e4e1288c24a723109c5e351e5864e47929abc54d26ad4cfe99f901aa71f15342ea538d84a20aaa9c5c7cf0dc203aa9c4c5710b714e1e1648a7aa343468427b53859e1213da9c1d0dd2146003403080630d26074c92c82bf06254e0632686d6a6ff18742e9537d81921cba9bdc6910c2d405e3119016a6f30afc160839ca6ef319466f537588ae37ca994c54d26521e4a9b9c54d0c3a41ea9b8c25125b544be070836100da001c897536f8c3e17529b6c11f02b14d8e2b3867b03a914ee2de85bb0a7615c2988c54d0bb1439e1a2927b21cd4c063649050a06b446c0ba9034a5f70f4c0cb51ad85b646b28e4c03107fa48342a291c8a5f3112c23c9024a5df149427a5275868a49ea8c2c4e7230911a610082c703a901ce2348073201a4574977407388d23914039845f1ca543f609c884884d705bc7d6407388d23944039824708d2318c62f8e5100e600c404a87530e9e1ce43a3826b21fa09bc97982351c02001c0cc9275260233f42b593111b5549d697d884884d701cc01880950e9e1d1c2348e510122005c0278053260233f441490811fce15ac2a28e01040209ac6d550fd80e602447fc816f08d239446318c5f016e031421f90fd1b5604e498588251092080410b8e0120e615346ef8ee1001249d287ec46900e6394421f80911ff205bc01880950ea21dec3a787cd0e963b943a9881518c6317c1fb92f91c9e45646ef90fd02ee05ec700854d22fe175423d861b26c6160c30986170b8e1bf29b1d06d087e0c4c84486a30b7a16ec26e857d095a19042b852f9887e318c62f92f91c0215342ec85d51caa1c7c38e8194a6bf11846e5534d877a0dfc3e35311808e024441493111fcd3b8e3648ee2a697109c77a534980624204036812b1b4120260238808a67f1d3c3e6900ea67341cc4285205a40a446a7e5cc3b187e41b2234c469085610947e5932f99f640349974fcb9f964ce499dc4591fd24d9a99cd2f51f974034234842526724d2c2348425263601cc234842518b2316c99c84230062024497c8dff0a9a09347e553178cee15c297cc0531dd24be4424446980e611a499d93170c3e4d3298bc07326c602440628469262e) (q (ReplayFast.packedGroup 6 0x18c461c808d01124224011865317ae2f4462190ad090215143c78fe78f9a0ffa623cc4701653d3e69d84251a711f4606091d10e0220ac3e88d331aa23c9e296920e8fa320ac3809167258e09bc3e882bb1a751f4685287d10e7242b2789c0c1086a023a77fc45b1c1b11646c74d6b80a6030413b80b307820ac21d3c3a705da05925fed2e51ad52ee617992850bd9284611f8e208e0310fc0608229011a2ee44008701000e00c41fb9167258e09cc13b8a110c6230e484482bf0ca6310c2a283fd0fa61d547e8910f17f9310e2de85b70982476c7694a11811a301484482bf0c86194c6218571142227740d989f0988f0ab4158825923b927a604c89e39dd642b2380c7010182108c114808d177220041fb805322ce04f409a8e0d1f7220ec8ab91db083a480451983cb098212ec77f81851e26096431885bd0a8a3c9c4f1845b188d278e4f189e89e4f47fc9684f138c860afc29d828905261b5c1764e0d8182108c114808d026a04f43808bb91002459c70682590c6230e4156827304ee422496591ff084a08fc61b4e0d8182108c114808d026a04f4380880107ee459c963827304ee38346029089057e0b0432186531da615c42db82890526304e36b839e980b1a3c349863d0c8e4e2258dc2471fcd274e0d98f688e03108c0608053045202345dc880101220fdc8b389d3180a3ee441d915723b610746e18273022e0f2c136822921ba04f426084bb182642241718eff0c861c0429d82930db22c6a706c6451e9d304e16083570c8a422253fca7f07da2c7a53fca7b02ae29fc3e3836f151d30160608053016e108c5dc809102da20040608229011a04f417189d304ee09b460282931826370e1238e0c98271b7453d8a7f151e0dbc73a8085084a1b247384c05a3ae0aca58dcb1b1cea02147898f271679274e21180c100a608a40468bb9100218c461c8dc31076455c8ed83cb04e6437426084bb211216f42a2809102da30148ff89cf08ce274a602c03101321d44784933f180a30448408c129b8708a421186310182023496c823b1b854b662118bb90c6203040298229011a459c09e8135259602cc8ee82b0a597108c61c827304ee0c4c3298ed30b6e1514965842525a34cfc60552cba67e3022964c3d906e549ee1ca81049c1b090c706525f84320834189524786fa0562917c43f211202328e8c2550c6208742b192d9185147268908656a387134c2de5179848602128aac5b7099216d2897c6cd07b24742882c66f0db5382e0cd9246903b09642f686d51c151d6684786c70eb220743125101806248bc8404a0f8a66283a847c52b21171b3427a50818d9a402a83fc031012a1d2c77287530e7240f691683452079407e36684f89fcf08fc70d4fa78ac64dc24f0c9e107f93d6e96e84f49e2714ac73a4e2f8c5e0aaa706c23f1c1937b62d385ec962f2c4c58b87131619370e15692cf056532ce0bf901098ef3d6c9504c6587861852606d1671d5e329c60b443780b24c2a13ac2751819001e0038c25048e00c4789854d000e091c21b8c3f18ca368261fc0c120e110de0039167048e00c4840809508b61d343eb9017187e200421b93a6987f459c7174c3d82ba3e9a61cc6930d1e16ea615c0c118ed309621f880098430afc16181d2981f05f405a4c0d84f20c4a419d0f71b410d2602d83c106911a1676582ac86930af41a4454b808e4c7c00b805b203d151e1f082b088d33b2c8aa434983b20b7e15f936a846b017c106858721150006018812b1fa21cd43a785450e8e1d7400084691855001e0038c25048e4ddc0038c25048e0b7c67a821d046a34840188dc3010a02643a88f0924210b7e018907e846b091c61280070062420467a821d046a0d2405d82df1052025416385450ea640dc3d58251010a4e6c6934349800e3094123908119ea0874018816f02fa339c04c87530e961d3c39c8ee50f9a0ff42a28143010a4dc48e142df802e003401881d90a8a3c4a11acc25000e091c8408cf5046a09bc10e8031105202542a287530e7208dc1a0937726e20e0404290e719cd08d6139826f178e2f24018817d1e6a339c8738099010a1d3c9c987cd2209001e612824705be08741a48007046a151c2a58c210ad5152e01880950692087411a88290a8a1d3c3a387511e121f343a987392102152c028934b08ba01b46588cad195e32cc6e58ebb02524bc405d91c900b60c4c1d493ac8a9721446e08ea526e24d422a3c24705be30941a4821d000e08d44288461181908d601880950ea61ce4414854504de09ec34285471d76373c22e8235008e3aa40cc854b03ad1a1613780950ea61ce49ac856a8a970a1c41d454784de02543a98739046a06649af827b008e075c143834b90761ef2003cc25048e0b7c1a4821d006202543a987ab105215140038851017202ec0068017009e017402d9037263e07642b58251053e0b1c04282bd27363aac22f8ec322f23742003c031048e025416f8c2506921d4c39c826f04f60d2c042854721ce08d411b8df9000e0d041c0856b1b9d151e612824705be0d2c042826f006202543a787470ea61ce484092d1046a08dc003819d068601b4094883308be457464a434b84f6087401880950e9e1d743a388290a8a09449b881d5058e30ac6e7915d0a950d2610e8031012a1d443bd874f0eba1d1c7d5847b105215140b783490696) (ReplayFast.packedGroup 6 0x3e7a3dfc6430caa03744da812b17761efc3cf84928f7f0afc3df49b581ba0bdc18282bf135e131c09f87bf93e61204629879f80a6311a057cc6706020c1415f8c19030a05d44ec407b86020bdc1f589b517b601ec50d8c4d147a14b44e7879f14460e6c05789e50c9e190c36b823f0ac630b2057c52d00f626d44e78a1b189a28f43cf8a230736279415f89f5058628740da8c2d03b600f402380ae8f3f0afc4fa8317058227fc1d589cf0c9e0c043cf87f90d921c7c3848c69143e289431586fa8f3f199c35487c30f7e1e7c3d882cd069e03740a08164947b2d5c50249b5936a2d3250dc07b05820afc29689ff13ea0d8450249b580f6194c321852d136a05848ce92eb212a31a4616857118a6153450e49b58a5a01ec3218655180602bc4da8c530926120450d49b585860b141f7804500a60082057cc0300f60bdc1828bbb027e04ac4da407b85ee0b0c18282c1058a2d34296807b017a2eec5a98c03027e1d840958c53149628d44448045013a008451e80af045e29125a9c161008242e42468c53162301cc13192a893b7139c0af89da80f714b432182c30caa0afc1628bdb018a014c6238c5308ae31641f892e1004230b401d807b1806124c240911516a606cc5884b4d969a2d5e2988c6c969b313418082f707c6193c32182c1057e31b41ec8b4d16ae0da436d8b6a9f4300c412180991f421d2c0048ee524594b96080832f020d4b7612c821d0ac630a41cc81d4a5b318c410e82550ac630a40ea85bd26c60afc35186570da60b9a968c4591af9443e17d830707cd10c62188d4c8433116c10c4d578a6613822b3c42b000d086622f82190046345c6bd802501261d4478493011d5508662b3915d0046443a106c05f1f72083410c8d56a07b091481e52cb81a20d4c98352ada4221b3c125906e8acf4ab42b34d579e6a355a956c05f21ba009404987511e124c0495652c788c232ba956c4611d79493633f8656a45f149475e5201858e49322eac2410ba9159e230915d1b090b5e16b856703a947fe40a85d90a8a47128e8c569238b012424684390811436622790d8a2cf1fa427c50d58ada113c86a5135817e449602087009f4f08747d34c21843a3082887c4611a4142ee7c082aaa1331464257851ca00b05f405d4fe79fce1d3a7e7c0d922413d3e2b484390b793c4e85d8c8a9d3310e42db4d6b9e124c026abc0bb051a02d26a0c00f224134de1a081589a67113c2b086311916121440e4c8b889e10e49564c3383364bcc11c826f06824492612c4270f193036229913493d308f470549e382fa0e0230fc3451bcd149e0689306887b1b249bf44318496359a112c327040d030636784f8811f19ec1754023984a0304029843d0046023c218822517bd10c6011808f186a00bc963826f13d1008e047805322ce008c2188c47191510c602980c1087a008c2938431011e03048b38e8d1aee455c01c917504e6187a218cd330a4e008c02980c113c610c422c8c331819278e04780c122ce38547469157026e09bc6df8fd1047e278a699c5270046023c06091671d2a10c47544c4382b64252293c0c100a610f42934c3385f60be46214527a2ce023c01184571d29008e04780530182149c6238c3308be31fc1f891571fb209bc011803917ba27a611f89e8988f0fbc01f8fd8987f00bc8e24527987e149a621c03f087642240434c2b8482091c6a64c1d91d606cc47b4527844a149a60bc2c901c5149e0608053087a023c293845b1ae1149e0608053087a149c0478bd108b6384412680990ea61ce40de92c697e311646dd4bd5849e093470345278182014c21e8229011e2f546de8e931aea48ec6b58fd10ea21dec21f808d024e04f48448c1704e63a64158852725f52f5e16481ba97ab08a43188d6b0182014c21f808d211209cc6234bd1900234dc0198d4c900300bc0168d9e8e03095c98941b9848206e2047cc3f184a459c04788010e0208946ab4801844a20020a1c24502852006047870108b630946a8461f80a60fc47dc8f131fb24222047c08f044b08a498c408f8e02459c0478d89011e459c3808bf517ee0304114843f011a04f460b8e0c811f08a406088010846023409e813500a61c040478beb17d228ca047c8010182108c046813d026a06a404783f7180a08942a6861f04de0904979900526dd187e06088010846023409a813d07ee06a40478c05044a153430f870122ae3d3c1209098844b023c380805301820892400c08f0e020304963826f04e609dc0d483f7087e3014046908905062fc23e8c037261108965f88a32811f08a461592c704ee09cc415870101822f44112842310022f645eb9089011d08965e8882b0e02310c3e8821b044a2f645eb8c168fa3014c06080b5188605f40b7882b0e021f445e98efb17a91f46060870117a220ac3e8823b221e014c05a8c4302fa05bc60e8d331df63502621cbd1258e09dc02980c1016a20ac3808c43043608945ec8bd7037e3f3a887cbd7007a30827e7c70122ce061408b8fcf1dfe3542621cbd1258e09dc139882b0e0203048e88bd917ae48ba5e8c0c104521f4411d8631056620ac380916717a236245f58be9047a02141f08c1708c236125e8c0c1258e09dc139870122ce18c4114882b087e30e4046908908b62fd23e8cc3f0fa2108c963827704e609bc400882b0e02014c06091670452))))) (q (q (q (ReplayFast.packedGroup 6 0x18747714c1f8d921b3c73a4c1b9e1a406a60cd32b03ad305630690e0982319dc7b085709813005c0088088851f0a3c8154baf975a3ca45bbcbad175d2dce5bb8f29175a2dca5bbc70b0e261c145bb4baf8e3e2eba5d6c7250e1e2eb25b9c70b0e062dca5d6c71b1759301e381870d16d52cb638587131659300e0188fe701312fd601890c707fd2fb627592ca97c712b426d4bdd8192404a5edc47b220d2f5e1c1816c979f4b0c8c74bcb82be41725e1cc0f02fa1f0402e8d0101712efe0be85189777014c05d4bb582160ed48f64bb38e364c925abc2cb203a0822167c31b01c20b3a5a9c68b0a6e418a5a7ce31049237f258fcafd15f21c345744aa9963e2d3c553836315512d3e1b683671559150e2a18b4f16d21c4c5d24b4f8e221ca45bc45438e4a1c8c3858b6c8233045c08c80b482974e64512411b8b82150a078c11b029603c485a4b4d816e0f2c05a4a4b807a44ec0454a458a12113208ec475023a036a3cac0431eed1dd63ba8795207d28f60008c82943b0f0c50dc3bd0d81037e025821d01bd282e02f841c8edf03240cd87330ede48b204dc5630135277601e89dc80e301c405d49fb857e27de12a821d0ac6075204dc2c3057e3c7c13091170136076a4f9c4330b0216ea4f8c2c3058a0fc492d49efa01a4d724eec2c3057e158c8b849db804601ca4ecc9ff13ea0da451149b5889e26d24dcc43920c126d62b090e49367113c63c49af8a4246a24d6c60f0b751f2e22785610bd51efe12f856320c91d164f789fd06d2282a3a1c36904711c060198bd68a63095c0b3449984a6010c61040df85860afc824407b847e3fb2000c07b0046116406f80010a62017c24c8f21179512661f782c3058a14c402f8021009612647908c40893314b41f782c3058a14c402f802100923c846088bed1fa21d4c3a887390ef63bb40b7849910a114c6298870108522f8c2968f990ea23c243a18c9f260232a23a1cc8b08f613ca398c47b191514c601187310a62115c1f780491fb2013c5f180251f321d3c3a3806d024e1d0a298c70108ae2f8c6048fd1025615ac3a8804f0ef6116c652827b017605bc29881908e03008c398400181be116403d80230e8a0004324870108ae2f8c87b8c088e0319245df8bdd180e1e3463f46498c922efc2148c7e8c9310ac7a3400180460fc416182c500be0084026864921ba2f2c6438c1117da1c0400082551981192601183f105860b1402f8021009a194c32a86490846457496c8c870e0233023a2c0df08b21d1403d45318a6232a23a2c74517da45743df47458e8a321c8ae845718fd1d163a280230f962f2c22b915d17851f2e160842b0a5a115c8cd8fa30e6a1d443a6845b08f615143bd8f090fae13d47e686c30c361f2c64c8c9f13c617b460f823b04b241fc63847cb8d860afc02f87cb04f621440b78191032a049c1e9871f020626b43c38cc0935b0b0415f89e302d20e7c12c8cc68f97437466247458432008c3a28bbf17ba3e643a88f092602323a3a2c74517ea40343df47458046159c0038457179e108c9138bc28e032f2c2b38bec81bf116403d864f0c860b0415f82c5017e26d413d923922ae003460680df0e8a1f046608c110e02056c81d852d18f61b7c07f84c70d9e288a3a2c74508ae30223a2cc0d0c9e190c38086df0e8a115c63847458e8a115c64f47458e8a0d1422b8c1e8e8b0b043678a028e870afc1628de081bf01ec05f8459136a48e40068c0d04f6455c011864f0c860bdc18282c101ba04fc06f911908a23c7412b87430f822f2c6608c7b0dbe04ac36789b88e870b0415f8743025626bc4d8874505920d1460a474598e2172c21489b28e870b0415f8bb3176a2ef4164834513d9037e011830505ee037409f80bf136a48e4027827b22ae0b044ec87c101be1cc622b8bc281bf0b04013812b136226b406f8c1b18fe032421482310e85037e160812b13620afc4d78027085647043a287cb236e037c118873093b32f2c3b08c86936b02fc01182c305820b144da87c1198a2f2c22f8c9907e2017c01080450082321c3b08c10936b0c0418289d9030a45744da49d9817e20ec4dac45b08ae32923dfc45717c502be13d85bf1cd901ee50d87bf00be0fc40578bbb1fb201ec60187611e42314a03dc0af177601ec18182f70082011c0248bdb018a30b41168c5308561cd40d9843313b91f06273905a87430c5c1b087c10ff102be7f487be80f726d4636830105ee0fac03d82c1057e02bc4f689ef13e20eac1ec84d10986133c4d789f313ee061c783853313b2312c4fd40af815e2eec18082f707d601ec28f864f0c860b0415f80c50a6628f45a989db143a0e849bc82630dad287604e8a1c947b31b43278643057e313436d83d90d9a2d3a50ecc1905820afc6018167004e04ac064839f01c61b0c3ae87ed09e926d60578bbb0852316403d83e3a2ba14ca057c2bf136a0f8c4f88a1d18a6109462c8fe9015d2876636864f0c860afc7e18c690dae1b244fc43e3817a26d41f18bdb00a6311c7ec8c530076300c7e8874f0f9a42940298c4718a6109462c8fe91437116463349b5886a1efe22b8c5887c70afc1f883ef123631642128c52815f0afc16089ed00f6147c18082f7015e1efc60189b520762f6c4e1815d07c631344f7836306ca3c3a4dac2bf098612344f88c53084a10ac62c8bbb00b2) (ReplayFast.packedGroup 6 0x59a791c32f20751e5679187950536492407c80aaa0cb2b9482d80f523ba4a9a82dc1a3065e3bba7dfc28517a93dc685b80a301f249227b6c1a103ad3d3e8ee80ba9e4742dc79192489ddf10fc09f42e189a2068e57281a3053a0a4c1708fbf054e26fc4e2822f138132d60f191e497ab26f44e589c113aa2b1e0f18225064e197c8f14a818d1e10c634985b885c3068c33d867f150203e414e82a701ea028c94f840905c22b94318843095030a8c14e82a7065e492481b8eef027d29be2e889d6886329bc4df8431196a3ddc1fc869e886348ec5ea84308d3f2a0c558836b15b5068e0d1867f0cea476434f4a679d9616f234fc1a30cfe4a7c34f924901f2102407a86750cf618f415f85bd052e3b2c2f680a3078627245334a6fa0ca32d4540469f834619fc33a82e10d3e47c42de469f843a16f42dd81cf20920ab234cc22f1581068e19782e70272068a20bc5630b79068e7b891d7077e0f0c183830b23ba0cbc17281a91f7e2b9494f81a3082e16f47a7869f039e158c36e8ac7097629bc73a869915fe29dc5818a6515b62b8c19381110a0a3df234ccea106d62af4549869914d93a865348a79151a1a660f1869894df29bc58f8e6b06d62a2c3828a909cd71b246364a678dba299c58f8e558d9a39ac6364b1f95f62bfc3858b0294cf1b7473a8ea114ce35e2563c2e50b7a158c36e81cf10a22b349cb8f37158e39d2566cb1f15921c743828aee95932bfc3918aec958f090c5668d78882f2b947df91d7065e0b9c185830707860efc7b881a323ba4a9c07680f905ca4a7c26084d314ba418c28d841704aa158c81b80ba882f1b741df83c306160afc20b92f90c29105e1e183070616105c2228405158e416c2ac4ac7860e10642bf858d1ed915665638acf09de2b2220bc2bf082e10142ac8e551eda073c2c690650832416e56693971d393db62db91db0b112b36366852f15d9156622683f520b5105e221905b0ab23f1c22a41a3865e0b9c07680f91f7e0b9494f82bf0f2a445c12984410886111436e8615082e130482d81a31ed9105e17282bf0b7a16ec8348f290ab2105c82d4acb8a5e0462537cabb157a1c2c560469f959629bc54a8acd15a2078c385869e9ee30cbc10e82e48d3f2b34537869f1ee20892832cacf155e0dac54050638a3629746204f83880a110c7c1505b88f21b0432b504f8d220f0c16f4205864e4c841025049877e1a4c0fd82dea07703d409f501b9f8204fa805c2451acd3fce5368a7706d629a27f3c2e70c82036a7cfcab5157a1c345604f7795e22adc1b58a8883fb07dc0fe4bf786d632d20fec1fd03e100de12586cf006d2b961de91d68d33089432d8f710d312b765f9821917ed299e12786cf151d297652e8a5f15ba14145774a5f8a0213fc5724a5d94be297427e8a669ecb1ad48274f6193ae273c27789ca9e8f04441938f7c9da317ec7684f37950e2a3c2778a829e53070c17941f181f24aea0f6c1f103d93c863fa865b0d523c3e12086d09e1b0ce48f8807f249538e630682809c67171c2264c4d8f82457c05c49ef989a4ac47198f0d13dd319e97487f30efa0642626c08518ce31340624c4f8d92402a626c085189e3134718807318f64ac47198453225a3c342df8581215218ac2878610989b02146268c4f88b638e2626cc4f189a11646b68c409e1b10cc9588e3298cf115c22c8c671c653c1e13081d69dc7164c2704e859f16428208cd0331f31021e0299077010e02245a6811924c53a060e28cc683db07b4010469b8cba1a6a73fc6b70df139c678491691b8539be24091a89cdb188c6e14e65810a116c22b8d0b248a341272fc3930db937561a2933503361dca5b7ce07068a375229ec3d916dd069e29e81a69cab194432584ec806f00dc9ab484b8c7e192c2b84541803e069c328864b0a824e52314c5f90dd618a440f884a9a9705846a54817860e0be411647758eea205a726c7750fe5370e6e18e4d08ae39526e1ce551b86396c22d917b1cbd38de2df9102994b02f46524de19eca466a6e1c4591ca935b60228c6908a235b2046c08d0112015c8444d6d87de46042ab4c69888a31a26b1c27f0175352e229826325113526019876e976706cc5d94d0983c63cda663c32d2509331615f832d062533060e2914696731c4c5d34aab95560d9c1b88abe95572a9c1b58aaa966f19847cb91b4960f358c6a44b05960a2cdc583850516812c1659c8b0509fa2c2259cc4ff0a022ce25d6cb731e522eb45ba4cb598da370c1208d4a96e71b8c5b94c078e1e301a652c9f122dd327e10892f08ed7009c3b540cd82b60332400c0d11fe50b3e33682ce85af088416b41318062200202ac055026130a612a8c2899330c9c9474c8f800232d21a6c2b9069914e6227853898db31b40424c878d6e113263dc459188131e62b48fc098db31b4206805f08b63a12636c4571ce1319e7f48c408eef04ac3bb4c59a3f61d4c3a6847b102a1f5c8d54c419882008c71b4c4198ce31046364c47808a26d2620c08518b202140488c411cfe319c0628787188d31c605f80729883319c6208c6d9ada02fc71b4c41810a342404884571cde38dc2b38e65085e08646204c698b8e155a342d23900b609ec31782af0d09319e71b8085188e021491c805f18b3115c7374c4788b63a02620d2271d0130b62c0912d0c223e2c8164c21849a)) (q (ReplayFast.packedGroup 6 0x13048cc8f37159e17445734acf95e20cbc1f583bf0b9a2c7c2c98adb159e2b8c79d8af4963f2d6c1178b4a8ddb0cbc09f91f100fa16e42de9049054e0fac1e08bba826301f403b838907160cbc5d48131163e1bb48f8813f00ca16e48248a8d151229a453c865d1f111bb60988077065e0b6c3768e2d80fe35561508f8e8ddb01f403b813117520cbc15f8d5500ee2c7c5d4838907160de41c6832f0dd936464ed80c48ddb2a345448a8f14fa29a432e86a9064e1a747af882d1522211c38183b70dda11848a64b1f82622ea403e8bb900ee0cbc58f82db012236445834b1f80fa2ea40988bb9065e049c16391f12036091c58f91d51b5d2c7e0168b1f090248ec2de4e2b805a2c7a6c8c2bf1aab0f7c67bc2a71dd104c603e8bb900ee0e241c5838d07a60cbc0938f710a3e26fc098813f01f20b6c20489d713a2272467b85d1005e384a098c07707123dc428f807d07a6049c90e81391b2204c467bd033012502ce1e083bf016531262138006959320bc34e45f595b62ac456c8ac9252a49e42fa4ba980ee0e2c1c684d31ec201f45d484c109a61a3c5dc807707120e2c1c6832f027e0b6c62483df05420a9c16f85b72222160c79b8b1b15ce29c422f81b1048e38aa624c07717520cbc09f82db09a602445dc838907160e345838f36975301f45d482138cea1a3c03b8389065e0afc1ef821305be3ca43ec4bb79eda0ba25d4c6750d1e01f45dc807707120e2c1c6832f09a6130409c82e9007a2b2c03f8f6d209e0b7c1e0851b14ba3cdc1238e56959719d403b83890fb30cbc09c8d9105d101f626a807707160e342688f610fb201f4268808100ee0cbc09f82a705420f7c1c4838b159602ac2208f77057a0b7a565c077071a0e2c57383891e6e29c40d8832f027e0b6c5dc83d3024e2b2c16f8bb7175214bc7164ba983be06c42e685d1175219748f24bb7976e046467b4bb7a506355436485cd173d2b2e6248bb715962f627bbc1fd0b693dc603b8f4f87163bbe1c68f608fb301f403b838d09a22ee41c4838b065e3bbc3ec8f7100ca04fc0768f3715ce06c4538822d03da38160558b068fb3134421181271c0a38047a78f3715ce17343ec4eef80ee0cbc16d8eee9e9f3d3c6774f7180e63dc203ec32f01f201f409f4f7189a210e467c8f4f81023d823ecc0651e6e3d8457380c518e23f246fe8fcd03621f62538ca7714e613bc5384f478a4e2fb487f4ee99dd216f2531ca63157932261e08c889e5301e47b6813905d1279e2a689e69dd33b6c2d9420f841e3db2644c02307d52ee603b838d07120e2c6448bb90bda0cbc31883eb07820efc6c6843f1b2246e47b04d8d80ea02ea5dcc077071a0e245dc904f140236341e08d46823b047406d847109ad364611190371dd136361978077071a0e242f6863107d53226197813f01f601dc1c6838914022ee4827838b19120fac5f783c11ec2351e7d98532991301dc1c4838d18cd2ee603b838d07122ee4633c6310bd90c3e1879058984f14946334bef818a352c09f4bd580ba07d6183830f03e92f3622084490be507d60fa80b68817113c2054bb9865e3e3258fcfd1222603aa57ec32f07d52b9e5788ad509de2b9a0f6c44103d92bde22481ec8bf717fc2fd8af695cb22ac01048a3914600824e5c9cb0cbe2752059c05301652b26569871915b1299632f866515fd14fe19381e304110bce1938d0885cb021468184291cc10b8657f8a6514ee2b8c7a38ada83f3114c2f5407780ee0fa20d1c4430a31068629f84330b1101de03b8f4f034211041979065159201dc79481a309aa0a4c14590490b6901de0d184d5097e0b840d0844320764194572807705ca0bcc85b805d209e145431e80b914ba418c13781f91a8e2f3461380250d3f090c873463d87820612179d29f2076068c26a8afd05ca06a414d829105e6068481b8445097e0b842218e7700ba02b4827851714ba418c89b8c8885e741fc54642e595fa068c26a82e120762b9494f832f05e60b94943863d0cb207e458f829b0d3d2c7e19782e50c7a07e48ee80b883f30efc0fc82de95fb068c0d0903b065e0a8c15082971ee208745dc843908a92b2619780ed1fcd068656482a305260a7419781a105ca1964943914705e640ec0d18ae5253e134434fd1dd097e475c1e190631eee1a7c7f98afd09de2ad41b58a8695fb2bfc5478aa315c306c465a4ac983424a1c8a3903b0346477426884bf23ae0f0c1df8acd14ba146c4288eb108ae3af2426cb1f0e2e1c0c57e47958e322bea0f8c717159106868ee8bd520b604e40d184bf09a2213434b81a901da40ec3ca906515ca4a7c10e8ae10866172c5f781f10382068483f904f14ba146c1218d479a8e0d147cf8d9097df0a4c82481c30b692f5610e884d0d2e06a481d929f17aa40dc14d8fbe97ab4b3c19780cb034612fc268884d0d2e06a481d8795253e41fc5f783c10786418c52e851b17aa0a9c2c786171913158c1218d8d0432363a5f7d29f207606a442681a3097e134434b879517aa02b42a284230ad2017482782df14ba146c5f7873519112b8644b88a515c2197c82491e503ca22b283fca6915062b1c53c4ae19136225c56388a494c708bc550484da076068c26a84d115d612fc570907f209e2c0427e8ae5157a4a7c56c91d70782298c95087e50a5e2134939507f860e475a81dd06501ea) (q (ReplayFast.packedGroup 6 0xeec22281ed0bea14cc82782df1db612ec09c90a30c220b8428e43bb80ee0e341c4832f00f207d40e585a321ea49c407680f91a9638b4268851f07a6049c2f891090bea14cc57b859107d604e485182df051602e4170c16f05c2064e0c987790e9a3e6471a8bc885c32f9c22b8bea84370fbc22085f10ae107f615383ea83eb0eec0fa8077071601f419787d913a907d603e807707160cbc1dd86ed03fa131c1bc838d06be146c0fa8a7714da29d438b8845043507d603b838d071601f4263851b065e0eec37681fd06f207d455f8afb05c22134581929908ce20b2170c3bf07d612ec2fd8f4909f60b820fac32700ee0e341c5807d098e146c19783bf07d61bb4824838906f20d7c15f81f50d22413c25d85fb1e9209d40ef84fb0df61a9429a871715ae2b7c7cd8a608a6b0c9c1af9299106a20bc3c487f51e1e081a0fac3270a36213494c81f5106a20bc3c487f504362bcc0f28f21040d0eee03b838b077629ac29a84d1152914d6263807707162a5c03e8aa1071a2a8c32d86eb105e1fd47c288350f1220b479983270d0e0de454986a9057201e433f835f065e18947b9820700ca06a409f84bb01ba2a642358823090614d41fb84270ae220842e48a590da217ec3818aa48c4b0e341c58aa303be07948278a9d154a1a4c38182df07be370a1ddc1fd098e01f403b838907160de41c6832f0775146e532865b15b50eee1dd822f13890eee1dd83eb0786370c31289c90e061a621ddc35f07be0a9c28d83bb139308bc55f481f905a1baa1ddc3bb0c4b08bc55e43bb877608bc53643bb8776326228dcaf915f629d428d86eb0777196c41a882f103e1fd41178abb0e2e173c0fa86d10c4a1a942fb86fa83fb01f403b838907160de41c6832f151a2a3c53e8a690d0e0c9c4df87d914f227241538a8b03fa0eec41649c9951e2a341f583c315221c0c6e147d9877e0a441f543bb908e0ae41dd83b303c62a447a984bb0bf62a140888a568ddb0efc14983ea8dd70c9c34e45fb8786143464486fd0c7a2fb409f45598a1a14ca293c079027249c228dc65f0cb62e52233c6ab076e211c11786eb154617e48248af484371aa42e786d114ca196c56c41fd951a326454741f594fa2aec55f8ac115622af42e786a714ca2114368407d89a601f20d2cd4b1f9215c203ec077071a0e2c03e80fb1ec201dc1c6838b00fa03ec03c81a503fa13042cf832f03ea3d7c28d8a5d15fa0efc2c686171cb2396c2fd852f153507d634783df05220b7c02e80ba834b0afc03b838d06f20e2c03c867f09aa01f407d82db03fa130409c80ed01f21a3c1c4832f07820b7c8ed805d03ea02c479b855907d602fc150858d03fe007c0d28f470c7a034c32b84e50a2a1adc378844d0a4e117c10d8213089e119c2148aed1a621b2469745278862119c9824431956a08bc54d421b88be084c21484251a29084e712823f1b1107d602e84c10d1e149c187863d1ebe145422381f483fb167c107407d80f213541979271027e409c197807700f23d2c93884cd09a6130409f8f4f00ea01f47af838b03fa3d7c7a583eb078215a428d8a5d1c7d07f603c9271065e3d2c09f8077099a134c2608f4f00ea01f41c58127058e15141e981fd1a6a00d480784812715083e56b8ae909de2bea0fec5450062466c3a787510f9a1dec1ff8197031e05bc52f851b090236b203ec68f07be0a4416f858d1e5901e603e84cd00fa03ec8dc807707120cbc03c83df027e04c410d84cb08620b7a03cc07d01f60cbc09f8077071201f403c868109961f62098c03d041d01e60988077071201f407d91f123720cbc09f80791eda131c25a847b024e3e44827838b058e146c0fe8a5d1c5635820fec51b14ba36b2098c07d01f647c4197813f0102409a03ec077071a0e2c1c4832f042603e407682db0dda04c405581fd14de272403e844314e227442048bb918e237f2538c5f507d507f603b83890716084c07c813101561104376807d08120b6c5dc82a1180a07f2537c07f03da08b24e4c13100ee0e241c5821301f202ac22186ed00fa0e3419782bf15ce17d42698cf707d517d61e083c31a8d04c6376807d042601dc16d838b071a0cbc716813113922b9a098c32f042603e4376807705b638b403e840902620e241c5838d0bea35344e889c989a604e42de82a7018917d65dc813100ee084c16d807d0dda0cbc71685f51392364415391c2939315341c4838b071a3cdc2e88d590a5e2e0c1fc8b928beb2ee403b821305b604c403e80f9081217d44e449d19e6e06c453849c9865e084c376807705b638b4098807d177236441ef82a705be16dc2c185851b26117c6bf46ed80fa084c07c840900ee04c45dc838907160e3405186ed139235d453789be8ddb01dc1c589d08beb2fcc5ec854d17bd149e953852720e6111c5ea41fd842601f403b83df05420a9c16f81fd0b6d084e109807707160e244df821300ee0e2c2fa838d13ae17444e845f5842604c403e8bb900ee0e241c58379071a0cbc09382c7027e406c5658acf1aea34f4376803509022b5407585f50eba147c3f69176959f00e405146ed9aea34f42408a8284272b3c197813f00f247c403e8bb900ee0e241c586ed09a6084c2608ae307820f0c28d8a5d1cad2b8e3478675176e0b7a567c32f027e01e480d91f100fa01dc1c4838b06f20e3437684d30426) (ReplayFast.packedGroup 6 0x10e47e340d981b24db22c3c58716021c5457545878e1e1c9c577441d969a0612031c0630b0e10722ebc2450bad14c629890948ffb44f405a47f58d9e48223e8c6d30cad0d2613d8c9f0c5e087491c80b90562003400b83488f2b02dc02d82ad055e497a32ac2b7075e3bcc32a46df877a0dfc1f346d1878640b20aac3e724da0ef40aa46a99b1a031234cc65f08d61fda32ac66706de0b2a084c3310cea04248a3465388d60384241464987321f12323c38b18f918961e98baf1ce917ee33a926a8beb05341aa45738cea0cc41744123824646ea2aec0f5071619d47eb4535836a19a416785530ffa1e8224cc10d025d0f8e086846b01c2126c7ac812e87770e1c87943059cfe3e1c2f842e1817e3c6a161c101020a0b6c0b442b58d864822087c2c30002028c1708c8f060a2fa41dd8085057e27dc61d823f03362ec401582b501321d4c3a5874f0e721f543e681bd07c6324c213805110524834397854908be32e40578573082a11740878239068e3bda1f1cef122ba4b1c65c43bb8586000464780a3057e27dc61d830517d208fc0cd82e1005602cc1608259197e14bc90486c30bda0e7c2a283d30e6a3b840348118860b0b0c0008c8f01460b841dd80df0c860bdc32a8305017e3034006804122c2302c65c8cbf027e117c249852f0256324c24083e314a111c6916808485c300041dd8bc6858717241dd80df014602cc329864300022f1c238808509322fa40038423084e324c29a82c304a215c461d854d144e489c65c861d197d0b0e0008471010a12640518be9000e108c1dd8bc7084e324c29a85c901be194c327864306020bdc1618305057e0b842b8821d03a648a49c18cbf0dfa0034605813f195e20fc09589bb0dca32e2170c2bf23ce30ec17089e68a6b028c1079227197112660008471010a172406f86530c8612642b88c3b0a9a09040518257077614d40b08a888a6b2f1c17b8305181604fc0958a3e88e311c400080a30a6a157224cc4990145157624c8037187514d623883bb00022f1c0518423084e324c24c8c3b0a9a480c9568cae88e30eec0008bc701462fa40038423084e324c913821919710eee01180a281bf028c01180a30002037c61d83bb178e009411f80950ea23c241dd80df187608fc2388c8f191611ec8fd852f197d0b1616082c509ce47ba293c521241111c69808cbe877700045f483bb1926011401180bf040a117c24c8c0d0476095c65c8c3b010a3b7c0cd816f08e2308c1a2851ba04608e2238c085191e2f1c327864305ee0c1415f8c430dbe302c09f86cf02560b24524446796e62ebc5bd40b3814618c405942e1987609345f440b3991e0b840598001048230ea170c0b30c6212641708c8e886300045e342e18002091c5f440b3814602cc3188c8e8167000417080a30166117c10c8c93077701144f842e185c2028c01180b3077610c4233845b1905119e0118467084a4e42233c02308b62f1c65f8c3b237a4dca218cc9318fe30dc32487d087770b8405180b3041e1724011864f0c860b0415f915704de0a4c1448c130b92193c32182c1057e1b6458c8085177a30c4637842b05050b8605180b309320862107c0bf0431081605f8f1c816702cc0008cb883e3178c381894e83a321d40d2c70f10e103ee4ed879f147903e64fc8361140502ce31780a38002317a03ec52b1b8501e628983cf02421bf432684ac80ef0ee40858f5280eb0cbc03b838d07160e2403c867f00fa028c03a80b3027e03e416d80fb07d61f641e083c310a203147e492a90156069463884450346194489b84ad0c662b3452e8e9c83970c2c1f540fb80ee01d4059832f027e0b6c0e881cb052203ec051838907160de41c68f37077614b40f6c23f1c4d074605982a700ee028c03e838b071a07b20e5c0b3054e01dc03a832f027e03ec051807d07120e2c1bc838d0396074410781f115d5072e14880bf1b1614b41dd41c38a1e40b20c9c6130df502ce03b838b00ea0cbc09f80fb01463bba046c2471ab501d619780b3065e01dc0e582db011a01e429380a300fa19fc03a8193038607d61f983ef0925064e1bc87d905b606a4032867f07160e3415f847101b608141f582a7032607b60e88aeb03e22ba20e8c1d115fe1c7457c419387120e2c1bc838d05c2064c1dd81f51546196c0f641f5832607d41dd42e19d422a3a0fac1f5045e196c55f420586160f040aa849309d61572046c32f00ee072c0d48527014601f404687d90102135c34a820507823632102c7d900ca0e2c1f582df054e077c1028aeb15a629cc5638a9a840b0e241c5837903260e2c1c6838906f2146c0f681d1040a07d453441d18e461e52046c1cb00f2074429380a300fa0afc17083bf087e135c34a808c85c301dc0e581a90a4e0194051807d07160e3417040b3804602cc1f541ed87160e345518a6b0c4a07b20fac22f157e07d453643bb88622a1a170c9c1137a275c4e589d5139e07d60f181ed8e3208120e5c079065e04e47a5419394c62a32076c6c11cf9028e03c81f524e204e403c81f5065e072c7c78215065e07d415f807700f2072c7c783df1db60a2c93880f907120e2c6aa80a3097613442d180ed098e147c33f83d3024e413c16f86170c8e15c47c1816f0832064c56e40ed80ee0e341c4832f00f207d42d190f524e203b407c8d4b09a2147c1e98127057e)))) (q (q (ReplayFast.packedGroup 6 0x3eba358c6230c42397234dd34717a507a60828a3f228d079e0f481e70e65192e8d081468c4b1abc83345e181c2027a24cc6af072642f2241c33305463d7a1eec9150e36244a1e3c4e7177d0dfe1e083bf01710d6632f869c839b0c9496b41c188d612643b384828217042c53a838f15a1042e0858a4f066e2cd40e681c10b5a169c2cd8b8d170e2e241dd8b47253a0d644028b910f3a0e341bf8b5116b20c6c95143bb877e0a2c1f543598cc617340f58ed1036a0d620e0ca190216293c5878325066e07040e68b350fb22d1c1dd8b91070a0d661ac8b50870b199c0d7838505950eee1c98ad0870b40749464359845e0de45ac41cd8c960f9a0e0c33914320a6c59a835f066e1a8493683e7077a2d64568836b06ce2e445a88f810382073219cc35f07d107361af83e902d21b7436d845304b61ac485f8b35250e0d9c5a841c182b63c0c961411587163dba085c10b16a21574568410b8216134c5c28337099a0f9c5be8ad109de0e4c5c8410b822a2c3c18c84d3170a0efc1e083bd168e2c2c5ac81e3099a13040858b7d16fe4a8434687e6822b16b45c684d3170a0cdc26685a70b3613045be8b8717122dfc08a87df07d504561df83c1168e2c2c63b929c8217042c0888a4f09822dfa065cb8f16c60c8c0658ad1022a2d440e08b910736270459b80dd0775070608a8b5115a2032c5c78b630d861c6c0e68b590706070431241cd8e3646d441c873f0ff1070611d832313de07343e1883114d50456568839501962e3c5b181c1022a2e4438d8e74839b27bc5238289168d0706568839501962e3c5b18323171a18943929143149e3d8c0c383dd16160eac1ac8b58822b178c4b1867b072e1b642f0918881972b445c78b6301962e441af8323138204548a18b5106c22d641c286b5168e07045c38a31161e3de45c6869b105a200c50c929d1d9e2e2406e81f306720c8c34d882f0f3a286490d807f053206a411641c18bce41d208acb8f16c6293c0e080cb1722293c08a8b5906c22d441d582b906be07341ddcecf143107365468b0f13820c8c34380fd16fa2cbc41688350f1228640588b4703c63d4c094820a81970d7c191871b06de0d945688b5116b2032c527811586be04520e0c187161504560c385f51615032e15f8963065e03d44dd80cb151206a40e681c1170e2c3c08a929b027e20d40328789232e14fc5c48b47078a29c20a6c14d078e0eea546c3971d012a2e1c185f4951307149154a75a3962862535cb3514d62e3414f8a1894d746d43928b6305362862523c3ad07b928c65a88b8f14d628c45234a6b86be291e5c789d316a128c65d98b9103660c9c1b0836d16b22cd41c28b47251a1e2c41c929b13831c947bc8b8c8fbf0a8450c464b877e0ef45a38b35045e2d62303c31f03ca06cc33590408a1310ec7f143b38d1a0bd43f2849c86f7453c05d41c380d2220204fc31b251501c61bd82a723960ecc131809f0c66183430381c300e2142436841c3854e472c1d9826306f6027c319860d0386214463884391c7a179622b8e3a83870a9c31986070c1a0f0c2f281c300e1179615383c307d60cdc77c84de89b7225c44e81b311550ece1e182a707d60bec1bd80c507660a045dd43b38c1a3fe21bdc4db0c120f0c15383eb066e0ccc18a82fd0c963be48e5838f06f629cc34880ad0fbe1bf42888513173228c42f2860d0c120ae47e288ad114e21dc44d8a6b113a04341d989c094630f0c1538a7323960dec1c78ef907d60bf419984db015a1f7c37e8511066e28c44588fc4946302b41e182a707d61a442f2c09f0bca0314973833305f602cc97f48818cd606cc5ab47df8c0e1ae43788a470309136e1e182a707d60cdc77c91cb071e29cc9a786fb164228c4289863f003a004c26d464b94ea192c1e182a707d60ccc17e8ef923960e441c7837b06be29cc3ef86b90d6e22040c280ad148f055c80a800f0036027c2f280c504d2411c0454881a3960e3c1bd86f1113e28c23efc6fd0df6144428685130fbe291c4408fc5013e17947ef8f688fbf1f7c5534a858f3a29de41791728fbf182427d8abf15722ad45368ab30e321f7c7b3841103662abc2d08ab694eb0f0c15383eb066e472c1c7837b157928c635b86b9054e29d2325d1cb071e0dec3258a311579296e3458a5a94630cdc1538f5e8c970f0c1538ef90c961bec30491cb071e0dec1af8a7307d60c541998a3094b707ac03b464ba3960dec15383c314e6192c18e8329148d192e35b86b90c96472c1c7837b06be0a9c1e18a7307d60bec1998a7714632a9c5188ab914b629b40f28661056e1a1c34e8f69105a06cc03b8ab71526177c9274a6b83ca07ac53544db81fe07d426d4a778c1216241f88a75889a17943194a7386560e241f24a718d2607ec1894a6f889e1012532c3ad03c60c7c89c4a638b7e18ac30844d989c21364350934294c314bc80f4a5f822e18f252ec31b21b529661b48a7a8f931a543e44a57973a2e7c38d8b6687930f241ae4a518d2a1a4c20c4a49974a2e9c38d8b6c947f49ec0804a27a30e38da501c4490882098c4fcc9d10be1279e267893e93af112422086310be1274636986d51cf9272e33d82e686ab295c1aa8a7c939307ac30181c693831ebc41c9172937703d4924484d88f64aca422c74d2679143e129820488e711cc28784ec907f0e3c1f348238ad2) (ReplayFast.packedGroup 6 0xfc44728aed0c56225c47187030e32239c46d83c30df62c8435d88b711a20ae47af82fb062a0cd4195858910f2233c46f9173105a296c14088cc912f01b40f68aed0c56112422083ef0b26167c19b88df0be6225c8868fb7119a239c3018e42912f0e3c44b4aed91ca238438b870511c63ec44734adb95ce2b6c4724ae791c20ccc4a54ae38e361c844c34adf911e1c6c4414a778f7229da56ec3cd20552b6e38b88e295b3239438488e6832707bc0c94ad78d222b563578e7c95a3112424183330dda1862567c0e11b3d2b365a78d5a9597257c4b0870312c52b061ee8904956f2adc4724abf8b4e074a55ec91112261c5c48a4ab985360d0a558cab113352ade469871b11c52ac64cc871b12910a5e49f895f0e3625820f6c06d089211041f790bf0c6207b414b8a3d0f850a5e224844104b217c41f7868f0d2230d454982970e5b23e44d1899f0e1e252a14bc25908820fbc0098393015608fc5ef41ed8c6201b422483ef03da0bfc185868f0d2232148d88c8d0c42268c4cf870f07ce252a0f6c3ef147a18c42248441217e01b40f682971c2202146b8825b105617bc2f88d0f0a5e08f439688f50b4a169c26988f1119601a443d4a9d853621ba14bc3ef03da0fc4036829704b6115c6b74a9980da1f148a387ad8d5e23e214bc3ef147a18c42248441217e0fcc2f785f10aaa1ad414b87ad11f624dc1b1836712964a1c49247ad8892110431885f107e617bc2aa86af217e0fbc00986210f5a1854531858d0e5a23e414880a7047a35323d6c449088218c42f885ef217e0fbc1f88d771c2a3a34415823d1a2a1cb421485a511e10a5e1f78013148e359a0f6c1ed010a0fbc1f88e6283db0fbc2248441217e07b47088449088242fc1f783f108ae383a0f6c3ef00da110451e8449156214bc124802f0c6242fc0f6872d07b20a5a396c44908820fcc2f78a930d5e155214bc0950ea21dec3a987ab0d8602442f3837706e60654163834102de0a5a0f6c3ef00da110451e8449156214bc3618249005e024431890bf0d2e451c3378e7d0d6a1abc04c87530ea21eac3d6877b15322a7439681ed0bce0a5c0b78194956318c42248441217e2ac42f84a1d8892111c19b8a1d07cd2ad63e989a1133e1c6c4a54ab1812201b400c8ab1156a2a94299814902d22aba55ac06d0026007455a84c509a607a255ac6cd156714bc4c44aa5954a261c4c4871713092ac6048816d0d9a22ca557c8b3115e2a9e38b88b0954b2a944d0872313492a9638e8719133d2a8e4ab89610e3a2572550c96312c21c144ae4a9d80da0d8447689370e261c9449e927d12712a66361806d11d60ddc49287130e4a24ac93e8926952f1abc54ac8f913461c3c4cf4a93920223ec38588fc91f323e43898725134d2a2654487130e3e26a2544c9a30e1226824ebc06911190a5e22383ef003a0564961889f11422dbc14b84da91f32544385894c8ff301a444847d38e92253c38b894c8e931c9438f89a48c531c944c3434390e21c5c43941ed80da111c480889911de1c2c961926d066e23f2036c3ef13ae2a4c3a4806d13ae115c760406d80da18c46e1406d889201b422085ef0a8a0d0c4eb81ed084a1cd20f6c44900da11042f785630686275c31487d3084e07b447847d39512349a314c3430062112403684410bde151421183fd0fa61d542b181ed01290d0e3a489d7151201b43fc844908820fcc5fc8bfb19ae36542138a950bde17c42b1855513a2356435286b50d5e39d411e88f111f623b4480858f0686115c31488f8952b275c3fc87491b2a18ac22f8d968e93275c1f787491527115c74b47498e92370c54483f1272e001a3a4cdc300da1fe41f7801f002635e43a485450a9a42346ac474987de1fe46bc89d71512335c213802b1b8601b422483fd0fa61d2454a8a9311e223dc83d861b0b1e421254ac7f91b2e116c6c54a9393ae2a243fc8cd700a20fbc6bc842700561724036801f2506091473a8e7b00de34fc100922895231a0424949d787e21fe46c183ef1d1e00c403684490882370c4eb91bf0e9e1f34548800707fa448c75a4a9187e20fbc7478a89272d275e1f887f91b06275c1238eb493af370c1f88cab0ff2360c65484490882275c85f89d11c3e092473a49d780da275a545c345028d2a260118dc294eb0ccc1dd43fba2ee449c0c48fac83e707cc2c4406d80da0fec6e1823b07de0fc40118a8914ea115c7474a75812e1d3c3e683f100624e5c1fe800714e92a2600c8289053e02da53ac545012e1d44784844908820fc4296845709ea43a475a43fb8ff201b41f884571b0501b611d87f91b160fbc74b803101321d3c3e687471b860fbc74b87f91b1600c41f88eab089211040098019003a008c22f8d27272e3b0c3c6805107f60ff4003806d247209ec6e8847b0a8a3b04093829f020a17ac10f867b1e8929c62208013014e0294606926094d7415c4504a4fa12225023fccdc300261fe4523c0bf18191fe63fc8dc294633ffc27a49f993f20d8c1b288fe93f323bc1b5894e938327044778367123127061b1836111d526ee47f822f122920c640288ed06e224ea402c36706d223fa3fcc4410026006405f80b5016e029c05282851516095c43188611cea0d9436e88728fcf110400980a7071e02923efc01f0026158c78347c38892110412c89f88ecf1394719473f85fa)) (q (ReplayFast.packedGroup 6 0xfbc0f685631bfa157c005809b00da0fd41f982ef082625841eb859f0bbe2b2c4788f43035e24bc48d836b06560ba411f8e311a96356a1ebc06d001607b417784130892110400f8013003200742f8895d15420f5c7db838f1145104e1f781ed07e6157c036844908820fd42d285a10be20f5c4cf89a10e06268c1e18f4314e624dc49283691c620e3c45743d783da01b49308aa711650bbe49f82ef0b4a2ad21a9c2ef156a16944ae42ef8b42167c14b411387de0fc422f8e3a80170fbc0f683f11c760bbc2248441001617ac315845f1c85002e03683ef03da0f5c1ec8e3118aa315c62883f11c76314c177809b063e0f4c100801307e600642b185551bfa1fec2d0859f0b1638f414b8ab108520794208841319f2082c1d1808b26161e0c1a981271b4e3d4c6ed80c9006605c40cd811300151fee0f683ef05de0f4c04d820100da004c00c8ab50b4a1fec0458cf90ff21c7c4eb895c8ff31fe44b047fb80da0bbc1e98ab509a61f4e29789850e3e26221d1c55f0ac6004c00c85a10bbe022c1cf83a3065e03d417447b98f7226a438a89888f731c84384898a8c731c8439389a48bf32b8c4d2872713110bbe0f68af103da0fbc71883d900d9099600f80130ac6076204dc1ed00da18e41778265013514d66608a5a84cb1a3c1f78b0307de28f44e8409b85de18e404d85c900da112422083f507e217e413291490c1e0f342f785b50b66428454684fb0a6a0c8c3938725130a3b9c28588c312f204447be854f898625b229ac4fb1322267c4cc89270e5214dc33589870a9e3b9c28587fb118a25ec79984c323ee25ba132c5f905de18e404d889703da172403683f507de0fc447c8265016618ac2f18ed30f72238c4c888fd1332269c2d785370e2a257c4c387d313a22364208897b097612bc447896f0a6a249c3e28cc70d6a088c57f89388fa70fbc1f88695190210444bd47b986461c3c4ca899d0cba14dc8e9854e84cb112422085ef04ca267a2fcc2ef0c72225c03685dd152a18e41f783f30d221abc51e855485df18e404d889703da01b4224844107de0fcc46985f914b60bbc34891490d5e17bc629855485df25342e488f912a2252c38685dd0b5e165c4a28947127e252432e85370a9e1fec3dc8803105e0bba322c32925ad0bbe32e869d05de0ca42bc8883082212ec4a145f9912e234c31c806d07de0fc42f1894b0c8a23e44a885b10b361c4449f8a63129225142fc84b91d1a10444a14645912e18e44698a8d1232179c4a3866b013617241fa83ef07e21a4430786af129214dc2a787b9105e45cc4a6866f147a39f231cc09b112e1724036864515ea18e455a862b0b4616bc2cb829715621f4c4a681f1128e253c10892810cc614dc38c88b909f6153c4a287fb0a163ccc4a18411022212723e9c06d112e191431c87d315ea23b41328905934e1c244d248ed83da026c322806d112e18e455a862b15b923661f783f11c75191604d88970b9201b41fa83f111a6239455b8ad90e3e1c8430788e111b6237c31585ab0b3e2c8494088d511ba22dc27d850b0cc614dc46c854f082204443fd8f330939026e44b806d0032026c469864511ca2b6438f872111c2236c3158b210175191603681ed112e026c46986450d1e0fbc33788ed11c21c4c4738c5315a923b603681ed112e026c46986450d1e0fbc00f80b30bc617744e888cb021238c41b688ce8c8b234c00c8ab711c61c9c38788db11ce0b9677380ba83e3253447c895103e2252a132c71b0e1e26a42f189a28137225c036809b04ca2414172863915810b9603682e5122e1a4422489d1060202cc79889110c261c942cd891285cb1c4c38789110b5a244a132c09b112e07b403683ef04ca1914172868f15d919160f683ef0d222bb2172c3ef11f20b944a58951016618ac2cb89d11292180c64642e587de23e4172870f15e6267a172c3ef15e6268a160c3cf1e61099644b806d00322bdc31c80bb042209944d287270e1e262459089a884cb01b4571871b0e122c844d3421180da253c4a687030e32254459089448137225c0f6806d07de0fc404d821104ca2bd431c8ab50b5e0a5c81482e507b20b0231cc449088216b42d385ea8583006405b809d1141099603681ed112e0fbc31c82c110861f1c35a830b1cfa19bc47c826507b2252c48289510c56165c7218603129118e604d8cc700da07b444b821107de18e471889c107b224b231cc1ed00da09941ec8a6a84cb0fbc718421187de09945668a5b15ea23bc47e8cc70e1e240442188ed138238c204dc1ed0136158c57d84490882007c00982611d0618e40ed409b844208442b181ed00da007c009801915fa2bec130809b03b614bc3e2864501763cd429988f51617242c117893296070f647184afb84462bea57fc36305c92bee00c8afa95fb088c2b18449088200647418afb818a02da44bc897066607b400c8a7515f33e4405d4af78892110431586130b2217aa57ac449088217c42d18bcc95e702cc62b89d095e30fbc57683ef18ad296e22484410b5a169c2f74861845e218244bc1ed07de007c009889714b6178c2ee88cb11ba075c94388cf036a37f252dcaf111ce296c0f683ef11c22bcc1df821f119a17fc7214af383da0faa578ca5b112e07b41f7869107860f94576cc5313a1296e44b81ed05fe0bdc468c9d107d1225e0f6806d07ea) (q (ReplayFast.packedGroup 6 0x16b446788c312212a9e38983990736007c009866f109e076c5189043154311041f7801311a206d40538a9d817e37f2518c3ef2476384c0da88fa8e57225400586dd07320e6c00f80130cde213c0ed86d70d5e0fbc480892b0e5626542e68aa6909f0fd41f785710b4e18da395c69700da1cac518884e914f14bc03648958516002c03688a1112a22c445387210e2a22cc45a8a8d8cde3d02453c28b1142002c03683ef114e2a3445948a7914e227444a88b11152134c00e8013098a04042fd86750ae61104928828b1142002c03683ef003e3d041cb88b511321c4c04688af043a4652453c8a9112a22c414588a1001601b41f7801307e6007416388a710ee03fc54e88b30dba19bc24986d71e82229435a88b501c20e743898dbd0476410a54ec28b1142002c03683ef151b1c7c45789d78d9248ea453c89509a622c244ac28b1142002c03683230e361c9c38788b3115222d47a08ee70cf22254452853309f6142c7cd88a690c3267c4d1870313411f9e386899e8c4319cc0fa460b8e3a22a2046c08d1c8110a62628100851710a400588610516182c54e88fb07de1884150821d0fce2342310c8fb07de0fc4470862115aa24940d789119c1e115c7084621871622ba305c28b10c210a4005844107de004c30588fb0c42244430f80a7054223844eb832b07ce0ef4117893693af23ec1f78ad5124a06bc70982451c0d1886214828b10c20a44437460b851621842148a9c8517275c4308429001601b422483ef147a18848d88add15422ae419b866f07ce39f41c883930d5e2b54546861518220a2c148860a9573275c214806d00160fbc3108add1542218400f80130032007455c835f07220e4c56a8c11113a22644588ae5159b06d47b44ab980161b744eb4aa1871a3c424ebc429001601b41f789d70656188456e83e707162abc4eb832b085201b400583ef0c422b741f3838b10aa0cac2148add07ce0e2c0098389089246c415f886100da007c00c801d0fb20a843098fbb25fe16642c682df03ae02ec2b981170202131429788f51302236c55181b107ad234661588d093af2b345508861085201b41f789d70c462ae41c78a6b0482384456ac21d0c6d2ae603689d70c462b3443080850d9624a44d2870b13520d0c14d88431061275e0368acd10c22ae4214806d00162b344308a6b15aa275a56ec44915b30efc6324ad587de007c009822707c2074c636823d1c25275e00583ef10c201b43108429159a29ac2248aa113ae2af430a822f07860f9c1be89390e2e24ea4ebc2910685182e4eb860a959b2a8419b868f001601b4224844707de28f42978acd0a661a8473e8a1d06fa1b0437886218c42188c30e8e948c433a4c3108e9e959b2184036801f0026006400e89890e0a262c1e183e7107e0df447a8933045e242c1489264954f06d47094aa1954e01b455088b30e3a134c4544aa7801601b41f78013003a03fc55088b3113a21dc38e88a9098a229407086c91b792a862148aaf00d92a362208013014a0a6c0554861885201b41f4886124c20e4454683eb066e2aba546c0191519218600c886107d62a361df83c1017521861f4800b003e004c92c88610882004c1c980ab160e2a32535c68311fd218603683d308520cdc1998adb06560fa41af800b15420fbc79f468391fa1c5c47d4429801601b422083ef002648ec535842914b60a9c1f4835f10c202ac1c9837d07161a0c19986c911ca2a8647f8a9992523dac4d24a9591ea236c485891f070a2622341c2a7016601b422484470dda3d7c1f584130d820c2c1e08e7d0c6614cc89b90990d0521862148a5b054e0fa4535806d24c20e4403888b511621c0c459442994d6002c036886107d210a49308391116622c438188b514e701c442a442994e6002c535886107d201b421488fd151a23fc381924f120129ce0058861003202dc05d83c107d60bfc17d833314e52a361c9889894e702cc009801925fe0312430c3ef24760a7415382930546216c42e861f185618dc1bc886094d729ac00c83370dda02da535c3370dda164c00582a71ebe494c3194a5b8882004c3f380a7053a0fa2214c3ef0851286e45988b10e3222a24ebcc2b10b523e619a8f5e91db14347aa48d98026007407f84c7020d23466ba823f1c25187e73382472015182e31b83ef1aea384c461823f119510a6046923a8827104c214898b0e062622214c70d0e3226a2209c9a5134e1c1c4c343d787de0fc47078e11085233c20f8c925124e1c2c49541ed803e004c860411387ea0fc43058ed28137187c042400b87de07b422483d70882002c2f5862b0226390a005c3d707de07b462b8c530016026c100806d003e004c00c86c313a238c4209894711a208ec2f1894b11b237f40ec87df058e1f146ad86af03e20ddc2fd87ab21fa1d4c7f68cf891b306a40d98a99123123464a3820107de007c00981d711de06c46fe48c3983a06bc0d8892088270fbc0f68c5318ae23421ebc3ef03da315c629800b0ac637f41eb89d10bce38c411e83e911dd0f5e1f781ed18a6315c1f9855507e238ec005809b00da0f5c209894f112e167c2c58e3d129a2ac4214865b114707947b94897929e01b455a894b0b1a1c744a487fb928a104425c8942882707b404d820107de108c1f88e3b0892111c00980191c7a10a467c808b066a3be47af8a1a87af) (ReplayFast.packedGroup 6 0x236c18f81e30b26167c2d589831302255c3148411099a15e4444880b0f164a423d0c2b914c91d263c492908e37133c4ae466b803202ea329c59f098a23dc1fc88f2874723041fc88ba851f256c2cb88d4810301b438d83d3003222c455a81db0ca6020449c86bb182a02ea040c65300da0f4c38d83650cd62b7c03687a106820f4c0ed8ab507ea0fc43a4860f079a0a3c47e82890016006481580b5013a01cc06285df010216e2147c06d03b60f4c1e68ab500161124220823b051e21c414a8db5050201cc4f782fb0be60e8c5f7474987a61d2455a47a183b60f4c55a860d0e932b044388749045e23f23a4c29f013a1aa2335c06d0e36194c0c388c48ca701b40ed85590bf118e61e78edc8c53002c03687d312ce167c2edc3f91301174600585a70b5a154e4c783f912d910a63dc8951129e1c1c4a2440f81862544388894a87bb004c00e84d308510e5646c84928383070482f428b888e00740ab88ed02a5076e482871b0e1e26a20e9c6910d5e02cc73e40c381861ca4389898a8393007c0098abf03b507160e28629130907163948727133d07060e0898b0e1e261a0e0c7270e2a269a061c9a30e2a2612046c9810e4e2642005c8950516002c036801f00260234061894f0dba0e641cd81c103a6076c33b85a30b4e1b5c3d6894a83830a2c061894f00161b741cd88ef0732246422083ef002630444688947014e06d40e240c387de01b400580c30ba20f7472a828b0382073c4a3839511a606cc0d881c8872b16b42cd85b11296252449f871d0ff5072647783951231030e036800b07de1b0c14581c900da002c1f780c31caa0d3e00f80130b3e16b460c40c380da002c1ee828b12961c744a284b91286133c207893e811b2254005806d07de023472a80c3072a154c1a782511e7d154e06183ef00da002c38d86c305162ad479f829f10e10d3e1f7806d001617441ee87210e3e073c1a78985131e249425c89790366154c47045d18d92384a2a9c4cf0b362574208899687bb0fbc1f886c91d150f5e20884b912ed030e036871f0016030c0e083d70b5a073c47d898f12221744518892487af002c0e783ef069e238447d898f0ba206c4709434f801601b41f789d6838301b4361828b00160fbc0e440c387de01b40058e550e421c7c361828b003e004c0618c1906a607040e4c9d71569070600f801307de00641f891950b1a23844c2899709a612e4446884912f201a479c40c387de01b4005821d1e7d023644a828b001601b400f80130382023436e83990736030c0e481db0cee168c54b86d68393002c36e839b00da0fbc00c81c911a223f4393870f0e4a23d448088fb1dce452405d41c980161b741cd806d0882004c0538161039223f4393870f0e4a23d448088fb1e8214cc15286790a163c342d784dc83930fbc0e28241017e39020e2c3ef1539030e046889500161b741cd801f07320d7c0e0806d07de004c0e98c11018623440e2801f0026074c4678aa111b907162208013014e0fbc4618a9c818723f447588cb06461c3c39286611186240447d82cb22921e844748789251902360e088950516002c03683ef0e9218e455a923b018602340e281e904760fbc00f8013160630642a28ffd0bb507160d489a5156a07140e485971252264c55886610a6e29dc2a9408d80da269438789a900160fbc1458ab5247623fc1a7828f07ba08740468245045e38c449d815f1db10a3e1e6860d051d0d3e47f81a900da269438789a90d220c8c343828b156a02cc31c898907ea007c00983f311ca075c0e9867f1cfa3d0c2c586a512762ac415c83ab13f2079410387830f623d4c1a7822f158205c43068b21118d030e03689a50e1e26a400583ef05162ad491d863913121104009865311fe234405385330a1a231c33582a50186239439583d7030e0a5c26888908e570fd41f781af036224a44c9867f0ae119ae1208dfc8ca701b41458ab5001621cc04e8f7e83d30a7c43941c1912a1cac45381c103d20e548a341e9838201b41f78013003a0fc449486530b5a166c2d889a113362584394898909a6131425c889103d225c44be80e1082236da329c9290016073c4c9866b11ca06cc329806d09a62aca329c3ef07e6224432984b30ce6124c4be80dd021a13243fc8f568ca722441f78013003a25c40f48ace839f0fd41f78aa6838301b41fa83ef00260fcc00c81c1039e169c338892911ca167c2d28a8913423d0c394893b13120d8426987f90116340c1288cf8838306a400f80131326070449481d90cd62ae44c484c512e2134c44882cf0f461f7425c865312f92ae603687290b5a26820e0c395038a17ec91e88e501ba03f4448831f12e219a40e0818d1311070644884cf09721fe40e0897c914f1cac00583ef003e004c47f88a71572264c0eb85ad043a26842e68e40957306a403683f507e6169c2c686710b3e23944cd8a8913420c7c0f2868b1e861ca4103893b13121e0c15c83ab09a612e47a98891021a25f2453c72b11fe225400583f507de24444538aa78ce215c2488c3ef228e15cc0b088d0914f1cac4c988ff00162a84494472b912a002c03683ef003e004c1f986dd0cde0e641cd88a7109e076c39587131222263c490898111ee16b426988d111ba222c0b081af0926367c070896892231c4c1cc839b003e004c337884f03b60fbc1f88aa7124a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c56583f9132619fc2e8915b116518d61038081129e01b437183d710c218d415388728c6b1b8c036820707ae21840598081129e10a434092cd0ba31124223830b077a03b22bdc3c1213110a610389a50102253c03686e307ae2184494831d08520ccc2cb899b0b46264c96b882d100627241dd8914885323942148971040e24a4040894f00da1b8c1eb8861082615ec26188e5132606cc4d28661063a16e496b8113106a20bc48a87890f3a0bcc16588ff10e60d7c8e5457b885225c410389a51252198418e82b700da1b8c1eb88610826162c2d0899b1596079434484c7095e1a74448897d105a043420888031ea61b9c2bd4429840e26944948661063a02044a7806d0dc60f5c4308413001617444cd869d105a200c31a88e503ca18ec2d08acb0852109c3fc88730af60cd43ec8603122918ee47289a5063a198434e882f0f3a264c2dc81b309a20b3c448463580da081c37183d710c2002c2d185af13260fe456545d1840e01b437183d710c2002c2c585d083fb0c1c17d81fc8ba3264c1fc859512c110a610389a50cc2228a1ebc70b0e0a2692103c6e300da10a410383d7098a17442bc86351252002c25c84cf09a625f44b0889107f20c6c4c985a70b1a2394314899a8af3131415f85788c6b01b4382820707ae13142e8800b124a12e426784d312f2257444685530636169c2c688e1132e18a6034841107c517464b8870512d90f5e1eb87050e0e26121ebc9a10e222622103c5ab0b3e081c4c986e30016111c009801907e225841fc89710ba2164c2d684cd096626244cd88e501161fe44be851509fa104468c42078b3e02cc21486e300da1c1c1038981098a15e4269859f1242133c4ac84c512d2004c00c801d07e2222c08280e10b2616b44c6808b11ba01a41eb8cdc840f16ac03687070dc61a24223801300320fc410385770ba2259c26684b3111216b44ba85150b26236c045810d130601a4192841103ca48645e08d1910161ba43d745d1816610a437184c50af2134c262891d0ba206cc31445d1898a12e44b2859f0ba218a62d688d68ba3221c00f801300320fc4100806903b2022c67984110b2625aa2bbc957098a254a103c06d0e0e02cc21483370dc6002c23d83f912ae164c2d6895b11aa15e448d820709722552103c1b30632079400583f90cc61a9c23585770f16081a2bcc68f0892111c009801d09a619d473e86c1077a0de48ad81010bf515de29b8689101618ec4e482b70572241c48d892f05260de488644298dc60204005806d129e10a438284c5129625041d7c59f099e251c0edc3f9127d0206005806d07a6020437187090852076c54484cf098a167c0f4c961031b25c41fc8992810302044d4806d031a0f4c4d2832303d2264c32e83af1ef60c7a1d7c081135201b40c685f907a6269419181e9132615dc14b84b712fa19743438b2122a6231c49d83af057204443a0806d156a0d4c2d78ab68aef2694005806d07f225c496b882d1072200c799831f1642231c8a9893b0aee12bc4be45778d0e04441da834f80da0fd41f881df0b122ac40f584111582127427d9280863f2ad42fb860d0c122b04558820b83d6071a0f4c1e900da0f4c0c6808113522ad42c58ab10bf22694191831f069e2adc1a98297079a183460a86ff16421aec27d850b118e24ec4be83af0572104408883b283d301b41e9818d010226a455a858b15622694191831f069e2adc1a9829700162b042bc88ff0ba2082c2bb85f703d115de3c588390f06200c2bb86350d3917461f8842b084e21cc14f8e448af30c8c1f8857904164a34215842703521cac3188e448af30c8c3c588390d3a0fd41f98659045e3d0c49d41e98bbe07a43194353956a07940f18ab102262b021a7c06d0b462ad218fc18d00da0f4c2d08ab4831b02044d4806d07ea0fcc0c685a70ce216342cf88e51e86266c3e9831f03ca24ec34584b909a60ae41d5897d112204347a987830416133c3fc418d8102002c0368993031a0d3c3e9418d8102264c005818d13120d3e267896107f213144b8418d8102264c00585ab12c20fe44b884cd031a2242173c67305cd020603683f507e21c84040857906a622a43dc87d30c1e30542cf89830c7e1aec4c085ad1266236c1b2831f03ca16ac4ab8629099a22240348881123e0b9e19880fd05ce0d3c17443538af2020400584c506a6174426781130f4612e41e6860d182a2c8437f86a50d7613ec26985ad0cca0e8c1d7871b11ae25ac44389650d1a24c238dc3f911ba26344458977126a1a3618f81e50cd7043420882b90765199646a895312b222144aa892f12b60c7c0f28665021a1a3423582b907561e9a2e8c35300da1c7c00585530e350d4e036871f07a60fd41f985a70ce21634269859f151225b4470888d132e12e47a1831f0d1607944bc893708d6043415c83ab05ea1f9424d841106a515e6040806d0e3e002c3358579098a17443d08a89099e167c3d147a180da1c7c0058449097223b459086390d4a134c26787a10b1a167c30947a18bee1e844ae88d512a625644aa892f0c12199423582b90f632d4c4ad47a18aa618243d683f9121a23744c6888b12ee1e8449a47ad9212235c4b5888712ca24c43d0c68b00d204343d045d1899e16b42e8895c8f47258c4ca83f912e515e6036872107e21ee43e9890b00f225d42d6806d0fa6) (ReplayFast.packedGroup 6 0x844009801901ea03b408583350116002c1428071018a2f34638428587d20d7c085832b10e2216443689d310bd084607a832b062a0a74153829307c2210c42c885b10ba217c418838482171bb47af829d054e21c442c886d10b6217432d8ae081db03d4103800b066e03b4262810b0b3e133c3d18f5f054e0452085c0ed098a03d419b868f040e002c0858a1d07ce0c041e18e7d0ce2133c3d1410b81da133c08541c99186237446781b51195042e07684c501ea081c00581c90af2042c3d189731256169c2c684b909a6239c4ce897f11260c6431441c981ea03b419b8f5f0d1e002c08787c3039213141088297050a045407a83c30ce2213c8ad8854852f1a3c08787c3055a09440e78114842303d419b80ed00321f642ac80ba83b7243446e88f7042224820e4c4c50016169c150811590da21941fc886681db03d419b820700da007c0098019003a03b42148f5f022a0a8431d4115822a188403680ed01ea081c214833707860f9c7af868f0016043c3e181db022a133433981c9052e0fd41af8013003a0fc407f883f109e16dc297860f11120c6c54a41c987e60fd43398f4307e20e240fa866305b6073c2db860f0a5e2c2a08ac06d01da076c55180f5066e081c2148f5f0d1e0f0c1f3800b021e1f0c00f82e9039e09442d39229039219c408a860b115d0ba6005806d0aa61c74173c5db12cd076e26a80f5066e1324036820701da10a41e183e7003e004c00e81db052e0e2c1c485b10b4a04040eb8572852f247c38e892483b70b1c07a833700da081c07684291ebe1a3c1e183e70016043c3e18013003a04140ed89671112038436488a9107e198c0e481cf1b4606d44c041db8e3a13bc4b640ed81ea081c07681db1316042c26484ef12e5076e19b8f5f054e16ac43240ed81ea0cdc21181db052e167c059868f01ea081c0058449088e1e8c495867306f203b214bc0f500da007c0098019003a3d7c153852f24c9076e21180f5066e1bb42cf82070016076c23d83f90f4624341e18f5f09060f9c14e88dd06be084447b41db884603d419b86ed0b3e081c00581db099a1e8c48483c31ebe120c1f3829d11ae0d7c479821186320e120edc0f5066e1bb4059868f040e08442d68e7d03b62874449887d10f20d7c7af8319070a0a7443d42118846167c059868f00160fd431f86730f46136479241db863603d419b86ed0b3e02cc34782070b5a39f42c98a1d06be08440ed8995121a3d7c1c2829d11ed08464738f5f04130a9c42c41db863601a444081c383c6079448740f5840e0204005806d07ea0fcc4a880f51232076c10489450e3a252c2cf85930d12251c4a48883063608441fc89410ce63d0c2d6892d11a60da40f281c2842302040ed8209128a24fc26484ef128108260ed808101ea24644f38081041212e44a184c51282002c1fc89470b4e225c46984d30632220c03483e2841313144a083af0015076e0368081129a1c644a28533010201b44a68719128a03d448c831d0cce0adc103895109f6142c286894311720444104892d06d2076c4418211052e0ba43ff82e685d302044a6831d0fc21e747ce82e789862502108c081129a0adc18e8209125a08443f2883722e50846040894d02221a1c0368ab5040e254424e841112922ed4304834e84130444040894d0d0e01b455a820712a20fd41f986bb1e86454c60a85f70c122b0455883b903d61d5c17a88070fca071c3ff89470cfa25020edc081040e2544036894d0e32251428589430a1a22e408884fb01ea246418e84c71efa250207ac08103b6253432d806d0e3225144508081129a01b410389510412250407a8297096e250c108863f0cfe18e44a388b902221344441832906b23df441684fb10060c7c37c4211929a0a5c25b89430d0e2ad415f869107ea0fcc73e8f430d4a24b415c82ef0b5e16544a38ab7156214dc1938699159103d6040820901ea2502104c3ef07e603f454840f5810225340368ab5057e081c4a8869100160fd41f983f9128e19fc2d18e7d1e862adc49683530dd620d43c48209110603d419782e903524792104c06d156a168c55b835301022534193868707de01a45da8209117206a4108862b1095076e040800b00da0edc0ed894b0e3a251426284b909a6133c4a08943110624fc1fc846b021a251c2d3858d112e234c4a4849b064a07943a487e283b7002c2cf85ab05ce251c0ed89408d13167c4a3800b099a25041fc84d5127d198e47a871d11f518ee437871d24c910a64d1871d13150f5e3668e6a876f02044504207810201b4371820707ae21842148703129a18ec03687030c6a0edc1f4837d11610ede03687030c6a0fa41db838f11610ede0368703127218d439f892706d20edc33382b70d4e1a241f983f111fa1a3448983bf02261bb44cc82fb062a0ccc19a86630502238c447879b0bee079442386ef1ea613ec08684ad12f51a36036870311fa199611789388cc70c5419982cb035e238a31dc207010201b42148703129a1b8c1eb88610166007c0098379127218ec1c5915b07d2174414e82a7054619fc47e8a5b179a075c5fb463b80da1c0c4584635854e21c21bcc32b077a0de41f3442980da081c37183d710c202044a7842906561bb42098635088e006429984b70a3a0f041f582a7016d18d631a89710102253c214806d040e1b8c1eb88610166)) (q (ReplayFast.packedGroup 6 0x217a214c2bf15ae22d2209c38510c5103e1c2886300ee1ca438a886f03a7074c43a43e38e4e21c21eac0ff09250e161c2885487830f04388870b130d0f063f38984877719bc56b438580ee004c00e8393077601b472f838514e20ed48ad91d707ce041419b849910ea21c4385863110dd0eee7da8076876b0e4c22383bd07824b0a07bc0f707690ede388806c876b19e40fa43af8cf22b5a1c7c4271a410e1603b83931cbe29c40b64379889211041c68f81250e0f741f490bf1cbd0dae385872313150d76005859f099e04521acc427084a33f21a9c3f507e60afc92641f387ea0fc40f9434f86520c844a640b78ffa02da1a1c3ef07e238046ff84251bf902060408075129d081e03a820713510cbe2e785cd13250c7e27f897e863706a4395411793f6045a188c51f081d0c06338884e85eb00ac8f442ef86363e72174c0231cc903d638980f485a700c41fe41f787363de20d0c1f703410b2e13e8c9e855b043c51e40758d8601d2151c2bf05a50a761af8a7e815b02b497b428586164c32108c2411865082e7729254841301742a541db84463f2a08bc04b0a71042e61c906881eb186c5bb40ed80520f5204fc44b221501de439807581ea01b40768075154a01dc153809e80ef01dc07a806d01da01d4552841309063d7c19583e906be0c5417d83c31c72042c47188fd12260e14493410b8e322a5204fc01f0026006400e88710e32499203bc0f500da03b403a8aa5053a498450d407580ee03d41038075013e0fa4085837d1169042e10380f500ea01dc04f8117001624f445a81db077e042c03941db920208bc48b4117a4c222d203ac07500ee03b407a811703b6498453941db81ea01dc0768075022e08441f482ad03b624e447e822f1225076e07a80ed00ea01dc08b82111ebe0cac24183150cb603d41f4835f00ea01dc2ca85a10d3a2f340ed882d105e18cc401879d0bee082446f820b1199082646188190596248a08bc483053a0a9c149887110b2217442d85a10cb632d40d8886c821703d41f582ff07d201dc0598449088e11041f9926106fa1b042aa85f2813f0a9c43a407781da03d4103806d00ee0f0c0858717013e24948ad8aae813f042c03a806d0e2e027c268888c813f042c03a806d040e03b403b871701ea0f0c04f83e706be2a1408b409f821601d403680ed0e2e027c07a833506560f84446892522e620bc3ce811706e229ac8e5886e822f17842a7410b80da03b40858abd050a03b4438806d01da042c55e899f040e01dc07a844908820a8a085c0ed01ea042c1488870821703b44cf80f500da081c03b83c30d22002c1f483eb05ee042c0328343018a280c638410b81da03d4036820700ee0f0c1f5832b124e199c1f883f50c1e2664040833315b6079418a83e906be2d5c0d7820880eb03b407a820700da0fd41f8807500ee0f0c085811707d60ccc14289ad12250a1607680f500da081c03b83c307d60cac493808106662b6c18a83e906be0e14104ca6b24c222c208bc0ed021603d400c820911c60ccc08b420981da01d4085899f00da081c03b80f5089211041008209157a0a14151c29b0d0617c42e782a30cca0ab61e186bb06ba0df414542a3908631b41b58938850b03b4438420987ea0fc44d6410b81ea01b410380ed00ea01dc1e1808107ea0fc432d871712ba027c08583e706be08244708327050a26b455e428580da21bc14d8683070a08bc4928379126d082607a806d040e03b403b80810cb61c5c4ae809f0216006408bc2a1077602da085c3f507e20cd4573888d2326078c0f28abd0c1e265a04fc06d0e2e03d410380ed00ee0f0c04083e907d60d7c1958ae7124a3dac535838f155d01de4d38717134501d607680f5040e002c059807506660a8c241859707760fac4d3899d122e0f041de85d10d0e196c0f588c9127a168c3d1868112560c745da828480eb03b407a810b00ea162c08b88e311be082432d868707de0fcc7af83e904220c5419a832b06be233443c88cf03d60adc34e882d105e01dc3ce88b7013e3e7431c80dd11ae0a5e31f8492822f045c4af832710ca0a9c0388f5f07d20844478832b06be241c1c2891a822f162c1e186910166002c00f8019052e0cd425d86ed1ebe07fc1538313022e21c432d84c703860ab4799881e855b3dcc213886910ae208443342978b160a5c447832500d218d42c5899903ca3d7c1f4821106560d7c48989270cce0e145ab88fd035201c42ef8a5b04d10a5e32d8327052e078c1568f5f07d2464c1af832b10fe0e1443d807110a50ab6153919310a50a5e32d8297052621f448781e523250a5e7af83e906560d7c10889031ed623a41c7889a84233d7c17d83c31c7101d608580ed01ea081c03689a71596239c03a892b0422245c14983e906be3dac480838f11690846103810b00da03b456588e700ea24ac4d383270cb603d40f18211066a0a5c1f583e7053a0d7c1c28900852f0c9c34383c1077a232449e84bb12fe1bac08883b51071084647381e3052d01d610380ed134e196c05980f50892111c19583790cfe1bb436089171cfa078c1888075052d042e07680f5040e002c036810b134e1e8c56588e70cb60844376891703c6131c14bd19311250a162638892842326544d388e7066a0cac449892b0c8a01a40d988350b721e24089853f122d042e07680f50216) (q (ReplayFast.packedGroup 6 0x6d63578111011a042408783af0aa6293c1e1806d0e460b9c8c88077058e13748eb8ef906be0e4415081c91ed104460e3808d036a0b340408077078601d44d2831d064e24ec08891cb201223fc40281f4822301d41e182c7089211041af83210be2086c79286390222231a10dc3ef109618dc110821d07d5044618e844907ea13ec285897d02223da47be81a912e219f410d432780ea0fd41f986bb1e863d5447691910cfa13ec463897d1f3625c2190c07500ee0a6c93088b2859b023415ccaa500d906d603a892901020cac1e1869106a61aec49d808d07ea0fc403681b50c1e2af41f38389045e29aa0dac32b00ee0fac15085ba811b01dc059808d054e01d40da828f134a0ae4494832b1ebd0ae603b82a707863be403a80b3051e22441fa83f30cc245cc417879d05723d0c33e897110860d7c17742b980ee01c403a88ff1062120c0facf6b11c906d6046807500ee0a9c1e18ef900e204242248441036a17cc47f8891134a264c194864507f2197441789710f3a07d44948339252d07d603b807100ea23fc15383c30882004c19592670d020f940558b0705b607d20dac077011a0a9c1e18ef900e202cc0848ad7075e196433d8115269a0ae40da83f906420cb447b9173065203841b38f96836b24744b488f3036a0d9c7b4408d81660424046808115ae0ebc1478ee70cf60e8c08a8a4f064e0b3448e8969114a07dc56688f2859b042419383230cf6196403b83f9065a1a747b48187105e06a4190879d059a07ac06e81f703920a9478643278cf60cec1fc891d06da0c9c479433b865a0db447b832783ee07aa15cc93107f224d20f5c8a507f222aa046c0b3011a0a3c040408d811a0424059894707f207ac4a0408d8166042403685f915ae0ebc33b808d07f2259c393896e851f19dc56b41eb875e0202089c0b3064d04260f580b30212044c14782b9064f0eec04042b98226042449f89570762257a147c93f12ae258c38a806c83d7042449f811312ae13bc4ae41098226255c15c828f02120f0c77c832712ba043c0f5432781662b5c33c866f09c1042614782b90226255c00f8963064e02cc036870d12be1a3c2d6859f06760e347bc81088677110400f801303b20fa41c9839113a23814478432792c6044c4ab83b712b90c460558d90851f0ae403b82910536241c478934d045e24ba0f5cad700da19bc391895e8227044c4ae81eb12be0a3c4b182f38e1601b2147c11312ba0a3c0f5895f00ee01b4392893f05420ccc7af41eb83d6258c03a81a512c107ae147859b12b61a2c19d811312ba01dc03a896109a6221403685a709721c4c4ac8955127e04341508a7506f20fac483891b075207ac4e482b714b90a3e14782b980ea2582147c28f12be044c4ae851f00ee1124009801d09a6221403684c50aee06944b18713127e0cdc1bc87d90dbe246c0828615120e24bc07085ff1b6208bc14d88f0834b19bc0d2428f82261a5c2de811312ba01b403a870b12c2258c0e3c677034b043c56b4113838e2354147895f064e01dc036807512c206944ac865d0d3a20d43c482b90226178c31985b90c12258c387893f05d70e448e5411392be23544ac88f105e6241c08985b8857301dc14a829f120e3424478428f91aa01dc059851f07ea004c1f980190d1e134c2cf84b90aee01d4045895912aa19a44b0846b0cde195c35a892f03a624fc1478295053e241c11788f0851f01d44b0868f01660fd41f9866f0cae1ad4497828f0bc62744478836313dd0a3e03a89610d1e02cc1fa83f30cde195c35a892f05721a942cf89590c6617dc2c987b083a701dc2208013054e0fa4062839303a30e4405541c7838e16b44af41c78b2e01dc15280b300ea25840d28959038e24fc19983e915a20fac319830b13a1071e32e807512c201b4100828f00ee0a9405983230e1e1a744b1882d105e452456b88030f3a241c33d81eb1236071c76685f711e2178c31941a580ee02cc22086770bba103c0368ad712c61c3c49f82a71cbe364492883e8822b06944b74077870a0c440e9811510ce0e1405980770cf22b5c20981d100d9074e262835c834b257c1fc8990822b11ec00582eb0622074c26981a50229074e175831109b212e40e981a508f6104c005806d10da1e8c1fc870f12bd074e188807707e60fc43578f92834b104c03681a5070a01dc33b81d289b30bac23d838506220d7426e4321910a0fe444542eb88260c4426784d105d60c84191888e85d701dc17584d90cee21b226cc413070a01b426c870f0b42264226cc385016601dc56b85a113290cb633b867b12410bae3348413070a01dc26c82eb01c221dc44781f70d3a21ec417879d1d990bae26c80dd0a8a0e1403b801f002614fc493867b116207dc1cc89cb05d60cb40eb453f80da104c387807710ea215442f86af0c9113661c280b300ee14fc438854f09b22b5a2a7c06d08261c3c43a453f90e219a4209806d0d3a20bc3ce83d925490e160368311070a01dc431886f0a7e1c94773887110ae134c0c388528a973e5446c453f80da0e14431886f0e2621d229cc2bf0cf6195a27fc6af220913be394806c87631c9c0364311862201b21d5c3b1075624f2207c3f507de17742b843e381fa07d2188c3850622218c1f1886a838b07144a2894d0e46252a188c0770cde103c43540c38622030c4a244d98cf6) (ReplayFast.packedGroup 6 0x1314351806d018612e40bc417f8d1e0e640e7810f13a105e6223806d018614cc28e814d09f619bc3478013003a1b6c36e864f021604140b3817902fe0c4c0ef81b51106250c4a0891911a623bc08680e10cda06bc0348f56836b0eac0da871311c224dc4bc8997111a0c9433541b5933a24ac449897f11ce0adc18c810d08220eca0c6c07f00ee0e6c8e581b5031a179c36e41b5873601b426290bd0d5e3de4061418d80ee0e6c8e5807f0cde01b40878ad703ee083a07ec07500da023403f8109067a13340da80fd031a134c26081f30bce178c0e582e7149e1ca42a941f380ee081c040829b1f61063603f81090cde19c40c640fd836a01fc224844101fa19bc33885f281fb07cc0da807f067a023408484490882134c26080fd0397043c22383f107262b5c1f3926d07d214541da81cb105607f60fe8425085634620fec38f1d4907ce03f84cd00da0234040866f09a6043c56b812f0b3e030a0dac07f011a07cc0fe822f045206d2117c07f099a01d4347810907ea0fcc087855d0cae0c04337818c845301fc0d2808083fb1a3c03b83f507e602746c8829b021e0204337865683e701fc2668075011a042403b864f0c7e06d456b8081031a3ec42ae829b060106d603f84d3099a01b40468077040e450c097859f0602073c8e580c2825f081c036810900ee1e8c17387110e2a154c527839323bd02360f9807f025e02340fe81b5039f073c180825100e507ae06184c5041d06d603f866f021206d40f5420f8212293c2a987130f4507f609786dd03e701fc097866f011a1a3c08483f5003e004c1f983f1021e195c4e881d303e61ad42d685dd0bc6076455481c9010a109470441f380da01fc097866f15ae074c45788a10e2622d20e9c68f0cde0fd41f986570d6a274403b83370fb2472c44c889b045e227a097c07f0d1e01dc097820701020f0c19b8fb1021e0a9c3e183e6836b0fbc00983f3003a13341ea412f811a01fc084807707ea0fcc03a820701020f0c19b8fb107ce0a6c18083a5031a19cc7a1408d80fe01dc1fa83f3066219d403a808d040e02047a18fb10fb224ec14d89ba811b01fc046810b00e61a3c15f83f507e619d432b86af00da1b741c68397025e0f7445088a90e2a22d2097c0130cea01b400f8573085208748ca88a10e2622ba085c2bf0d1e01dc224844113a2451c29a87df217e0312046c9db00fe023408585fb0a6a0064895410b80fe1a3c15f84490882274407ec5f30b3e17c2046c07f0d1e0afc07e89d1011903f600c85fb198244aa046c389010101fe0468077003201b407e872d00fe0a8453a833315f101fe04680fd021e01fc03680770e5a081c22483f1187204bc1f48291226e443c085412f8cee0fd41f7801f00260e441c689d10ed103f603f808d040e19dc03685dd081e168c36e80fd01fe04460fb83990c6d03fe45a88b10e1e228207ec6dd242e0e3431b407f811a06d407f808d036a01b4396811107de0bcc33c83f309260fc4084807f098e12bc0f9847b00ee007c0098533025e03f414f862f0c62075c110854d041e045207ec0770026031403985e325521f7c07e81c9068504be223851d02de1cb405980dd07e21b0c03b8597054a04bc062842b084e060c0c08073256e37ac64b81dd13a2178c3258cc7138202120dac07f05e6023422481d30b7a06d453a861483a301dc009806d01ee0a9c0628b1107d103de1e089a706d6268a03fc1f302220bcc046810901ee1a4c17f830b0b7208a41f580770d2616e403f869500ca19e41f783f3092601b406e812e81ef02340fe80f701ff070403640f783fa0bcc088867907ea0fcc08786570d6a023403b84470882004c00e80ff096a03dc03f83350a2a055c2de8a5f054e1bb435481d107d103fe08882f30cf20fcc1f7849305e6004c00c808b04464a1c114801d1f6a03fa0fec06503e6044417986790212023422383ef07e6006424984af098e0374412912b04520c742cb806d025e0fac2bd8532825f0c7c0fe89a7111e25ec4cc834f021a104429b812f0eca200c79985750dca12720fec65d06461c3c34e897f03fa224a18fc94d1286220c08683291eea191218ec01905e604441f7867907e6124c412808d00ee11240da86150fb21cb403641f382220bcc046899103e601b20fec837021a1cf409741f3932a19e403b844707de0fcc00c870f0e1a1c2c4a38981131e074c29982a7092620947c890988397072c4c5831f1191072e0e588bf09fa22f20e5c5010a0a25d208ace25084a3872088c08d040e01b40f98111016602343d18115021201dc1fa83f10e1e293c15381fd03a618cc2c483e90b7208ac0e589d085e7023410341f3811a081c0848111011a1e8c08a80770882004c0f98a4f054e0fa41c98391015618ac6c841f38e1e01b20dac5bd03e616ca088c115021202343d182f30aa50236088808d036a16f403b8081063a0f0c15083ea863b020419985bc8443088421384251a45088668d842b1d4d06d6088808d0d22112422083ef07e61abc1668221036a19e459286db0a96124a0dac06d036a044404681090aa61c9408a4221836a0f4c046821b838a01b20dac6910d5e0b34088808d0212086c0da892112320fe448e831d044201b218ec6790d221abc16683ef07e612641ca42cd87ea0fcc29c4221924a1c8c48f421b822204540fac10f075d)))) (q (q (ReplayFast.packedGroup 6 0x1d447f832b06662b6c1af8a98803f004c15c401d8156004c03b82a105220a6c00f8075003a2692055c013003201d47d8939d0156135404640ab80ee0a6c47f801f0542239418d8291122a25c44488325251a1e143ce82cf12520e2c45940718032004c03b8071054e01d4055859f0b5607a2055c07500261124220807f134a16bc2d085f30c66183400e401f80ee112422082a7053617c200ec8e512e2245447f831b158d00661038013811a007c00e8013015601b2009c01300ee0e4c8ef801307260fa4009839300ee007400f8019052201b407b833724da02ea009c013003a007c03688b511521c444574013811a16ac059801d003e01dc220801300da070417582a7062102ce059808d003a007c03681c1087e0742059c08d0b56007400f80b300da043c0e980c28167007400f80f700d902ae06185ab03810076055808d099e02cc1cb84c309a2007c03b8013003a01b407e89cb020207dc175872c81fb01b4055808d099e02cc00f807706561cb414f85e300e502ce046801f015602cc00e84d10026130c0808f81099e044a059c01f00da023403b84cf015619ec1f18447096e14cc28e864702121cb427d83990dba13442d785950c6207b494280b1062a27bc05981c307b2253444189430cbe3dcc0948f7c8167239c471870f11a502ae04684d10a3e007c21186c300ee111c009801d0156133c26184b7020a042c03685330a3a053407f835f07261cb408480b30b5e16542d08111039203f44e88073052a04544938939134e244c471899112f6266415b866d0d56180c2358b52822b3da448c870f125503fe0be816681fb4d1c5ff40ab811a134400f80ab01fa1ad426188a5113a228443b866d025e0bbc3ce882f099e22c407f91b481fb043c055801f01fa044e07f806c821325cc4b7870f128103f6347866f1cf902ae223801d01564d340ab40ab8882004c03b82eb0156043c28f801f011a108c361844901fa04244e882ff06160fac46c82a70d3649bc2f7410980ee074c175806d07d20a9c0f88a9307d23d9422083f10046172c1b3889e81fb01b403b801f011a108c224844107ea004c00c83f10156364415382a1052218dc30a81a5039202ec26788d90b6a162417d926d06be06c407e401f80ee110400980190212007c0898ee7022a397c0558d91052202ea08ac109022a0d7c36e411582261abc00f8691059a063408a828b02f104560c681090d5e044c5928ee70d220b340468447003a0e1c0ac811502fd063603681090d5e063434882cd0db231b404286770c4a064a0bfc013003a05942688104822b044c036808d096e3b9c28f818d003e042434886af059a108c22080130032007405585330dba3d0421f86a109a201cc0b086430cee04948f381150dee06c40bf81b50a9a26444c78725128d06d669191651b9906c61f893150327188c4c7899f124a15347b441158d223b2c37d82ab067e09d2089c08d022616c403b818d021201cc150821a822704243578115022601b41af801f0d221abc1668192834b0fd41f79316831b042436e818d003e1a4435782cd011a16bc03685ab06be064e29788f5123e236c7b58986831b452400c82e482ff483c6d0417987920e72089c1090db9007e08486910d5e0b34046842300ee007c00981130b5e16542d0829f03b2099c03b829f02f201c411d86c30d221abc166861b01660ebc1af88ad031a00740098107003e0764240817e831b24744a089690c0e235a0bfcdaf265236720bcc07707364782097c361113d044e08486af0226045633786d68227044c0848072822701b4084807705361b741cd817e82131a4403b8449088200640848631021e1f0c14784ff0bde01b414d828705ca0712084c08d00ee112422081090b3a020c2d485af0b6217bc097811309a20452089c69100da1abc1668013003a04140898179066605fe45788b10e4a22820bcc17904c2031403b4179889208b440b8192825f023408485af089211042d485ef047601dc041842308f60ebc7d582f7060600045f48261045904260fa808d088e042426a84bf09a204543158f870582145a08ac06d11f20712084c1c702121a4435782cd03920074009810509b6044e03b810b87363b3a084c01d0d221abc1668013020a099404684230d8601b47008d9d0902429429584f081fb20cc6a8408d80fe042403b84490882004c00c83f1011a01d407e810b040e02040f98fb107860cdc47f82a1054e0f9c04585f113420e2c1108301065d042e07e808d00fe01dc2238013003200740898337072649b41f4934d02b20a8404581150dba004c00e810b20d504560898077011a0e4c1f482a7054201fc1f883f5066e0f9c18387d9089219bc0878ad70c2a16242db818d021213141f184b303960c02089c08d031a01fc3378449088205e408a86af02263d4208ac17900fe03f40368013003204bc2d6808b00fe01b40bc812f0b5a164c08a412f83d601fa08ac179003e02340c6801303ae042403f866f01fa1a3c03b83f507e616dc05986570d6a0454527812f0756194c25c853309f61c6c4b488d70f5a06c414a8342822b01fc3378179003e02340c6801303ae0fc40848447098a0f8c2598515039207f40bf80730c5e118408a417f803e004c0eb8631068505e6046818d01fa01b403f8109002600642d3859f0b1a022c0bf81a50186) (ReplayFast.packedGroup 6 0x115c04280710c5a16fc2e485f722f209ec10f8ed7019e113c2b087cb0092440c20581b508dd033e22b81f9034900ce0388457010a033c6a88d3b0066008c1808cce819f01c40b58457010a18b42e485f722f2033c3a5827b043e3b5c0fb420988ba36120fcc74b03ef3b941a29275028e2aec4e28a7d0772189c14c881b14da1e5c0f18270834b46fc04c802f1c21033e8df80991fda2f44017802d0571028e06f82ac80e3115c03880cf1a96021422985bf0146117472780d3034a377c0ecc1ff068a16fc22981a500160d6c31591b1036e0fa499b809d13f9075e0d390df0b69033e067831c838307040fb40198c5616fc0c983110d661ae400c85ea836f002c2aa90cc82a31b4430a40cf819e05420cfcfa52669054622b8cfd02a238f46128dab084e0244062802500a2318462e85c91f323e8c39a874b0e9e1d4423d847f0a8a1f543a38f091dea0bd41008325033e049c094872f018e06dc2a481d708ba393a0ebc5f709f606f46e1852f0d8a13d20dec47f08fa3bdc5a98414836f115c63180a301223804023880905860b2c8398ff9016a09fc10441518ac24714038414f8c5616fc8d884bd06261a8c09d856303ba0b5411491c682730174006801501a61bdc37880eb0cae123c16c8104819f115c7e18e3d00e2053c700919b0ea61e0411f80558076014c0e0862b0b7e46c409c843f26160544412821700aa184c10f80bb0b360f3c178853309bd0156029843f104a41c401d81c10c5616fc8d880b1200e033c02a81990245033e01781a90076014c31585bf236241c421f930b104a080477081b70a8a0b1c0678613043e02ec86f83cf0549033e0298825007607040589007019e015491180210966075a0a8c03b00a6070497e8053261612f4836403d80a6088c01e82cb25fd02b683692fe80e307e431585bf08ae0c6c7e887511e1201c40de8e3c80e3115c0fc831b1fa21d44784874f0eba1d2c772802d0122103487b9115090201c42a280ad1c024ba41fd8e4f1bbe08fc0a841bd8f961b0c39884f682a33f443a98739012205f40de8ff8815b108c240862b13ba088c01e82dd057a105c2db80850bf6160c52581d503b2049c19e801b1812039476780c9015a29846fd40ad815a41cc184815102a50c662c18d6485ff045411741f986320c8c18e81f908ae0c820fcc31b07ee115c0fc842705fd07e631585bf2362114c0e38481178e339c06490131a42002c27181f90aaa0c7a191c319045e0c7218fc5ef0fd2098c772847086330c6418d831d08ae0c7c190d0ed1c790c7e22b90ef19f90c7622b8d5e8637115c6d5431988ae357c08ac0bd02290c5673c840a852f193414b431189da150423b8020820f03440ae810686170344010430180a21dba154c02b05520ff217fcdab22ca38f217bc25f21990bce22c8d2885df062c4e342eb858e01b2056d007015a3fe2173c58715850b9642192aa85bb088c31584171d92158c540803d04be1efc0bc903721063ef416e86d30116195c26084cd08f10b3e13d862f059608749c683e107be0404075422d8b8608b2166c55b08050b061e78d6283a715842278439080e0044645848b0b7e046c0e987ca857f10e427042b999b23f0c6d142b78d86149a10ac215044e03aa153c45b1c850a9678c8020851f113c2b087cb17b6100a145d0c919150a1637b861484cf378c01b8de884cb02fc2988204845f00e405e84532582059c05241f988a616fc0e391b10016138c2aa90d303f1058612b81611f9108b627281928453097c96d422583fe281210dcc3d1085083e12980fe840f092c6ea41ff9b860f644f741f3848a07ca0fbd06d17f902de02980b683eb002438041f38d9e011422891f5080e11ec2a2906f018107c613d810083db05f468841b182b6034440081b083d70e0c15541e988b635da0f2c45b1a29074e0da81d283c3096c07f41df859201b208dc57d0235075e86f85b283a746c4780819283a31eec97741cfa1be00820c6c001097a06320e6c039017a021a0e5c1b509d90636803818c8017002c3b341c9801642c2091c00b0245071e0058f04838b002c88f41c3801629120e0c00b1fb106d600591888363002c0f041a580163bf20c9c00b089900860058020831b000479a8ff882ff139c9238ff082f3097c905414f80a643f20a6c62f056104be12b80fe822b002c7fb84531e0a053c8e741138d7e0d6a088c52109e9043e1138546821715a41a441099d0a298a080c69326f503fe8b0800d017e18bc34280a7088a46c207ec3c3214103de35086a3050a03ae79a837a811b09544fb8c290c620874046827b2175039e129827b017e1e52061c6230d923fd2055c00b008a31a4228827b01561132059c5d90e8606ea055c451008a10e42ab87a90d7244da03fc4e100fe137a046c62b0b7e27dc13d86150d5e3e9c3e2408182e61e6203fc67d08d901de01583fe80eb01cc71f407186b239142158cfa80db03ac00180e680af002c8168c870df9007e02b81fe803b02c40924013849627ba005c013001500662c886108027004c04080750032004c00e89a50992023200ec01300321a5c03f801d0b5e132c47288910b42264c0e688350f1216544cd81e5003e499c459401f802623944c989290366089200ec697003e006426284c300fd00661e9801300320f0c03880ab003a0c841f583e900da)) (q (ReplayFast.packedGroup 6 0xc490442ad908649fc1f642a594ae0a945d1872516d50a9638f871d0e2e2da214cc7050e3a2db2138cb3f163a0da4591426389ca4c9a111ca150e06286210bca49180e2e8c3848b6884131a5462241f7940e28243858a0c8387017c0e18a0a81f31d1407c836506de27b20f0c3cf079618520eccaab151e296453e41d38a863cac5ce870f16cd071e575870b15dd04e63be8fd481eb2dcc2338bad01ea1c5c5bc406f93ea27941b8836714461f1c4ff4019827201bc0198c930032078472241c5859207420e1c4b1084106de22c8e18831b1afc1ab4139800200640c682630272114c2df819309c618ac8d881b6831b00cc00c806f0002078409c818d08a6071c0e284e303b237720c6c00103c227ba09cc06f003200cc00081e126350436421927f06ad033e21691da80df0064229912d00de017c2c08a6308421ae4239406f8c5601ba057c04102b64aa2037c0190b7e114c89684e7185900ee1e790a0803300ec00c80332605006601d8033201a3914806803b006635ec00c8d1700663e643a88f090ef602bc13d862b00de09644d98e87019e15142c8873518e60aac03483d31d5614bc0cb40cf84b217b475586c320a101be0198f990ea23c24315827b043e021442180cf08f601bc6458e8680df00cc64b8c931f321d447848085019e11ec11f819b0e961d4c3d58781015e15f4315827b043e00a40378201021a1cd40dd842300ce01a439780c70272157c0c68ea50de247220c6cf990ea23c24977852506de046209cc0850c5609ec10f80330b7a3aac27f939d0d9a14f2086c033225e3aaa037c0331f321d4478480cf0902370423f802918e615142a483f900dd033e0198a611d5501be7cc87511e121dec3a787cd0e8e1d2c3b18ee504f6087c3718033192a3244037920d009e001423e80bb245a05bc6f580cf13c63a9207bc6cd25c60f640b78d3706e5033e29292ef0a0e0644361810d093617b43f082590fee1b1c042403b803200ec067803319e61e1c67740cf8076033c22c80331a9e45ec6a940cf807600cc0678dff019e009401d803301ee11640e140f7804a10ac3168e1f0a56024c3a887351e12423c0e082591c11033e01d878708b245ec70140bd943e1c5c510407d8a26108201dd00d007501868b1806122523b2c35189f2807703dc00c803b00fa006407b803b019e02f422c802f0b7e18ac8d8842b21ee00640198e471b52031410b805520ee1d4439a8f09038248240c686a31b861c7c38b8a0924c2275205ec01901ee00ec03e802f006618ac2df80bd1c75033e0198cfa807700bc2e48001006616fc2fb862d04f602bc0808615007611640e180e9085643dc2c1857d0a5a024c02a87530ea21d547ea87350e721dec784847f08fa152427a81c1047609640e986f7019e03ac0fb908f0e3e36cc0ca813b02de04e405d41f79cea382c6f941d399361d6462041c38b7e18b413d8615020202bc00080330b0614b404987511e1202f474486f71d1e085407581152116398208ac25923f902f615a87ca807716fc316827b0c2a0404057802f000200cc22c8d190dee1bc468f858301d60bf405e86a30076108c53385450aaa44540698cdc8077024c3a88f090a5a1cd4829803b038103de00c8033199a07dc0198be7000216fc316827b015e185422c8d7d0dee1bc429681151ade1d8469c85830afa03ac06980f70276195c09c848f189602ea08ac5bf0c5a09ec30a803317ce113c8818a27219e144411d825901720a640e140bd800234640e98d0c807709646824019a136006401980231c890066019801900750156422919a8077008c84d8dfe8033000402a902904fa0bfc05e91750072045422980530b7e18ac8d88bfd0076462c00c41bd883a02d202ad09b041200cc0118d5d042e14b43a98e6f0f0236a40de8054842f466c6ae4209a136008c0198fc31c7507e686f842083ef00cc6ae41c3806635a46c183d90b7e0a1c14d81f7038a18540b481c3158507de6c183d90d9a14cc6be8b6b161a07442f381b316c907062a28f5a834b12040d29114837b08fc6ae416b8fde403a08dce47135e36a2088c25f0aa101c678581108077014c01d81c0806700cc03880a303c100ce019808d00e100ce03880a30c5a115c019825902362fac13d80af043e160c0b58457023608220d2d2df09f1046e03885bf0c5a00cc12c80a3023646c413d80af043e160c0b5c6f7042a47f4075411b80e218b412c89b308ae046c13d821f02d61174748416b84b2115c01880930e9e1d1c3e681a52696109c10082d3055615141e190a10bd9046e0118070806700cc08d845700e2033c104411b806601c4051862d02d616fc3e58561089e44fc645843902da101c0078011223a046c27591b3219105ae019807102d6033e316827b02fa033a0b5c457010a090c22b80710c5a008c13d821f0dc605ac02881a588ba34820b5c457010a06943a787470e961f543a9840d0bee11747108cad19623a4469081fd05ea4d2c39a8fab025215240de86c7068e1ab2067c4e705ca087a019c457010a00cc6a28dd7246a1d4478490531bf500ce22b808500e218b40b480331aa20d1411e827b043e362c76b83d9138a29f414d8aac806701c431685bf02d646c422b808502d200cc05185c90bee45e413d80af043e15f43788ed7019e1584024831482d705a401984570412) (q (ReplayFast.packedGroup 6 0x3f443a8877b1fca3bb46714231805a214405d8e8b1bca013c12380c9206229e4118873285bb00b468a8de90256032427a811901c61b0c90042d98d7e064a160c0c9006a05ac80790af03123cba15ac6cf234645fa14cc4e7179d0a2e0788020850b1b745f686d6821b04345a2427f8a42087a12fcfb9190108a683c8e68844b471421b85911fc1087e9109078841314948fd41f7873a0b620f0c0252411077630981e11e99074e1348b42807300e465241c5885e4d720e0c47b1045044629181c10d8604440198459038a08ec2b090ed238a357c60d8daa838b00cc22c811118c6037c2b0844f02f217ba0e0c0330f96044422c80df18c605e62e085c305150446019845908c204420aec0df0ac234cc21c814f8d261a3c2d9411181be006465e8f1304b600646c4801904b2095404281111c4904de14c8b3916d500ce01981791c9e00cc00c817926cd00ce0bc801900c614cc09b84531056096c182814f1d2234840ae80af1b961204095803302be31041ec86cd0fd500ce574803315a6133451a415d905634846fa81af02ba372a0d7d1771e7a43c20a7c14f02bb0104523414f9056487c22d8d2b0ec2374a09bc53300c605e409b814f1d223614018815d0236310207bc24301ed057612c81af02ba372a0d7d19b1e1606920aec25902ba3e9c5088a86829f00640bc80630a6604dc22d8e9b1b1e00c404987511e12053c8298c40829f09640d28dd302ba3e9c543823f1c5104de299806302f200640a78c4102d20f645748ac3269e00cc57783370e0a0f9c1df8a9b0bfe3a6c75d8d8f026e08ec949414f803205e4299806304b207047488ebb1b0a00c40a7934f035e17f457781d3168106be00c934f04b22cec5748393071617b415c8b550b4e2c4c96e81af1c41053e00c8ebb04b207140a781dd0e3e48220eec25915862ca40e9d2dd142107162fe8b670e1248220e0c45b026f3a6c6c7803108ae024c7378eaf0e9e1d446e987cd1e120704169842b026e34aa0bcc52908b200642998179010a0f640e283e90d9a2dac7c38b6d0dca394a0e2c45902f2074c04284610d9a114c1ec8019017e0b846068e25008208f40e28dce83a7074c22c8179010a118429480191b121b3415a417988b20774230817883bb14cc2948459003209640ee814f0dca3a541048d8908a620ac6a581f684131b94294803115d2008c6928f991cde48243a88dcf0e121dec0ae819502ea37e20a7c14f17420f4c7c39281054a37b415541dd8a5211640e981dd08a620ac6a5846103ef028c00c8cbd1a4a373c8b6816b0846109c2a28ea9103a12848ed41dd83a61164230801904b214a46c48031004634947cc8e6f24121d446e786c30e3e1dec87a819502de05d461e8df883a7116400c84611d29071e7dc8ca6831b1f641df904c830339fc37c86b9032505e600c8e52829f2e849a78b66824b444c0ef411b8d9a4822088cc3f1e164202086c70f165504262a181d302121c9c38a8baa8213074c2a18b750e1a2dc206bc43304120b72046c4a1083101c65c08b5d0e262e1201ecb5f17161c3c5c64033838e1c8c3888b00803b06340c9401980324034019831d011a01c40ff83e90b7e18ac00e80f923620b2c90a803d029e03140b689c680e316fc315801d01f24034019831d2362006404682cb1d9248542b1825f062a035c03840f984fe0a1206bc18100b612ac8c580d7024a04d406240718ac60c4c0ee8110803b007400c808d07d200642b1801d011a18ac2df8ad9061d007600e900d00660c7431585bf23620064046921500e20c8410f827f007901c600e8019011a485419080190c5601c40469215018a07da038c01d0212006480680330c5626e404692150cde1664086830109fe1b6c03881b501f217a45998b350e262c9a086c01d0212166c8068033063a18ac2df91b1003202341658ec9242a158c17b825f062a08a40888443210640dc086831303c2358a086c4a308f211ec08d401d803218ac00e85bf201a00cc18e91b1021a014c160803c821b00643158179011a485406280630a660892038c31100e20c941918084803b18ac8068033003a03d407cceab08b23ac200ec62b043e09fc2df80190ac617ac2218179201a00cc18e91b11372023490a803d04fe46c41658ec90d461a84189805b064e193406b84a3021a11e424384cd003a03e2193d1b10626016c32b86c102a241cc06280b486234e5c74740719cc21b34038430f86220faa156cfb9267105469a082ac8247112c0a8400f801e048a14cc71f05310bde2b182f686070c0c18742638b8e098a161c04705850c6e18b8654861f0c3418740719d0e35bc7448071012d03e62fd80f9010a3984682842b063507de0fb8dc2864b0c8c0fe91011af5042631585bf02110c8e0fe939708563334682824322010c8685083cf079a3fe218fcf55078a185a18ec00119250c6e6b48e6121ee36ca08dce4502363572180c9ef04863572091c4750245088e1118a168247048c25640638a5e0c0202cc059041210d403192bc85732e7415c8b9e862b16fc8d885ed0daa1f42188c33302210c06296922e829741549cc814b0e4e28b217fcba1173e1c245b342e5940a287c3898a2485bb44a48be8312817b02f451142d995520212077c0ef057b003c5e242b98e062e820fbc1f705721c943898a2c857328a43878a2a856b) (ReplayFast.packedGroup 6 0x18c414580331b2d0a2e22b915d1b010a1e22d8d9284a310cc507424f802e093c2b3845704323602127c0170432159c02f824e838b1a8c15f4125824a30fa0dac6310065060684b806c824b3bac4f4411f9fda04ac09240ab88b64d9200bc017015633e422b8cfb08b24ad467f40ab802e047c0da85e50302115c00c8d5d1c92009405541b5802e047c97a418188ae316c0518d6d2639030e12280c2823f403408f8017054d047e00b883d1f72028c2178a0b23b64ad4296811f038a114402287a923ea155c2c6858b095e06d46e1818104a1047e21791db0942282c2bf8fb9188e4abc0f980c50916440c08f823084a31ac415c41c5818a07120f9c44f0b86432c16640ab84f2370a00bc017015607cc1438457040a095c174823b01ee346c296825120950a1e22b8ccd1c6a006468d8247012e1d4478493011a3d09463118d1e83e7005c41e81f284371d343b68fa883e7005c05592b503cf116c0bcc4591a5502ae22d80aa82bb1af416c40e3945e01a4534401d86ae1af400e40dd8c620572055c0170156038c06e845902f10516217814481bb03740128279256a05ce22c8ec681bb03740b94179885a4ad40a28d8e82e710b40a282871b250516505805f08a2011428780bf23ea029486f828b107503de05f90ea81bb3e643a88f090a5a3ee405192b508b2037476240e38156005c296845701c6360410280bf21d6095c75981f31ce5038e055801708ae14b405180e31d66115c01282791d6d038e22b81c71f321d4478480dd8c6210e40bc828e8157005c41e801701ba03dc22c845701460514296827b0c5e04040558be117ca350c6c186c90c464c043f887e90fda1fcc40a8ee50eba1df42e98545238a34e40b28027025603247d680e3153e065c0f3817102e60c5c3cc414588ae09ec3178101015635f40be91850176003410d8c690916121430a8fd30c25037600b80f708b214b4012827908ae028c06e8f990ea23c243bd874b1dca09ec051862f02023ac46f9907909e639d423d821b01764bf40b78215028a3bb40c88195018e372409383d3009228fc155421b820210e400a800d224231a420486150de2421a06ec0dd02fa3ac206ec27b0c5e04047cc874f0e8e009404880bb0436005402780dd0256046403583d304020aac758918517ae3fc207bc83d0032028c296845708b203dc1288d7e81ef115c00c802501ee31b408d8eb481ef006422b84591d5a028c16784570032116475680f71bde386c58d8f990ea23c2427a86c30e963b943a9873908ae0064051903f215a0d041318f990e9e00946508c9d19463ad415b8dc50256209c064811902e2079c1ed9230856f034c84391c481ef3e643a8877b0e9e1d1c3a987ab08ae09ec00c817d09ce02ec00a8eb5056e03dc63642b782fa09ec05d80151fe2013c8c2802508ae00640bf922507063714095806b040238ba143c9b5001a093e86e8e0c843f093c10f42798a561b24904421b9b923ac402491c509ce0e04634821b226d030e061907884bf13cc79e912684a300646518d6d1d5906c627381b083d345ec0f441f3887207ca11ad1db0463017c25484a5037908a612d8453181a02a40208166802f116c00b41ed888612520f4cfb903cb18bc2c0916300c2005413c831f1f16185c22591f281870d1472640178146005c05f80c308ae097c0f4915d1d1a079476f827b20ee09040b7817d03063cd46f2862f042a043c1588e6107a61b3c7f741e988ae07a422c8e8883d302fc91f921e83cb3a3400c9240818702fc22b80c308ae094c0f280ff22ba3a320f2c25301fe487a061ce15247e383a00bc45b002e35dc22b8d6f00fa11646b9407d84f6214402f862f0b0201f430b4017802e079422b8d0d00be09ec428862f0b02185c21084590a26344200bc01708b6030c22b80191d1a4574318801900663a8a061c45705ba030c8068e8a8187115c8068e0f049a0c0200bc017018607b411a81e883db07b40f2852d1a060064689861f043d07b622d8f990ea23c243a987ab004a07b400c89f7185239a416386c304860dd493492ef068237a44f18e9a83db3e643a88f0908ae07b47308e8b049e0c020f6c52d201a08a474f40c3802e030c22b8d6f046a35dc10c8d750c6210cc0f640c3802e116c06141ed843a105c2fd89f68187115c29680c319b6340c6868d151fa2017c00c827b0ea202ec6898f0902de48440f682f6818705b422b80c30032187c80683011d15030e7cc87510ef614b422b8e691b7e3a340958eed02de20ec428828704862a1c51784d10976476a00bc231002e08d46bb82191f4e35d200bc23108b614b422b82db008e005c6868d1500be006413d80bb1a2605bc12380970e961d44772877b1e12064409391ad19c613cc8018144802f14b41288f990ea21dec10e8fa72452005c061827b0c5e02ec91b938c81873a7c12380c31d4508c622b82311ade08d46bb82191aea457431880331af108d622b900d1add08c6051845b08ae08c411a8db71b7e017c13d80bb02fa2fc211ac23108ae094401682dd003209ec1828d0d046a2144156817d07c20b4468882b7074d0c167e887510ef614b422b8eed02de214474582470603030c74742dd88ae3a348ae921e846314b422b825102ca08c46df8459059e36ea118cfd10e961d3c3a88ee50eba3c2416e801904f60bdc0b7823085ef))))) (q (q (q (ReplayFast.packedGroup 6 0xc8e0008d0e86430004749431f80023a1a18ec0011d210c5e0008e96862b00046dc431180023212187c0011b950c2e0008cde860b000469d43018002374217bc0011b550bce0008e9485d3000475d42dd8002349216cc0011d850b3e0008e4e859b00046f342c18002366a15fc0011bed0aee0008df8857300046eb42b7800237d215ac0011bf50aa60008ce6854f00046f5428f8002377a143c0011d5109fe0008ea484f300046e042678002345a130c0011c2d09460008d7a849f0004722422d8002325a111c0011d55087e0008d2683d3000467e41e7800238420e4c0011c41071e0008e008387000471341bf800233d20dbc0011b4105e60008d5082e7000471240ab800235c2037c0011abd005e5f580018002115c00b802308b6006499d8e4a800302ac0b9800100dd046640681188273120415a40ab82e601cc00b8fe90002179204bc4810581000600b817308ae0004055801921363922000c017027205cc00082471cda025a000c17908ae05cc98d817318b600046b680aa82f3115c6ae81738046005a09cd09b0157115c22d80ab002e008c725412f887a370a04bc52d012d02ae00b802326d23fa400b4097802e00fc62c809680fb01a44d5405582ca26aa00bc01700fa02ac0518173025e06fc22d805500fa02ac0b984570272095c05180fe8273347409c805f017e2f2c05a912519da05bc77d8ce082e701540b9817908ae333468d803104f2347a0bcc05502e6006471a4173a2ba116c806805502f105360be883a817b18bc78b40ab80aa01f405e80ab029a491476f817d18d5053605e80ab00fa015422b814d08b634720a6c0bf00be303c0f340ab817a01f402a8017014605cc22b827b0156341402f8459200a3102055c0ab0a5a09ec00c845723361d4478481c3029a108c0db824704fe489c68c41c38032115c0be885120f2346a0b9c0bd00aa05cc0dfc05503cd05ce0be8299108605f4273851d08b6129469640bd817a015403e8457017e0ba41148173248a14b468d80c319c905ce0e3852d08b6030c69740bd80aa01f400b80bd038600640b981bf036d070e0e18ce908c233b20e1ceff23361d2c772845b1a164cd469540bd802e015403e81c30032115c0f481c9036e00c413c8247017a39d20f4c1e91992001c67541e98a5a07a466580c319a507a68cd80070ea61d2c63687391dca0a9a0e4c423240633320e1c1c3038f116c67641c388b633547d08d0a837f108c22b8d07244e341410f8ccc836f108c913822082e7053422c8cd0829b001c17941398846480c68e411984964e3a05ec46508c6412a055c45708b633340f48cd48153114c116817d17961f0486180b880fb015422b932e80eb09840ea405580aa01d400b83f726d20064037407580aa005c039801908ae116c9a2406f88b201d202ac055002e028c22b80bd00de0064922807d22c2016c00680151dbe115c9228019194602fc83b827b005610ac0c1852d02e6467c23d9133020a331416f814c80df02f402a8017014604e43de81390156096c05f8453015220ec8ab827300be2d347dc80d702be05dc03781be81af017c5a680d7107502ae09c80aa81af061417e80d680df046419580630a6601bc63d4139817e10ac8ae8139044608a498a41399e4e02fc89282ba823318c495c40bd80aa005c0518119041e10ac9228f270a5a070c8b0805b009e003400a8edf02de02fc83b827b0b92115c31780ff0202095c0db817b20e63b2c15883d30656475c90b83370a6604e405e8dc8836f18bc22b842b0c7a0ac410082a90a9a06da0e1d16100b6003400a8edf02de491405f842b030605f4793907704f618bc08083131d960ac4195810f07a614b422b91d7027236640618db28273041423d81390329046602a80bf002e10ac08c81c3224a0a3c0218e7702be116c0d0824e8387005c02a8119017e10ac0e180431cee116c0e3815b049e0724290825083933c9c6e941c788ae1f6c0d0c05f107608c40de841b084206840e441c3802e015408c8457017e10ac051845b038e099c15b805f22ae06fc137828700be01040ad80d125ca0c2c86f81c2856f115c3ed426788ae10ac1fb828f04ce01040fc8eaf1c3a081c73941f980be20ec0de812103f2072208cc055017e005c2158119224a116c8ae824e851f10ac22d824f22ae09bc143c76105063692127c4571e4e371a08cc457017e088c22d824f0232017c6f8424f849e14b4061422388ae10ac95b817d0f82139c41d80b9108643e41e3851d1e4e12dc25c82231b91099e1338dd8849f4574739417388ae3c9c6e24119a1ba37c202ac01702e60064127856700aa403422b807d88b23ab202ac173002e093c21590f7003209ec22b8567005618bc03e81010a5a37147cc80551f461d4423d877b241212f475a871f023604640ca8c6d024e05bc05d8015001a01741518104849f005c0b980a3049e403422b92d0849f115c00c807d1afe01f422b802b0856360c2968623202e27843eb854d101e353c2eb82cf1ad105ce1278017050e05cc14742a7868a090c81f4173885643dc22b802b0c62116c8fc81730a5a3e6439a87530f7a151439c92090d8630a42f68e1d047609640cd82391ce60d041a289e31be105ce22d863107ee45740198172851f115c22d8eb322ba02aa145c23f0336435c8df4287849e005c143845b07ee) (ReplayFast.packedGroup 6 0x8c7f4803f88be093a017d20305d1007e0118332801f14941a3400198f200fc0078001214e3f0421d840514de111421d8023160e151400f806f038e008c01780950ea62054198812f0671007e3cf803f00a644dc058808703da0222000c00f079e1a4409a879f20da003c348802308761e7c01f8405016e02c48538a6f04d2110c7e083cf026a014c284912b211204f47a58001030a007c29984d7079e1bfc02c8078803f008c5838269079e16348508fb1003e0bb400d808502da0a72000c3cf004605f428685130f4a059426b8fb10001003e01f80530046003c8538fc1087615142028a6f088602ec041808b03de07ec28480ad0a2e130431985ba815b003c01f843b080a020c02980bb214e3f042a28a6f011607bc28481fb09a602b42dd408b8046014c05d8b0704d2110c20f8281079a068c28e84b9097618cc2848201021a022c5988a43030e2c22086c1c318e60d72045cb0704d22cb45838269021a074a041c053007e008c007843b017602d48538a6f160e09a40458307015a063437f8082815b008c319408b80a600fc011800f087602ec8538a6f160e09a420f8281079a18cc041c0231b8614cc0318b4116521c4c59d400f9f823fdc011801904d22c1c02980bb04fa069c21d8053007e008404180bb04fa358c09a879f080a022c221883d001e30e4056400f80a602ec6b180230b3e18346a38ef90a32003c0318b0516822cf4594870f064d020e02980bb04fa02d46b181350f3e00fc041840508121114115831303db168c8d8413580a63f0421d81350a12169c6ab843b026a129c26e41d3960e074a059c19b016507a60f69256837f0f248fc40038126000c01782b9223607220dac019004600b4028845f21de0bcc0fa836a819b0aec22f82a681330cec13c801908be47e2046c219050d00c610c82e8805b03341ac802d064600c418584810132403c04687ce813300b419180cd00e600c41858099017e0d642a2854d037e0d2416e83ab08c245741924099864600d4240835906c6091c04c8751011b3c248b4821e806303341ac802d064601cc0da8363000e00c412384230762489c04c82670ea61d4422e88151e120c94046821f072617620dac0cd06b200b4191807306da10c402080bf036a15142a681bf043a0d241298e7725aa0eac81b815b231a06820dac359064601cc89a8085048a1b3c2ec880d10263b9478a8f09207a48441d182a882c302fc73b815b037903360668325003207a48ae83aa81ef352c05f8228819b00b40f4821f09f606d2016c02d06b200641d4832508c20b72016c0cd07520c2c07b8363005a0c9483e87511e12313c10f40f7864a1174133814503d103361d481e9019a0d6400c91410755033619281e9019a17241d8845d107a099a066c0bf01ee44640b080cd06b206fc1c5808487530f9c95a83a887cf0f9c1b1801906b2091c10f852f0d924c0460d87f123fe0c2a1f3c36d086235b2072c02701c908d639b87e91dca456414740618146008c05f826507de08d4185830f005645ac211842708c209e403091f8846b08d41928bdd055108d61f382b70ebe108c11a81fc87cf00d43b5916b07ce108c21382bb244e0a9a1f7c323063a0c543b582cc87d7153476a917e819b12340b080cc87d30bdc78d81b681cb04ac072436586ca45a21f3c461056d0f96230834687c74c0416c43dd8c6217b436184f907ab14bc9cb43cb84964c42178c2f10d46299a1e4c461061d0e561ca8104878f091c19c43c184923fb210bc52f042d07d6095844f0ad6108c830817303ea0efe06e8084877710e42228557080a1adc84c43b9890a3f3a0efc085187e444c0ef43b786de117c1a743b5857e0d4c1a2902313d10ece1b4821906d50ec6011835904320b721d7c36b08be09421d5c02307530b7422f8266874f0ba422f827e874b090c11e817880ab031402a43a3a56e0c921cec049008202aa18cc6f101bf037c21c862f210e0e7418c8a66873b037c3178ecb210e3a621cdc4e719650e6606f8d6c872f4c04193427580320c82099c133027644cc13a856e872b11ec5fa41ff8a5e0c5a065c1ff01950e4e1fc9168811b45ec364939680c316048d7808d14a218bc03082f91f1614cc09f85c70b8a4094350807f0b6504e609c80848197021436e83e9158900f6065803d0e261c2c5b04113a682044c0c943918c824e021c7c6412155072e0e58192871b1d74893438b840e0aa20f5c0c3059906c612b808482ff054c0ac817f03d506066a581b0802727bc00986cf059206042ec40c18182091485987f08713057c04241dd820207720f2d17b03c90e160178c20831b0a440c6411189f60442181c2fb06050e06274920685470404151407f8f9201fa030c62f00c10d967ed843c83bf077c04241f5849230fc3a9874f0f021d740ef884d03ea00bc60b41f7948228ec1b28a38800300040fb409b8002026a109c00104250de6000917883b700040ed4375800240e21b8c00119750dbe0008ebe86db00045e44085800202121b5c0011b110da60008d8686cf000465b43638002333a1b0c0011a890d760008d8a86b7000465e43598002348a1a9c0011c450d3e0008ea6868f000475c434380023b0219dc0011b990ce60008e508667000471e43318002394a197c00118c10cb60008c62865300046c2432780023af2192c0011a41)) (q (ReplayFast.packedGroup 6 0xd3c5e5813880eb007c01690ef22ca01d40fe80a9017e093a03ad15d059e01b6318808680d7007c0158005005e01ec01c802d05c243bc8b28423059e480c1274039a28a008c03c402f803e00e417b8481005e01ac95f82ce80d70014017805388c20ca2017c02b000a00e417b84e7032600bc3a58052805f3c5401780539fa201ba017c01f005e01bc3a787cd214a108c80785450bee05f48ae824f184a00b45dd826f051617040be8bbb1da636d4029800109ce3fac035809f0ce642642dc92d303b501ae13783411a0208dc11d8131038d00e600f8005005e17242fb8039013245740df4039804600b4002845f003e00bc240812b007209447cc911521ee38ac3a88545058e3c241ee89f704b2077c1304039804600b48b28fb9004600b421191db24061284230812b0902028c19491151c5618c42a282c7103a27dc0ef81c8805f276c039802d08be086419d834f22ca108c2309203068d0016015801f000a47e400c833b13b601cc185802f060a001c2138035a01a09e2017c01900e6276c185833b248a45846388279001a0fa421380a5006e0e22002c02b003e0014017801913b601cc016812b21de0d3c01a82511dbe05bc0be8c2704fd00d6877812b09023e6484991151c561d441308545058e3c2410e91e70e6e47340a4827e805f0a1c87783ab0661001600f84810112001401680391fd20dac95f82e8800b017c24080350256459401785250e6e05ac3f687f30a8a1d1c3ae875501ca01b47cc8005058e0dac613806b02de08040d980b502e601d46384089803e00644ed802d24ba4592015c01f005602248fc801913b60cec039830b201a09e42138007060a31c48b083e9001a00dc0d880a68113018424080c920260224016808f21e21d7c02f875b1dca3eb40b780bb005e006413d8072805f108c0174089890201844ed8019045e02241b5408f805a1d7c1ea81ae80c30b0415d801913b600b480690ef054d00ae00f802b05821204047802d21de0a9c8ae82b700c214948d4836080c30adc16080610469023e0158023051d022e22f8278805700ac01685f700b1022601a919b1fca46a43a78189071900ae00f80650056022403d812b0ed61d7c211825f0a5e4e5c901832680f7117c03d4089803e117c240807b84f245741e4401f866601ec0f380890156007c04782f3011611ec1888a3d013602fc89a845f0162018418f8303041a480c9988f350b1e4bb2047c01f00f6079c04480ab00860bcc045847b010a0ccc73b82e1017e117c22980b1063e0c84078805f22ae008486e826f03320c7429280c081130ccc00f82f30122022200fc01f011e01ec0f38a3d013a097407f8332813b09d4191808b08f602ac1238025016d026e0af8e76811f01ec0f38a3d011e083c0428275048a09d400c80ca811f09d404282450646022c23d809d015501ee199808f00460c8c01480d1059a02b439c875300f60c5489a9233015501ee06882cd015a1ce43a980230646023c04d807a81a3008c1918029011611ec06883150256449c3ad86e11dca1d44089807b80f602aa089c0bf04d602c2068c023064600a4047808b08f644d4055823f016f07fc8d340ad811e022c23d80ad062a44d491280ab063a08fc10440ad811e022c04d80ab047e11ec104831d02fa139c8ae8211063e06d4190409b80460c8c05f80b7025e0c72047c08b08f6021419980230646026c164812b011e01b4055875b0eba02fc77287ed016205bc7d682cd016e1cdc18e409b810a0ccc18a80ad01560e7405f8c0d01620c8411e819b02de026c11c87910ee23c240a39211059a02dc18e409b868207a404d40ad810a0ccc0118323011611ec124809d9fda1d447848a61062d023e124811e81170ccc09a8085011602ac0568113011602ac09a808501a20c5404e831d011e096c129832103ce0b2436781d107b20c5a047c08b015602b4058816f01a20c5409a808500020c8c095809d063a0c4451e813d059a05ec0bb8525028217d404781e71e3e497c19092111fba1fcc30d877d22620aca047c08503520b240ad8a37011e0b8c19581f682b73c8c2998b1c8283021418a8e77145e079c9249386827b022c05580ad016205bc0688135010a05041a2816706a904d6000832301a20c5404e831d011602ac19980ad025f095c08682cd02be39dc90989bf03ce0904190410d8a4a45640ba877681a30ccc045839d013a0c740558311147a02b489a80b1181a0214190845d0a4a0c7c0f5805f02b603440bb92e51465027604e810d05e5027604e8311147a0ccc0568684821b45740864113848a08f41908f1f03cd02c676f883b0161043622f831e816f05f40a68edf01630c7c22f82f2813b02dc0588315011602ac000833304ae02b412980852316079c924813f0592270c17c809d07da026c4f640b78476022c05592b7059a0ccc12d8257015a094c19080850136079c105819b0d9e07ac3d9823920021e440c590208163000419183150256022c055833304ae02b44d580a1013a044c04d89b0813b139c0be815f014202746268192815b02fc04580aa812b1dd42eb408984320224190408b81120c840008323062e00940498d6b0ea10226199801905e6117c18f805f0c620c5c86e80328003016400c89db0002007a043c033064d020e34f81ab15150166011833100b201e623082ce80b3) (q (ReplayFast.packedGroup 6 0xd8400b80a3004600b4213835d260214bc3f680c30f9a02143c9803902f1014e019900d076500ee17e914a8067006401583af22ba0064029836a8063018c7768301189e0c3a00ec01d02fa139c8ae8031003209ec3178edf0176461400a81530066007c22a815d011e01fc05a86f707360d4428e86dd097203d2019c17d04f602ec00680a309ce3fac072862f07720eec30a80f9063100c600e915d00620edc01980bf17961f0482e80a70dba021460f80a1048a27aa019d15d076e139c0be8023005a0ecc10c80f71f320b6400f87530ea21b2429787391e1213e423d8823042205ca018c01d22ba00ac1d7801d004600b40158f990ea61eac018845f036a0b648fc9225006500c600e915d004600b47cc87511e121d4c3d5802b0c62088c297803301ba00c400f403382fa021414c83d904861b3499940318b92096491281a50131007601d801d006218c4019811108c20b62018c01d018200ec01880630146008c01683b300ae02141ef83e100e203443de8585108101c6011802d00c60ecc02b808507c2028c139829105260d2c065907280af00943fa811b0685007601d803100c614cc051801904f618bc08080e50246015c30b86150b06111403a82f907c20cac03886dd010a00748e589d880ff088c1a180ef06b901d6051907306260f7c1de92c302a901c617c83e106561b74042801d04e20de4122836880af028c13d862f0202039400c8f251eaa0f0c07e80fb1d96015c1f0832b08aa0214020829b04e20e942b481d4808309ec31781010d0a042c136403b8062028c03a80bf007609ec317810122c203fc83b80e506fe048c00a800d04ae485c16f808500823d5402b80a102ad010603185330c2a1114052808f13b100ee05f8075006214cc051803b01961ef402f88410866476c254814510760c0c1bf8a330afe0bc419a833700fe212c2708161052d00ee05f829322ae1ef2018c533007601c431780310f7a02fc051805f1f72210421991db095212840a28a330b2e164c270833f0d02124c020809c806301c4317863100620ecc01d8533004600b43de806b108210cc23d8ee280e3018c2998023005a032c038832701560ca47cc87511e1200cc00c9301068d00ce19380a3074e00c4420843323b612a401985850ac202bc05c40ab864e01d405f8347015602dc17440ab817e028c13d8edf01ca045a038c0cb007614cc0518023005a01c480688410866476c254857f0b0a02bc37f8ecb062602e4351807f09c218fc23d80ab021201ac1ae40ab814601d40a280ab0a7502be05182f904ee0ab2038c11f019600ec0318533014604440388109054a3e1c1c890a10d5e03cc184867917c501c608880cb01461a840388f55015e1be437e80f302f6194406c40af951a3d5435180cb00c614cc32684eb0d6e03547a484ad01f60edc05786c9017e288a057c3b7015e086408940fb8d6e028c84286f30b060342057c4390b32007c84280f7076501c635085330222018c057807108720b9405f845501f60a1400240fb826e0bfa057c53300c600ec0578023005a01a458b82e50b360a3430b87bc815f294c526871314a900ee299803b04f64a0405780fb020e0b6408484c109aa476c22e8286820f14cc01d827b250202bc23080fb864e0e9c08484330982476a057c03b04f64a0403185330c6203ec2308327074e00c4420859305ce02bc10b40fb80760a5413d92810a660b643de88410b26052a01dc063004600b401d862f0c6203ec16c836f0d921ef48ab80bf03c20eca07dc03b0c5e18c423083a7248600c201dc023019604bc01d84c101f613548ed87bc8077018c29982a5021200ec8508f870d5e02ec18482f900321b5c006813f0dba19e433d8106825f028c193846105b2079408fc45d0445045e0bd80bc8227476c031853306de0d9c1b882e905b21b245a48b6b172e2e0c14383db075a104424b87991736078c2cd8b1481f7133401184c107020cf406580a301ca04fc350902501e618543798132811b02341db403180620d1a07bc3b7043203bc14340f38cae40942be908481e30cec13c80ef8046312401640e585fa0c240bb837a81ab05dc06a40d1a0e60dea055c0bf04a60abc05540cb805e117c0f8835a818300bc22f835a8173053c234407d80fa26f205bc61d143d02d60be84e702b23fac162821502fe0d5a058d0fb01de0b0a057c15f0db901ae012806a815b04ac4d58f990ea21dec29289cf1dda12ec28189cc8157497c15940a9a2660e52053c01d02f60f1405c409f8002172486a856d022e438c12a8099185e11ec09582ea813b0b5407981ce81370f1c0374095851e4df417b408f877a0df400e4089830640ba043c13b261d01ee2b4804b21a101e629283a6807f0d1404a402b805601d400c80f70662118416780190662457401f402b80ea114c876802a80eb01d487684530302001203ac075003201e41984075a1da114c12d80af000901660b38e7680071fa43f98ee50eaa000a000c02d00020162035d0c50e6d0006016801913b6007c000843b003203ec011832d039a01ba000c02d000200644ed801f091a11ec01182f706723f447388750807318bc13d82cb043a4e341f083df01d500be7dc822c800b0014230801f00560014017807b007201ac03a8c7108be021c0a69157068e0724137932d2589021e638827f04c2) (ReplayFast.packedGroup 6 0x2141378114801700140078091003e18c400580ef000e108c901808c8023466c007400b800a45741db40058c5e032c051827b0016001407c90850b0603aa002c0a30196002c008827b00320014075821500ba0b2c7dd858300360054890838f22a9005613d80cb0146002c00280eb0b0608542e285c70022007c00786570d4216ec2da842324dd00162e285c70896111405180cb00160044014827b003a0c2418386f725fa060c00a800d202214746a3849f096e12bc25c8657002e16f415083d1268200141518104802f007c00785450cfe0e54002401180224bf407c800d18d1004613d80eb042a0dec186805d1f7607740088c688017032c05182fd05f21a8c1138017004210e42dd8a670afa002a010c01708f6089c13d8021055608ec007801f24ee00ca00bc22704f60084155823b0d460bec17e915d0196028c00c800f0122008c0168017003e46fc3a787470f9a00cc211800705a60d3c2a2878d05ea03c40938087067e0a8c1364033844e09ec01082ab0476003c00f91bf0ea23c243a787cd0d460be417e915d0146032c00c8023005a0094533854507fa08849809396802f1a8c17c82fd0872299c2b28033002e31a46a09024806710e435182f905fa09ec00e86f101be034c8908015023a143405d4021844e1a8c17c82fd0146032c1f091d7004210e42dd8a670afa159400581c509ba127c2859025002d002e8648401001500861f0800f012200a414d8379003a0be48eb8227004600b400f802108f605a40718fa28043028c065802905360f8417c91d7065600cc00f800f0122007411386a305f60bf48ae80191eba0de40eb8021002a0034082816d01e228bc54180e114f5008600780910032007404280cb014609ec05d8c4b002e171c0108037204a1b64069816303b100de0078091003a190401b80da8043003c048801d00460084026803782d2040a019c2270d4609ec16b82bd208a448405d90251896005a014c0cb014609ec00c800f01220074011802d23160224181923901d6005434280bd044e043c11d91d7065609b402091cd003e1514601882908f601f44048162802f09ec30a400f806600dc30d803b002e02fc0078039005244d401f8084805302fc00e8265003e1534011802d005200740cd82410baa00f483d880d10223c543bf90ad037209bc03391570e5e0a9c0648278807302fc30d801d004600b415c8039010a449413281b7003e06bc29781c2807f00fc8ab862f00e100fe30d826f05124bcc1028f150232007a007c3530336007415f80bf001e44d4042823d068a31d41a187b307ae4b22007c01d04ca003a01ec029213900ee0198037007618bc1d9403b807a00ec05f91252232007c00e803f054e117c030403f817e3c6c22280530076449488c801f004600b4021805b00f206bc01f405b9dbe018c0b79323061e016622e827880a71a4c34880c104f61862021c0bf0112462c8929119003e0c0c12980a324be0c4c97682d10a8a41148b08097007f022c8fc400f803e0074011802d057e0cec3af81af08460884901800e807b00f4317803b076d00f630d8085014600e410780570077457401d4039848a00fa01bc033002e02fc01b801d00720c0c05180d68077491405f801d008500de01c80cb014600dc07387bc806f00dc01c80cb017e028c00e803d076e0afc1a98edf22c241dc0cd803b00b60c4c157823b04ae02141a28773266900f601c803d0f79013e0b9845f04c100f601b8039019602fc051801d004600b413d8edf22c241dc0b7803b00b60c4c31e82af079e0ac411d82570c2e166c2c880850b3a1ea400f804f084e00f4029404f854e081c13040378072032c05f80a3003a008c1a3804f074e09ec76f916101ce41dc01d805b03920c4c31e82af079e0ac412b86170b2202142ce87a9003e07f401b404f817e0074922804f0087010c0d0404f9076017c0de812123b6108c8ab826f039207e41418045003d00e606580bf0146462c0448303062600e4042825707c2330a01cc039017e0c0c06580a30112462c189801d004600b41af804f2232094c02c925f05aa007c96a82bd208a20242a2847b21ba01dc1db87cf0d9e4e12027c039017e0074027807502e60ae4122845f04c220ec8ab816f04de3fea03ad15d00e3015c1258023005a066c1a282390f1e3c543ae880d01da01d422f807123f101d613c8071a3061b3c1e5801e80af0074066404f817e00741db883b02de0ed201cc0bf0606032c051808923160c4c00e827b1dbe458492280e702de0054006804f0072021407f80bd0476475c16f805300ae0afc1a98d490132041423d86cd0a5e082c8b34057817e0c0c06580a30112462c189827b01ce00e4042801d1dbe05bc8b080ff0476014c365800d017a0b7c8eb83d302a20054011802d00ae0d1415c80290dba098c038837705920b04082847b07d6007c248848901e501c636587b30f6a1eac3db8f150efe1fc4409916901660f2c23d854523d6007a02bc3730f663b9478a82390286066c15c405386ea070c15a819b0a3500e605f810e802f005c194805308ba094200bc35d00660da400e836126021fcc3f888150a5e1b240298251075e015c00f8023005a014400b80c30109005e0198369003a0d8400b80a3004600b401c81790052066c120873b0bb203242a291c50609015e0198369003a)))) (q (q (ReplayFast.packedGroup 5 0x1ba002cdc30007000c00e80110576001415b900d08ba0a9a001c0110146001c00c835b00060ba400589b902e60efc00c8023005a003c1e0874f0eba03b486c91f88007000c00a8084800705d427d80070032003c0088023005a0094048801d04b2005c0b98f990436000c29292ef240a1d4c3a582130ef21b0c00487811dca065460083d306820e7c16381bb0a8a319a00bc175000e0064008800f002e3f948fc40179f4e001a00ac00f004600b40cf8f98800f00548068015000a001c1a3845d069d001e00a8017004200a4003900d08ba0982003c00f004600b401280930e963b940108c01240a00240ba91590ea21dec3a98781049a001c00f8049091a0014011802d001e00948e2854503760b1c00d4029801e008c016802501261d2c772801500424564806805880430014011802d001e009404987511e120e5a00bc015000a005c014801f23a20082014c00f01de403413f4021804600b4007802501261d3c3ae830f0382454200bc015004600b4007802501261d44784877b000a05d40188015002e007c0258023005a003c012817501261d443bd874b1dca1d4c39c8005091a050c04282db0037018c81a4017804600b40078025240a031c049874b1dca45640ba80ef006a011c00780ef005e008c016802501261d2c77287530e7209ec051862f043a0b2c0a1808505b64dc49c6854507be02a2003c00f000e008c016802501261d443bd87530f0209342a6909303763b8433680691bc2063c29483a0802b008c016800f004a00441b780930ea23c241f140118bee004400a8017085a0074067823109424ad406080a3089e07cc8818561039617ac14f8a00802f003c0088015256a024410c83e4802b17dc060800f01220864051800b07ca17dc06080a3001611840364011801e17dc02b809104320edc0608023005a028c7cc87530e9e1ce43ae8461074e002c04f804f01ba27a4042400ba2ba003c00f8005004600b40128091003a004407b874f0e8e1f34005845f084e30949a582f5213e47e439a8201024e04b4094847b0a8a19a423e801504aa02c200ac37100ae00443a58ee50ea61ce4007809101ee03a4011802d009e084c10181ad0a920d341198081028d002e00f800500ae00443a88f090e9e1d74007809101ee1724011802d00160a1c00a8017009e43c404c8125047e034c145808504de18043028259168a088c2978b3b09ea2c84361837b0bda1bd42aa401780221d4478482550ac617b436190510445005600f800500ae00443a58ee5001e024407b800b004600b401282fd05f20054027825524be158c9c990370106021200ac2f905fa003c7658fa10516) (ReplayFast.packedGroup 4 0x28c22880450aae31a427581928007007c01480150002009c03280030056113c00380231f321d3c3ae84391916158423d840700d645440068011181e003a001c01f00420074014800100ca00ec01c8439004200740148015000201ec004802f08f6000c007876b0061000e00080650026001c011806b00060042009c029002a000409587a902be1514009403b803e10e400e803b0f5247d42a2847b06ca001201dc01d000201940148015000e008c056803180224ad4018403988a2008c0b2800308c20042018c45f001500be00e802123ea001c1c28004805300e4005802f003e0094000802b005e007c0128019086600a2017c03100be00e4017842f0092282c4f88585044a460c8e2802d004616442c58b4d13be284c8998069136d00c601d8031003d00ee8a0883d0042007430e8004806300040328025003200ac0118031108100a60328023005100e601d80070056009401c403b80023e6401e8019007500f63a88f0900424c04002403b88be007201cd183003d000e0018bc2806f000c04a40358006026a019c00300a9004e00180128063000c8d2402980064d72012c00300e5008e00180c48043000c19c401d80060cc200dc003065d005e001832c802b000c17b401180060b3a007c003051d002e001824e8013000c0e340078006)) (q (ReplayFast.packedGroup 2 0xd44f5400d8002001c7cc87511e121dec3a7875d0e960194011800b00a200a400a812b004e006c019800f02ca00dc09f83351fca4064177800c8027002400b8398801b06440cb817109ea06740cd831a801300442928019004200a400a8001004e002400392090d920012004c00100520054086800f002e) (q (ReplayFast.packedGroup 1 0xb40158007184a01ac005915d0021000603280008007007c001801900420004032802900124ad400980232316003482e87c1000a05b41c183870d92) (ReplayFast.packedGroup 0 0x29002a000c0008481004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34101 : (runProg 6 (evenMask 217) (s34101,get4 s34101 0) p34101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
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
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h24 h38 h39 h46 h52 h71 h80 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s34101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,(R Z4843 u8 8),Z989,Z989⟩,⟨Z1755,(R Z6185 u24 24),Z1755,Z1755⟩,⟨(R u39 Z2816 39),(R (R Z7504 u24 24) u104 104),(R u39 Z2816 39),(R u39 Z2816 39)⟩⟩,⟨⟨Z185,Z4076,Z185,Z185⟩,⟨(R Z1196 u85 85),(R Z5092 u14 14),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u46 Z2135 46),Z6536,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2982 121),Z7725,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z507,Z4368,Z507,Z507⟩,⟨(R u91 Z1383 91),(R Z5191 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,(R Z6827 u24 24),Z2392,Z2392⟩,Z3263⟩,⟨⟨(R u71 Z768 71),Z4652,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1533,Z5770,Z1533,Z1533⟩,⟨(R u116 Z2626 116),Z7007,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3495⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1030 116),(R Z4886 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1817 u103 103),(R Z6261 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2867,(R Z7541 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z293,(R Z4148 u14 14),Z293,Z293⟩,⟨Z1244,(R Z5112 u14 14),Z1244,Z1244⟩,⟨(R u108 Z2198 108),Z6591,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7767 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u91 Z557 91),Z4448,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z5443,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2437 46),(R Z6858 u104 104),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3280⟩,⟨⟨(R u65 Z859 65),Z4716,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z5849,Z1549,Z1549⟩,⟨(R u116 Z2685 116),(R Z7207 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1102 21),Z4964,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1890 101),Z6382,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2933 121),(R Z7649 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u71 Z385 71),Z4232,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5137 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),Z6678,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3155,(R (R Z7816 u104 104) u128 128),Z3155,Z3155⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨Z1447,Z5493,Z1447,Z1447⟩,⟨(R u121 Z2532 121),Z6918,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3341⟩,⟨⟨Z914,(R (R Z4754 u8 8) u14 14),Z914,Z914⟩,⟨(R u91 Z1585 91),Z5993,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2732 101),(R Z7257 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4004 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R Z5069 u14 14),Z1140,Z1140⟩,⟨(R u39 (R u37 Z1972 37) 39),(R (R Z6463 u24 24) u104 104),(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R u57 Z2950 57),Z7688,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z475,Z4300,Z475,Z475⟩,⟨Z1353,(R Z5169 u14 14),Z1353,Z1353⟩,⟨(R u108 Z2275 108),Z6762,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z714,Z4584,Z714,Z714⟩,⟨Z1501,Z5714,Z1501,Z1501⟩,⟨(R u116 Z2579 116),(R Z6977 u24 24),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3420⟩,⟨⟨(R u27 Z938 27),(R Z4801 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1643,Z6065,Z1643,Z1643⟩,⟨Z2793,(R Z7345 u104 104),Z2793,Z2793⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3791,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1013 u52 52),(R Z4856 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1762,Z6198,Z1762,Z1762⟩,⟨Z2837,Z7513,Z2837,Z2837⟩⟩,⟨⟨Z190,Z4096,Z190,Z190⟩,⟨Z1231,(R Z5096 u14 14),Z1231,Z1231⟩,⟨Z2152,Z6552,Z2152,Z2152⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7736,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z511,Z4388,Z511,Z511⟩,⟨(R u91 Z1388 91),Z5221,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,Z6834,Z2411,Z2411⟩,Z3268⟩,⟨⟨(R u16 Z784 16),Z4668,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1537,Z5782,Z1537,Z1537⟩,⟨Z2646,(R Z7014 u104 104),Z2646,Z2646⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1034 116),(R Z4898 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1825,Z6285,Z1825,Z1825⟩,⟨(R (R Z2884 u24 24) u52 52),Z7559,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4164 u14 14),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1248,(R Z5116 u14 14),Z1248,Z1248⟩,⟨(R u108 Z2205 108),(R Z6598 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3112 57),(R Z7774 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z570 16),Z4464,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1404 27),Z5457,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u16 Z2445 16),Z6875,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3284⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨Z1553,Z5869,Z1553,Z1553⟩,⟨(R u116 Z2689 116),(R Z7229 u24 24),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z4989,Z1112,Z1112⟩,⟨(R u101 Z1899 101),(R Z6400 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2938 121),(R Z7657 u24 24),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4252,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1324,(R Z5150 u14 14),Z1324,Z1324⟩,⟨(R u108 Z2263 108),Z6715,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u46 Z3172 46)⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z4536,(R (R (R Z643 u5 5) u14 14) u45 45),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨(R u21 Z1461 21),Z5570,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2551,(R Z6947 u24 24),Z2551,Z2551⟩,Z3359⟩,⟨⟨Z922,(R (R Z4758 u8 8) u14 14),Z922,Z922⟩,⟨(R u91 Z1592 91),(R Z6000 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2753,(R Z7264 u128 128),Z2753,Z2753⟩,Z3632⟩⟩,⟨⟨⟨Z161,(R Z4020 u8 8),Z161,Z161⟩,⟨(R Z1144 u85 85),(R Z5073 u14 14),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6482 u24 24),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2954 57),Z7695,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z484 u14 14),Z4316,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1357,(R Z5174 u14 14),Z1357,Z1357⟩,⟨(R u101 Z2320 101),Z6774,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3221⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4600,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1507,Z5735,Z1507,Z1507⟩,⟨(R u116 Z2583 116),Z6983,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3437⟩,⟨⟨(R u27 Z953 27),(R Z4809 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6070 u104 104),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2799,Z7360,Z2799,Z2799⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1019 116),(R Z4862 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1773,Z6214,Z1773,Z1773⟩,⟨(R Z2853 u103 103),(R Z7523 u104 104),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨Z1235,(R Z5101 u14 14),Z1235,Z1235⟩,⟨Z2163,(R Z6569 u104 104),Z2163,Z2163⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7743 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4408,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1392 91),Z5383,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2424,Z6843,Z2424,Z2424⟩,Z3272⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4684,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1541,Z5788,Z1541,Z1541⟩,⟨(R u116 Z2677 116),(R Z7030 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1053 21),(R Z4909 u14 14),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1848,Z6358,Z1848,Z1848⟩,⟨(R u116 Z2898 116),(R Z7633 u24 24),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u71 Z334 71),(R Z4180 u14 14),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1252,(R Z5129 u14 14),Z1252,Z1252⟩,⟨(R u108 Z2251 108),(R Z6611 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3136 121),(R Z7790 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z593,Z4480,Z593,Z593⟩,⟨(R u91 Z1424 91),Z5463,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2455 16),(R Z6883 u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3319⟩,⟨⟨Z896,(R Z4739 u8 8),Z896,Z896⟩,⟨(R u27 Z1560 27),(R Z5923 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2693 116),(R Z7236 u24 24),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3891,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1132,Z5022,Z1132,Z1132⟩,⟨(R u101 Z1938 101),(R Z6453 u24 24),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2942 121),(R (R Z7664 u24 24) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4268,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1344,(R Z5156 u14 14),Z1344,Z1344⟩,⟨(R u108 Z2267 108),Z6726,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3180⟩,⟨⟨(R Z665 u69 69),Z4552,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1476,Z5616,Z1476,Z1476⟩,⟨(R Z2563 u52 52),(R Z6951 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3376⟩,⟨⟨Z929,(R (R Z4762 u8 8) u14 14),Z929,Z929⟩,⟨Z1603,Z6034,Z1603,Z1603⟩,⟨Z2771,(R (R Z7271 u104 104) u128 128),Z2771,Z2771⟩,Z3639⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4040 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1173 u7 7) u24 24),(R Z5079 u14 14),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u121 Z2100 121),Z6498,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2974 121),Z7702,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z492,Z4332,Z492,Z492⟩,⟨(R u27 Z1367 27),(R Z5181 u14 14),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z6796,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3251⟩,⟨⟨(R u16 Z725 16),Z4616,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1518,Z5747,Z1518,Z1518⟩,⟨Z2592,(R Z6993 u104 104),Z2592,Z2592⟩,Z3446⟩,⟨⟨(R u91 Z970 91),(R Z4828 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6090,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2803,Z7368,Z2803,Z2803⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,(R Z4867 u8 8),Z1026,Z1026⟩,⟨(R Z1812 u103 103),(R Z6246 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2858 u103 103),Z7534,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R Z4132 u14 14),(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨Z1239,(R Z5107 u14 14),Z1239,Z1239⟩,⟨(R Z2193 u44 44),Z6582,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7760,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z546 91),Z4428,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),Z5431,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2432 u103 103),Z6851,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3276⟩,⟨⟨Z830,Z4700,Z830,Z830⟩,⟨Z1545,Z5829,Z1545,Z1545⟩,⟨(R u116 Z2681 116),Z7179,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z4954,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6369 u104 104),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2927 57),(R Z7641 u24 24),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z4212,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5133 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),(R Z6622 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3143 121),(R Z7809 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4504,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1428 91),Z5487,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2497 57),Z6908,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3326⟩,⟨⟨Z906,(R Z4749 u8 8),Z906,Z906⟩,⟨(R u27 Z1570 27),(R Z5981 u24 24),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2697 116),(R Z7249 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3988 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,(R Z5059 u14 14),Z1136,Z1136⟩,⟨(R u39 (R u37 Z1960 37) 39),(R Z6458 u24 24),(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨Z2946,(R Z7680 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z450 65),Z4284,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1349,(R Z5162 u14 14),Z1349,Z1349⟩,⟨(R u108 Z2271 108),Z6750,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z670 u69 69),Z4568,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1496,Z5671,Z1496,Z1496⟩,⟨(R u116 Z2571 116),(R Z6958 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3408⟩,⟨⟨Z933,(R Z4771 u8 8),Z933,Z933⟩,⟨(R u16 Z1622 16),Z6048,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R (R Z2778 u38 38) u53 53),Z7318,(R (R Z2778 u38 38) u53 53),(R (R Z2778 u38 38) u53 53)⟩,Z3696⟩⟩,⟨⟨⟨Z178,Z4060,Z178,Z178⟩,⟨Z1183,(R Z5088 u14 14),Z1183,Z1183⟩,⟨Z2112,(R Z6504 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2978 121),(R Z7709 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z499,Z4352,Z499,Z499⟩,⟨(R u91 Z1379 91),(R Z5187 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),(R Z6819 u24 24),(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,(R Z3258 u128 128)⟩,⟨⟨Z763,Z4636,Z763,Z763⟩,⟨Z1527,Z5751,Z1527,Z1527⟩,⟨(R Z2618 u52 52),(R Z7000 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3470⟩,⟨⟨(R u91 Z979 91),(R Z4836 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,(R Z6098 u128 128),Z1726,Z1726⟩,⟨Z2811,(R Z7375 u104 104),Z2811,Z2811⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z992,(R Z4847 u8 8),Z992,Z992⟩,⟨Z1759,(R Z6186 u24 24),Z1759,Z1759⟩,⟨Z2824,(R Z7507 u24 24),Z2824,Z2824⟩⟩,⟨⟨Z186,Z4080,Z186,Z186⟩,⟨Z1228,(R Z5093 u14 14),Z1228,Z1228⟩,⟨(R Z2141 u44 44),(R Z6538 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2998,(R Z7726 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z508,Z4372,Z508,Z508⟩,⟨(R u91 Z1384 91),(R Z5192 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u39 Z2400 39),Z6829,(R u39 Z2400 39),(R u39 Z2400 39)⟩,Z3265⟩,⟨⟨(R u71 Z770 71),Z4656,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1534,Z5772,Z1534,Z1534⟩,⟨(R u116 Z2627 116),(R Z7008 u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3508⟩⟩,⟨⟨⟨Z35,Z3833,Z35,Z35⟩,⟨(R u116 Z1031 116),(R Z4887 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1818,(R Z6262 u104 104),Z1818,Z1818⟩,⟨Z2873,(R Z7543 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R Z294 u69 69),(R Z4152 u14 14),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1245,(R Z5113 u14 14),Z1245,Z1245⟩,⟨(R u108 Z2200 108),Z6592,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7768 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u91 Z558 91),Z4452,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5447,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 Z2438 46),(R Z6860 u104 104),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3281⟩,⟨⟨(R u65 Z866 65),Z4720,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,Z5850,Z1550,Z1550⟩,⟨(R u116 Z2686 116),Z7212,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1103 21),Z4965,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1891 101),Z6390,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2934 121),(R Z7650 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z391,Z4240,Z391,Z391⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5141 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2260 108),Z6681,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3158,(R (R Z7817 u104 104) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4524,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u21 Z1449 21),Z5503,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2537,Z6923,Z2537,Z2537⟩,Z3351⟩,⟨⟨Z918,(R (R Z4755 u8 8) u14 14),Z918,Z918⟩,⟨(R u91 Z1586 91),Z5994,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2734 101),Z7260,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4008 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R Z5070 u14 14),Z1141,Z1141⟩,⟨(R u39 Z2016 39),(R (R Z6464 u24 24) u104 104),(R u39 Z2016 39),(R u39 Z2016 39)⟩,⟨(R u57 Z2951 57),(R Z7689 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z480 u14 14),Z4304,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1354,(R Z5170 u14 14),Z1354,Z1354⟩,⟨(R u101 Z2313 101),Z6769,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3211⟩,⟨⟨(R Z718 u80 80),Z4588,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1502,Z5716,Z1502,Z1502⟩,⟨(R u116 Z2580 116),(R Z6979 u24 24),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3427⟩,⟨⟨(R u27 Z941 27),(R Z4803 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1653 u80 80),Z6066,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2794,Z7351,Z2794,Z2794⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3792,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z4857 u8 8),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1763,(R Z6202 u104 104),Z1763,Z1763⟩,⟨Z2839,(R Z7514 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z191,Z4100,Z191,Z191⟩,⟨Z1232,(R Z5098 u14 14),Z1232,Z1232⟩,⟨(R u108 Z2157 108),Z6562,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7738,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4396,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),Z5276,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,Z6837,Z2414,Z2414⟩,Z3269⟩,⟨⟨(R u16 Z787 16),Z4672,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1538,Z5783,Z1538,Z1538⟩,⟨(R u116 Z2674 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1035 116),(R Z4900 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1831,(R Z6353 u24 24),Z1831,Z1831⟩,⟨(R u116 Z2886 116),Z7564,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4168 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1249,(R Z5125 u14 14),Z1249,Z1249⟩,⟨Z2209,(R Z6600 u128 128),Z2209,Z2209⟩,⟨(R u57 Z3118 57),(R (R Z7775 u104 104) u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4468,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1421 91),Z5460,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2449 46),Z6876,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3285⟩,⟨⟨Z885,(R (R Z4733 u8 8) u14 14),Z885,Z885⟩,⟨(R u27 Z1554 27),Z5870,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2690 116),(R (R Z7230 u24 24) u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,Z4995,Z1113,Z1113⟩,⟨(R u101 Z1901 101),(R Z6449 u24 24),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2939 121),(R Z7658 u24 24),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4256,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1329,(R Z5153 u14 14),Z1329,Z1329⟩,⟨(R u108 Z2264 108),Z6720,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3173⟩,⟨⟨Z645,Z4540,Z645,Z645⟩,⟨(R u21 Z1462 21),Z5582,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2558,Z6948,Z2558,Z2558⟩,Z3372⟩,⟨⟨Z924,(R (R Z4759 u8 8) u14 14),Z924,Z924⟩,⟨(R u91 Z1596 91),Z6010,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2764,(R Z7267 u104 104),Z2764,Z2764⟩,Z3633⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4024 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1145 u85 85),(R Z5074 u14 14),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z6489 u24 24) u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2955 57),(R Z7696 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z485 u14 14),Z4320,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1358,(R Z5175 u14 14),Z1358,Z1358⟩,⟨(R u101 Z2322 101),Z6776,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3233⟩,⟨⟨(R Z722 u110 110),Z4604,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1509,Z5736,Z1509,Z1509⟩,⟨Z2584,(R Z6984 u104 104),Z2584,Z2584⟩,Z3441⟩,⟨⟨(R u27 Z954 27),(R Z4811 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6072 u104 104),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2800,(R Z7362 u104 104),Z2800,Z2800⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3814,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1021,(R Z4864 u8 8),Z1021,Z1021⟩,⟨Z1775,(R Z6230 u128 128),Z1775,Z1775⟩,⟨(R Z2855 u103 103),Z7528,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4120,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1236,(R Z5103 u14 14),Z1236,Z1236⟩,⟨(R Z2168 u110 110),(R Z6570 u104 104),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7745 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z534,Z4412,Z534,Z534⟩,⟨(R u91 Z1393 91),Z5399,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,Z6845,Z2427,Z2427⟩,Z3273⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4688,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1542,Z5800,Z1542,Z1542⟩,⟨(R u116 Z2678 116),Z7034,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4911 u14 14),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6362,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7634 u24 24),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4184 u14 14),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1253,(R Z5130 u14 14),Z1253,Z1253⟩,⟨(R u108 Z2252 108),(R Z6612 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3137 121),Z7794,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4488,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1425 91),Z5469,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),Z6903,(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,Z3321⟩,⟨⟨Z898,(R Z4741 u8 8),Z898,Z898⟩,⟨(R u27 Z1564 27),Z5966,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2694 116),Z7239,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3976 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1133,Z5038,Z1133,Z1133⟩,⟨(R u101 Z1941 101),(R Z6454 u24 24),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2943 121),(R (R Z7665 u24 24) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4272,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,(R Z5158 u14 14),Z1345,Z1345⟩,⟨(R u108 Z2268 108),Z6728,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3193⟩,⟨⟨(R Z666 u69 69),Z4556,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1483,Z5618,Z1483,Z1483⟩,⟨(R Z2565 u52 52),Z6954,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3378⟩,⟨⟨Z930,(R (R Z4764 u8 8) u14 14),Z930,Z930⟩,⟨Z1606,Z6036,Z1606,Z1606⟩,⟨(R (R Z2774 u38 38) u53 53),Z7285,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩,Z3641⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4044 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u71 Z1180 71),(R Z5081 u14 14),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u121 Z2102 121),(R Z6501 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2975 121),Z7703,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z495,Z4336,Z495,Z495⟩,⟨(R u27 Z1368 27),(R Z5183 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),Z6797,(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46)⟩,Z3252⟩,⟨⟨(R u16 Z727 16),Z4620,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1524 u14 14),Z5748,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2594,Z6996,Z2594,Z2594⟩,Z3447⟩,⟨⟨(R u91 Z971 91),(R Z4829 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6092,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2804,(R Z7369 u128 128),Z2804,Z2804⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R Z4869 u8 8),Z1027,Z1027⟩,⟨(R Z1813 u103 103),Z6254,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2859,Z7536,Z2859,Z2859⟩⟩,⟨⟨Z284,(R Z4136 u14 14),Z284,Z284⟩,⟨Z1241,(R Z5108 u14 14),Z1241,Z1241⟩,⟨(R Z2194 u44 44),Z6583,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3074 u52 52),Z7761,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u91 Z550 91),Z4432,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),Z5432,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2433 u103 103),Z6853,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3277⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4704,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1546,Z5845,Z1546,Z1546⟩,⟨(R u116 Z2682 116),(R Z7180 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z4955,Z1095,Z1095⟩,⟨(R u108 Z1859 108),(R Z6370 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2929 57),(R Z7643 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4220,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5134 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2256 108),(R Z6623 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3144 121),(R Z7810 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4508,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1429 91),Z5490,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),(R Z6909 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3327⟩,⟨⟨Z908,(R Z4750 u8 8),Z908,Z908⟩,⟨(R u27 Z1571 27),(R Z5982 u24 24),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2698 116),Z7252,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3604⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3992 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1137,(R Z5061 u14 14),Z1137,Z1137⟩,⟨(R u39 (R u37 Z1961 37) 39),(R Z6460 u24 24),(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R u57 Z2947 57),(R (R Z7681 u24 24) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z455,Z4288,Z455,Z455⟩,⟨Z1350,(R Z5163 u14 14),Z1350,Z1350⟩,⟨(R u108 Z2272 108),Z6754,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z702,Z4572,Z702,Z702⟩,⟨(R Z1498 u85 85),Z5703,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2573,(R Z6972 u24 24),Z2573,Z2573⟩,Z3412⟩,⟨⟨Z934,(R Z4787 u8 8),Z934,Z934⟩,⟨(R u16 Z1625 16),(R Z6054 u24 24),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2779 u38 38),(R Z7333 u24 24),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3708⟩⟩,⟨⟨⟨Z179,Z4064,Z179,Z179⟩,⟨(R u71 Z1184 71),(R Z5089 u14 14),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2117,Z6514,Z2117,Z2117⟩,⟨(R u121 Z2979 121),(R Z7710 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z501,Z4356,Z501,Z501⟩,⟨(R u91 Z1380 91),(R Z5188 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R Z6820 u24 24),Z2382,Z2382⟩,(R Z3259 u128 128)⟩,⟨⟨(R u71 Z764 71),Z4640,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1528,Z5752,Z1528,Z1528⟩,⟨(R Z2619 u52 52),(R Z7001 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3472⟩,⟨⟨(R u91 Z980 91),(R Z4837 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1734 u33 33) u38 38),(R Z6100 u128 128),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2813,(R (R Z7376 u104 104) u128 128),Z2813,Z2813⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1010 u24 24),(R Z4852 u8 8),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1760,Z6190,Z1760,Z1760⟩,⟨(R u39 Z2826 39),(R Z7509 u24 24),(R u39 Z2826 39),(R u39 Z2826 39)⟩⟩,⟨⟨Z188,Z4084,Z188,Z188⟩,⟨Z1229,(R Z5094 u14 14),Z1229,Z1229⟩,⟨(R u108 Z2145 108),(R Z6540 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2999,Z7730,Z2999,Z2999⟩⟩,⟨⟨Z509,Z4380,Z509,Z509⟩,⟨(R u91 Z1385 91),Z5214,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,Z6830,Z2401,Z2401⟩,Z3266⟩,⟨⟨(R Z773 u80 80),Z4660,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1535,Z5773,Z1535,Z1535⟩,⟨(R u116 Z2630 116),(R Z7011 u104 104),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z4888 u8 8),Z1032,Z1032⟩,⟨Z1819,Z6273,Z1819,Z1819⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7544 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4156 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1246,(R Z5114 u14 14),Z1246,Z1246⟩,⟨(R u108 Z2201 108),Z6594,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3105,(R Z7771 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z560,Z4456,Z560,Z560⟩,⟨(R u27 Z1402 27),Z5452,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 (R u16 Z2439 16) 46),(R Z6861 u104 104),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,Z3282⟩,⟨⟨(R u65 Z872 65),Z4724,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1551,Z5851,Z1551,Z1551⟩,⟨(R u116 Z2687 116),Z7213,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1104 21),Z4972,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1892 101),Z6393,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2935 121),(R (R Z7652 u24 24) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4244,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5146 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2261 108),Z6682,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u46 Z3161 46),Z7846,(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z4528,(R (R (R Z640 u5 5) u14 14) u45 45),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨(R u21 Z1455 21),Z5505,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2541,(R Z6924 u104 104),Z2541,Z2541⟩,Z3352⟩,⟨⟨Z920,(R (R Z4756 u8 8) u14 14),Z920,Z920⟩,⟨(R u91 Z1590 91),Z5996,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2738 101),Z7262,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3619⟩⟩,⟨⟨⟨Z141,(R Z4012 u8 8),Z141,Z141⟩,⟨(R Z1142 u85 85),(R Z5071 u14 14),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u39 Z2017 39),(R Z6473 u24 24),(R u39 Z2017 39),(R u39 Z2017 39)⟩,⟨(R u57 Z2952 57),Z7692,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z481 u14 14),Z4308,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1355,(R Z5171 u14 14),Z1355,Z1355⟩,⟨(R u101 Z2316 101),Z6770,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3219⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4592,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1504,Z5732,Z1504,Z1504⟩,⟨(R u116 Z2581 116),(R Z6980 u24 24),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3432⟩,⟨⟨(R u27 Z945 27),(R Z4806 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1654 u128 128),Z6067,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2795,Z7353,Z2795,Z2795⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R Z4858 u8 8),Z1016,Z1016⟩,⟨Z1765,(R Z6203 u104 104),Z1765,Z1765⟩,⟨Z2841,Z7519,Z2841,Z2841⟩⟩,⟨⟨Z192,Z4108,Z192,Z192⟩,⟨Z1233,(R Z5099 u14 14),Z1233,Z1233⟩,⟨(R u108 Z2158 108),Z6564,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7739,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4400,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),Z5366,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z6839,Z2418,Z2418⟩,Z3270⟩,⟨⟨(R u16 Z796 16),Z4676,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1539,Z5785,Z1539,Z1539⟩,⟨(R u116 Z2675 116),Z7028,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1036,(R Z4902 u8 8),Z1036,Z1036⟩,⟨(R u108 Z1846 108),(R Z6354 u24 24),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2889,(R Z7565 u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u71 Z331 71),(R Z4172 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1250,(R Z5127 u14 14),Z1250,Z1250⟩,⟨Z2222,(R Z6609 u104 104),Z2222,Z2222⟩,⟨(R (R Z3129 u45 45) u53 53),Z7788,(R (R Z3129 u45 45) u53 53),(R (R Z3129 u45 45) u53 53)⟩⟩,⟨⟨(R u16 Z582 16),Z4472,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1422 91),Z5461,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R u16 Z2450 16) 46),(R Z6877 u128 128),(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,Z3290⟩,⟨⟨Z887,(R Z4737 u8 8),Z887,Z887⟩,⟨(R u27 Z1558 27),Z5871,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2691 116),(R Z7233 u24 24),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3578⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z1114,Z5005,Z1114,Z1114⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z6450 u24 24),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u121 Z2940 121),(R (R Z7659 u24 24) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z429,Z4260,Z429,Z429⟩,⟨Z1330,(R Z5154 u14 14),Z1330,Z1330⟩,⟨(R u108 Z2265 108),Z6722,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u46 Z3174 46)⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨(R u21 Z1467 21),Z5601,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2560,Z6949,Z2560,Z2560⟩,Z3373⟩,⟨⟨Z926,(R (R Z4760 u8 8) u14 14),Z926,Z926⟩,⟨(R u91 Z1597 91),Z6012,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2766,(R Z7269 u104 104),Z2766,Z2766⟩,Z3635⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4028 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1146 u85 85),(R Z5076 u14 14),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z6490 u24 24) u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),(R Z7697 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z488,Z4324,Z488,Z488⟩,⟨(R u27 Z1362 27),(R Z5176 u14 14),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2325 u110 110),Z6777,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3234⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4608,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1511,Z5737,Z1511,Z1511⟩,⟨Z2586,Z6987,Z2586,Z2586⟩,Z3443⟩,⟨⟨(R u91 Z964 91),(R Z4826 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6082,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2801,Z7365,Z2801,Z2801⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1022 116),(R Z4865 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1789 u33 33),Z6238,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2856 u103 103),Z7529,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4124 u14 14),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1237,(R Z5105 u14 14),Z1237,Z1237⟩,⟨Z2170,(R Z6571 u104 104),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7746 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4416,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1394,Z5401,Z1394,Z1394⟩,⟨(R Z2429 u103 103),Z6846,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3274⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4692,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1543,Z5812,Z1543,Z1543⟩,⟨(R u116 Z2679 116),(R Z7035 u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),(R Z4914 u14 14),(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨(R u108 Z1853 108),Z6364,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2916 57),(R (R Z7635 u24 24) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),(R Z4188 u14 14),(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨Z1254,(R Z5131 u14 14),Z1254,Z1254⟩,⟨(R u108 Z2253 108),(R Z6618 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3138 121),(R Z7795 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4492,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1426 91),Z5472,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2488,(R Z6905 u24 24),Z2488,Z2488⟩,Z3322⟩,⟨⟨Z901,(R Z4744 u8 8),Z901,Z901⟩,⟨(R u27 Z1565 27),Z5974,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2695 116),(R Z7240 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3980 u8 8) u14 14),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,Z5041,Z1134,Z1134⟩,⟨(R (R Z1957 u104 104) u110 110),(R Z6455 u24 24),(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u121 Z2944 121),(R (R (R Z7666 u24 24) u104 104) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4276,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1347,(R Z5159 u14 14),Z1347,Z1347⟩,⟨(R u108 Z2269 108),Z6729,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3202⟩,⟨⟨(R Z668 u69 69),Z4560,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1494 u85 85),Z5634,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u116 Z2568 116),Z6956,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3380⟩,⟨⟨Z931,(R (R Z4765 u8 8) u14 14),Z931,Z931⟩,⟨(R u16 Z1609 16),Z6040,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R (R Z2776 u38 38) u53 53),Z7310,(R (R Z2776 u38 38) u53 53),(R (R Z2776 u38 38) u53 53)⟩,Z3642⟩⟩,⟨⟨⟨Z172,(R Z4048 u8 8),Z172,Z172⟩,⟨Z1181,(R Z5084 u14 14),Z1181,Z1181⟩,⟨(R u121 Z2106 121),(R Z6502 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2976 121),(R Z7704 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z497,Z4344,Z497,Z497⟩,⟨(R u27 Z1377 27),(R Z5185 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R Z6798 u104 104),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46)⟩,Z3253⟩,⟨⟨(R u16 Z728 16),Z4624,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1525 u14 14),Z5749,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2615 u52 52),Z6998,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3449⟩,⟨⟨(R u91 Z973 91),(R Z4831 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6094,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2805,(R Z7372 u104 104),Z2805,Z2805⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1028 116),(R Z4883 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1814 u103 103),Z6257,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2861,Z7537,Z2861,Z2861⟩⟩,⟨⟨Z287,(R Z4140 u14 14),Z287,Z287⟩,⟨Z1242,(R Z5110 u14 14),Z1242,Z1242⟩,⟨(R Z2195 u44 44),Z6589,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7762 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z4436,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z5436,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2434 u103 103),Z6854,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3278⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4708,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1547,Z5847,Z1547,Z1547⟩,⟨(R u116 Z2683 116),(R Z7203 u24 24),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1100 21),Z4959,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u116 Z1860 116),(R Z6371 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2930 121),(R (R Z7644 u24 24) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u71 Z380 71),Z4224,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5135 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2257 108),(R Z6624 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3149 121),(R (R Z7811 u104 104) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4512,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1430 91),Z5491,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2523 121),Z6914,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3337⟩,⟨⟨Z909,(R (R Z4752 u8 8) u14 14),Z909,Z909⟩,⟨(R u91 Z1580 91),Z5986,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2699 116),Z7254,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3996 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1138,(R Z5065 u14 14),Z1138,Z1138⟩,⟨(R u39 (R u37 Z1969 37) 39),(R (R Z6461 u24 24) u104 104),(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨(R u57 Z2948 57),(R Z7685 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z459,Z4292,Z459,Z459⟩,⟨Z1351,(R Z5165 u14 14),Z1351,Z1351⟩,⟨(R u108 Z2273 108),Z6755,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z703,Z4576,Z703,Z703⟩,⟨(R Z1499 u85 85),Z5710,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2577,(R Z6973 u24 24),Z2577,Z2577⟩,Z3415⟩,⟨⟨Z935,(R Z4789 u8 8),Z935,Z935⟩,⟨(R Z1628 u24 24),Z6062,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2790,(R Z7334 u24 24),Z2790,Z2790⟩,Z3713⟩⟩,⟨⟨⟨Z182,Z4068,Z182,Z182⟩,⟨(R u71 Z1193 71),(R Z5090 u14 14),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u46 Z2122 46),Z6525,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2980 121),(R (R Z7711 u104 104) u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z504,Z4360,Z504,Z504⟩,⟨(R u91 Z1381 91),(R Z5189 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,(R (R Z6821 u24 24) u104 104),Z2388,Z2388⟩,(R Z3260 u128 128)⟩,⟨⟨(R u71 Z765 71),Z4644,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1529,Z5760,Z1529,Z1529⟩,⟨(R u116 Z2621 116),Z7004,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3475⟩,⟨⟨(R u91 Z982 91),(R Z4838 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6178,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u39 Z2814 39),(R Z7502 u24 24),(R u39 Z2814 39),(R u39 Z2814 39)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1011 u24 24) u52 52),(R Z4855 u8 8),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1761,Z6194,Z1761,Z1761⟩,⟨Z2834,Z7512,Z2834,Z2834⟩⟩,⟨⟨Z189,Z4088,Z189,Z189⟩,⟨Z1230,(R Z5095 u14 14),Z1230,Z1230⟩,⟨(R u108 Z2147 108),Z6550,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7733 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z510,Z4384,Z510,Z510⟩,⟨(R u91 Z1387 91),Z5215,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2405 u45 45),(R Z6831 u104 104),(R Z2405 u45 45),(R Z2405 u45 45)⟩,Z3267⟩,⟨⟨(R u16 Z783 16),Z4664,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1536,Z5778,Z1536,Z1536⟩,⟨Z2639,(R Z7013 u104 104),Z2639,Z2639⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1033 116),(R Z4890 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1822,Z6276,Z1822,Z1822⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z7545 u104 104) u128 128),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4160 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1247,(R Z5115 u14 14),Z1247,Z1247⟩,⟨(R u108 Z2203 108),Z6596,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3106 57),(R Z7773 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z565,Z4460,Z565,Z565⟩,⟨(R u27 Z1403 27),Z5454,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u16 Z2444 16),(R (R Z6862 u104 104) u128 128),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3283⟩,⟨⟨(R Z878 u85 85),Z4728,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1552,Z5852,Z1552,Z1552⟩,⟨(R u116 Z2688 116),(R Z7228 u24 24),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1105 21),Z4979,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1898 101),Z6394,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2936 121),(R Z7655 u24 24),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,Z4248,Z406,Z406⟩,⟨Z1307,(R Z5148 u14 14),Z1307,Z1307⟩,⟨(R u108 Z2262 108),(R Z6706 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u46 Z3168 46),(R Z7848 u128 128),(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z4532,(R (R (R Z642 u5 5) u14 14) u45 45),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨(R u21 Z1456 21),Z5550,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2547,Z6927,Z2547,Z2547⟩,Z3353⟩,⟨⟨Z921,(R (R Z4757 u8 8) u14 14),Z921,Z921⟩,⟨(R u91 Z1591 91),(R Z5998 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),Z7263,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3620⟩⟩,⟨⟨⟨Z151,(R Z4016 u8 8),Z151,Z151⟩,⟨(R Z1143 u85 85),(R Z5072 u14 14),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2028,(R Z6474 u24 24),Z2028,Z2028⟩,⟨(R u57 Z2953 57),Z7694,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z482 u14 14),Z4312,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1356,(R Z5172 u14 14),Z1356,Z1356⟩,⟨(R u101 Z2317 101),(R Z6771 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3220⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4596,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1505,Z5734,Z1505,Z1505⟩,⟨(R u116 Z2582 116),Z6982,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3433⟩,⟨⟨(R u27 Z947 27),(R Z4807 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6068,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2797,(R Z7354 u104 104),Z2797,Z2797⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z4861 u8 8),Z1018,Z1018⟩,⟨(R u39 Z1770 39),(R Z6204 u104 104),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2850,Z7522,Z2850,Z2850⟩⟩,⟨⟨Z193,Z4112,Z193,Z193⟩,⟨Z1234,(R Z5100 u14 14),Z1234,Z1234⟩,⟨(R u108 Z2159 108),(R Z6566 u128 128),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7740 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4404,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1391 91),Z5381,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2420,(R Z6840 u104 104),Z2420,Z2420⟩,Z3271⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4680,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1540,Z5787,Z1540,Z1540⟩,⟨(R u116 Z2676 116),Z7029,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1044 21),(R Z4906 u14 14),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 Z1847 116),Z6357,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2892 116),(R Z7566 u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4176 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1251,(R Z5128 u14 14),Z1251,Z1251⟩,⟨(R u108 Z2250 108),(R Z6610 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3132 121),Z7789,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4476,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1423 91),Z5462,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R u16 Z2451 16) 46),Z6881,(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,Z3317⟩,⟨⟨Z894,(R Z4738 u8 8),Z894,Z894⟩,⟨(R u27 Z1559 27),Z5872,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2692 116),(R Z7235 u24 24),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3888,Z88,Z88⟩,⟨Z1115,Z5020,Z1115,Z1115⟩,⟨(R u101 Z1937 101),(R Z6452 u24 24),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2941 121),(R (R Z7662 u24 24) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4264,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,(R Z5155 u14 14),Z1331,Z1331⟩,⟨(R u108 Z2266 108),(R Z6723 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u46 Z3178 46)⟩,⟨⟨Z648,Z4548,Z648,Z648⟩,⟨Z1470,Z5606,Z1470,Z1470⟩,⟨(R Z2562 u52 52),Z6950,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3375⟩,⟨⟨Z927,(R (R Z4761 u8 8) u14 14),Z927,Z927⟩,⟨(R u91 Z1598 91),Z6022,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2768,(R Z7270 u104 104),Z2768,Z2768⟩,Z3637⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4036 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,(R Z5078 u14 14),Z1148,Z1148⟩,⟨(R u121 Z2096 121),Z6494,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2973 121),Z7700,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z491,Z4328,Z491,Z491⟩,⟨(R u27 Z1364 27),(R Z5177 u14 14),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 Z2341 46),(R Z6794 u24 24),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3237⟩,⟨⟨Z724,Z4612,Z724,Z724⟩,⟨Z1513,Z5741,Z1513,Z1513⟩,⟨Z2587,Z6992,Z2587,Z2587⟩,Z3445⟩,⟨⟨(R u91 Z967 91),(R Z4827 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6084,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2802,Z7367,Z2802,Z2802⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1025 116),(R Z4866 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1811,(R Z6245 u24 24),Z1811,Z1811⟩,⟨(R Z2857 u103 103),(R Z7531 u104 104),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R Z4128 u14 14),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1238,(R Z5106 u14 14),Z1238,Z1238⟩,⟨Z2188,(R Z6572 u104 104),Z2188,Z2188⟩,⟨Z3052,(R (R Z7747 u104 104) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z544 91),Z4420,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),Z5402,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2430 u103 103),(R Z6848 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3275⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4696,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1544,Z5821,Z1544,Z1544⟩,⟨(R u116 Z2680 116),(R Z7036 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z4953,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R u116 Z1854 116),Z6366,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2918 57),(R Z7638 u24 24),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z4192,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5132 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2254 108),(R Z6621 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3142 121),(R Z7796 u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z605,Z4500,Z605,Z605⟩,⟨(R u91 Z1427 91),Z5481,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),Z6907,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3323⟩,⟨⟨Z904,(R Z4747 u8 8),Z904,Z904⟩,⟨(R u27 Z1566 27),Z5976,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2696 116),Z7248,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3984 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,(R Z5058 u14 14),Z1135,Z1135⟩,⟨(R u39 (R u37 Z1959 37) 39),(R Z6456 u24 24),(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u121 Z2945 121),(R Z7679 u24 24),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4280,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R Z5161 u14 14),Z1348,Z1348⟩,⟨(R u108 Z2270 108),(R Z6730 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4564,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1495 u85 85),Z5656,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u116 Z2570 116),Z6957,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3403⟩,⟨⟨Z932,(R (R Z4766 u8 8) u14 14),Z932,Z932⟩,⟨(R u16 Z1616 16),Z6046,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R (R Z2777 u38 38) u53 53),(R Z7312 u104 104),(R (R Z2777 u38 38) u53 53),(R (R Z2777 u38 38) u53 53)⟩,Z3690⟩⟩,⟨⟨⟨Z176,(R Z4052 u14 14),Z176,Z176⟩,⟨(R u71 Z1182 71),(R Z5086 u14 14),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2109 121),(R Z6503 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2977 121),(R Z7707 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z498,Z4348,Z498,Z498⟩,⟨(R u91 Z1378 91),(R Z5186 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),Z6803,(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46)⟩,Z3257⟩,⟨⟨(R u71 Z761 71),Z4628,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R Z1526 u14 14),Z5750,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2616 u52 52),Z6999,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3469⟩,⟨⟨(R u91 Z977 91),(R Z4835 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z6096,Z1712,Z1712⟩,⟨Z2806,(R Z7374 u104 104),Z2806,Z2806⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1029,(R Z4885 u8 8),Z1029,Z1029⟩,⟨Z1815,Z6258,Z1815,Z1815⟩,⟨Z2862,(R Z7538 u128 128),Z2862,Z2862⟩⟩,⟨⟨Z289,(R Z4144 u14 14),Z289,Z289⟩,⟨Z1243,(R Z5111 u14 14),Z1243,Z1243⟩,⟨(R u108 Z2197 108),Z6590,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7766,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z555 91),Z4444,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z5441,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,(R Z6855 u128 128),Z2435,Z2435⟩,Z3279⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4712,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1548,Z5848,Z1548,Z1548⟩,⟨(R u116 Z2684 116),Z7205,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3871,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1101 21),Z4960,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6372 u104 104),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2931 121),(R Z7647 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u71 Z382 71),Z4228,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5136 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2258 108),(R (R Z6626 u104 104) u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3150 121),(R Z7815 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4516,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1446,Z5492,Z1446,Z1446⟩,⟨(R u121 Z2529 121),(R Z6916 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3339⟩,⟨⟨Z910,(R (R Z4753 u8 8) u14 14),Z910,Z910⟩,⟨(R u91 Z1584 91),Z5990,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2729 101),Z7255,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4000 u8 8),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1139,(R Z5066 u14 14),Z1139,Z1139⟩,⟨(R u39 (R u37 Z1970 37) 39),(R (R Z6462 u24 24) u104 104),(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨(R u57 Z2949 57),(R (R Z7687 u24 24) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z469,Z4296,Z469,Z469⟩,⟨Z1352,(R Z5168 u14 14),Z1352,Z1352⟩,⟨(R u108 Z2274 108),(R Z6756 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z705,Z4580,Z705,Z705⟩,⟨Z1500,Z5713,Z1500,Z1500⟩,⟨(R u116 Z2578 116),(R (R Z6974 u24 24) u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3417⟩,⟨⟨Z936,(R Z4795 u8 8),Z936,Z936⟩,⟨Z1634,Z6064,Z1634,Z1634⟩,⟨Z2792,(R (R Z7335 u24 24) u104 104),Z2792,Z2792⟩,Z3716⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,⟨(R u71 Z1194 71),(R Z5091 u14 14),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u46 Z2134 46),Z6534,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2981 121),Z7724,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z506,Z4364,Z506,Z506⟩,⟨(R u91 Z1382 91),(R Z5190 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,(R Z6824 u24 24),Z2389,Z2389⟩,(R Z3262 u128 128)⟩,⟨⟨Z766,Z4648,Z766,Z766⟩,⟨Z1530,Z5767,Z1530,Z1530⟩,⟨(R u116 Z2623 116),Z7006,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3491⟩,⟨⟨Z985,(R Z4842 u8 8),Z985,Z985⟩,⟨(R (R Z1737 u33 33) u38 38),Z6180,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2815,(R Z7503 u24 24),Z2815,Z2815⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34101 ok34101)
