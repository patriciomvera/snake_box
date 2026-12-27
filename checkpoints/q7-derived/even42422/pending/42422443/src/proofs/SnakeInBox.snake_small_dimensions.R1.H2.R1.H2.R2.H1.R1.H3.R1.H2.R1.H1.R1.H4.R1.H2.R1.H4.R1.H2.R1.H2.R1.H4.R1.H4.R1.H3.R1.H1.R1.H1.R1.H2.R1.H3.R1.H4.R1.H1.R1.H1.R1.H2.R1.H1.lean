import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s26314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927927625547800) (lf 57349) (lf 57349)) (node (lf 4362461225) (lf 16107266144) (lf 4362461225) (lf 4362461225)) (node (lf 14832804051) (lf 1144050656337707128) (lf 14832804051) (lf 14832804051)) (node (lf 16980599019) (lf 936833394284298266) (lf 16980599019) (lf 16980599019))) (node (node (lf 1155211) (lf 1144001176099864606) (lf 1155211) (lf 1155211)) (node (lf 16711622809) (lf 131952939302936) (lf 16711622809) (lf 16711622809)) (node (lf 995415378645057692) (lf 1144052857240010876) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 70926889590849) (lf 7231817309306648477710) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1261038683667218440) (lf 954870335063883822) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12819325103) (lf 9297996768450533867548) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 13289021510) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178801) (lf 8117504222524730900500) (lf 3178801) (lf 3178801))) (node (node (lf 12953313437) (lf 1026926277485690944) (lf 12953313437) (lf 12953313437)) (node (lf 1695939) (lf 9371729708147047514152) (lf 1695939) (lf 1695939)) (node (lf 132507124990160) (lf 936823494652755976) (lf 132507124990160) (lf 132507124990160)) (node (lf 3514795) (lf 122059750096976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 107213927710748) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337380) (lf 1135032459752079460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038163) (lf 9150620984139798331438) (lf 14967038163) (lf 14967038163)) (node (lf 114852565098911132447113276) (lf 12617613372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1712271) (lf 963877533915988008) (lf 1712271) (lf 1712271)) (node (lf 33539064504349) (lf 963853889584152600) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424395685918) (lf 666607519627640840) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9482770506747171700928) (lf 120955809267726) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8043492070650799079562) (lf 864790093830291508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231151800) (lf 9150341752166807830558) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 990899676335603763) (lf 7449976939) (lf 7449976939)) (node (lf 3522871) (lf 8191291202118238208026) (lf 3522871) (lf 3522871))) (node (node (lf 10773348921001831055364) (lf 13422911584) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906611405) (lf 109962437853224) (lf 15906611405) (lf 15906611405)) (node (lf 2056419) (lf 8117414143935113560072) (lf 2056419) (lf 2056419)) (node (lf 3359091) (lf 8781541999571487998020) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 107212853477404) (lf 13221568645) (lf 13221568645)) (node (lf 1515671) (lf 1135043454868357240) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 9150620987438333214772) (lf 16711753881) (lf 16711753881)) (node (lf 139104127525053) (lf 999906878811783236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 46731190542357) (lf 98967590363188) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100906021021) (lf 774711505353768988) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337444088905808) (lf 108863664783430) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3293449) (lf 8191246159524894654478) (lf 3293449) (lf 3293449))) (node (node (lf 14832345243) (lf 1135006071473012788) (lf 14832345243) (lf 14832345243)) (node (lf 8412670170696942895236) (lf 8486340030305348829214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823917) (lf 882782501905924104) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260741) (lf 999906875724562468) (lf 3260741) (lf 3260741))) (node (node (lf 8486285992611741450374) (lf 116557561462868) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730831) (lf 1080989266169593896) (lf 16040730831) (lf 16040730831)) (node (lf 7852433461) (lf 9445723832432693313544) (lf 7852433461) (lf 7852433461)) (node (lf 3539325) (lf 8781641085360360095824) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208351879) (lf 107213927727134) (lf 11208351879) (lf 11208351879)) (node (lf 8120639541) (lf 6198817661073102192664) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 131954281021504) (lf 16846151899) (lf 16846151899)) (node (lf 141304358756543) (lf 1071977666989375580) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 7822230220957885309060) (lf 16107536523) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9298023808193998979228) (lf 1135001674567352348) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162274341) (lf 693635714461679636) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195163) (lf 999880487445233684) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 131953878720570) (lf 1302559) (lf 1302559)) (node (lf 114912455614601) (lf 9298275992726942973982) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584176538181550126) (lf 5682263782215928414216) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3342673) (lf 122058407919676) (lf 3342673) (lf 3342673))) (node (node (lf 12617883788) (lf 1026938372113596502) (lf 12617883788) (lf 12617883788)) (node (lf 16174948553) (lf 131953878990906) (lf 16174948553) (lf 16174948553)) (node (lf 2089207) (lf 1152999579328708622) (lf 2089207) (lf 2089207)) (lf 94568201674776)))) (node (node (node (node (lf 286727) (lf 131954482806808) (lf 286727) (lf 286727)) (node (lf 1466419) (lf 138546787385355) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 837765194645454894) (lf 16443482325) (lf 16443482325)) (node (lf 17114816731) (lf 1071941383105658906) (lf 17114816731) (lf 17114816731))) (node (node (lf 11611119757) (lf 783718703467708456) (lf 11611119757) (lf 11611119757)) (node (lf 138001528627387) (lf 8486313005409049673752) (lf 138001528627387) (lf 138001528627387)) (node (lf 1135028616360984732) (lf 1117019159478976608) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 14167680482238421270592) (lf 882783596853886990) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 10268876937) (lf 1026916381881040942) (lf 10268876937) (lf 10268876937)) (node (lf 17114325167) (lf 1035913683048071196) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 14764703795) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309873) (lf 882790193923653658) (lf 3309873) (lf 3309873))) (node (node (lf 1286297) (lf 131954281373760) (lf 1286297) (lf 1286297)) (node (lf 1794243) (lf 1080962877890134056) (lf 1794243) (lf 1794243)) (node (lf 1007733) (lf 1071931485487136776) (lf 1007733) (lf 1007733)) (node (lf 3539307) (lf 129757136912476) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597587) (lf 878297595318222876) (lf 1597587) (lf 1597587)) (node (lf 846777897163571348) (lf 131956831969382) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430036119) (lf 7822257255745224917044) (lf 14430036119) (lf 14430036119)) (node (lf 139105067180253) (lf 14765097052) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1712265) (lf 1026927928699289640) (lf 1712265) (lf 1712265)) (node (lf 68723839311925) (lf 1080989265095852056) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 9127780360) (lf 140202699579551) (lf 140202699579551)) (node (lf 1157563659344281792) (lf 140747018862606) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1286173) (lf 954870335466537012) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 7895990176750040891422) (lf 1630403) (lf 1630403)) (node (lf 15906726115) (lf 1071964470836232243) (lf 15906726115) (lf 15906726115)) (node (lf 3506491) (lf 13153894436) (lf 3506491) (lf 3506491))) (node (node (lf 3154452519) (lf 126457260105830) (lf 3154452519) (lf 3154452519)) (node (lf 5436465223) (lf 1117002670025932840) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 8117450172732132589576) (lf 1859763) (lf 1859763)) (node (lf 3375481) (lf 8191345268403510935620) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 1035935127148740636) (lf 1105927) (lf 1105927)) (node (lf 1466519) (lf 1144052853146370172) (lf 1466519) (lf 1466519)) (node (lf 136353804779672) (lf 1117002671233892410) (lf 136353804779672) (lf 136353804779672)) (node (lf 9445872513899808129212) (lf 936857583540109382) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 83418980840616371454885892) (lf 105564660129856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115557073053) (lf 7822176177757792567324) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 120958292688988) (lf 15504023779) (lf 15504023779)) (node (lf 3244303) (lf 8707863079980758712334) (lf 3244303) (lf 3244303))) (node (node (lf 121508719730843) (lf 864793392365174842) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736546106338197510) (lf 1144024267119116318) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590573) (lf 1062926487001071624) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211591) (lf 999907975236206628) (lf 3211591) (lf 3211591))) (node (node (lf 2751766537) (lf 1035944471856726100) (lf 2751766537) (lf 2751766537)) (node (lf 16040845519) (lf 1135039058768003112) (lf 16040845519) (lf 16040845519)) (node (lf 16712114357) (lf 666610819571810318) (lf 16712114357) (lf 16712114357)) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 109961767116830) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825541145) (lf 900806797093486616) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 16107765856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099734106302) (lf 1153043559793819742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5838725143) (lf 138550008963196) (lf 5838725143) (lf 5838725143)) (node (lf 4362592287) (lf 783712103512260636) (lf 4362592287) (lf 4362592287)) (node (lf 134156258156770) (lf 1112496870435356698) (lf 134156258156770) (lf 134156258156770)) (node (lf 3490077) (lf 114359142055956) (lf 3490077) (lf 3490077))) (node (node (lf 52231030431759) (lf 1135009370007896122) (lf 52231030431759) (lf 52231030431759)) (node (lf 13490495625) (lf 954857690277511208) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735759) (lf 7231790284410349322248) (lf 140203907735759) (lf 140203907735759)) (node (lf 3408215) (lf 114362363281476) (lf 3408215) (lf 3408215))) (node (node (lf 129754989961356) (lf 131955757768790) (lf 129754989961356) (lf 129754989961356)) (node (lf 14698586323) (lf 1116998272247857216) (lf 14698586323) (lf 14698586323)) (node (lf 13872528070710259515448) (lf 846758103201841172) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 837753102903230488)))) (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1106053) (lf 1106053)) (node (lf 417811) (lf 139647305891936) (lf 417811) (lf 417811)) (node (lf 16443416725) (lf 1080969475362652206) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 107761535320100) (lf 2072701) (lf 2072701))) (node (node (lf 9961593097067773902854) (lf 878304193193394216) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1126004373065261234) (lf 7896044216647034552344) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701911) (lf 9150621013826612281444) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358969585) (lf 999877188910350350) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1515673) (lf 131953073414190) (lf 1515673) (lf 1515673)) (node (lf 4362575929) (lf 9150620974244193681436) (lf 4362575929) (lf 4362575929)) (node (lf 6913040425) (lf 15973376110) (lf 6913040425) (lf 6913040425)) (node (lf 3424565) (lf 103364428267546) (lf 3424565) (lf 3424565))) (node (node (lf 105563720745112) (lf 1135012668542779456) (lf 105563720745112) (lf 105563720745112)) (node (lf 1925259) (lf 8412553059507934543912) (lf 1925259) (lf 1925259)) (node (lf 111830139851395718072385586) (lf 108860778528776) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3309933) (lf 7305793462074738245692) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1409359877) (lf 878304192388087836) (lf 1409359877) (lf 1409359877)) (node (lf 1098981675319574676) (lf 1135033563021803622) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711868629) (lf 9150422829054728552500) (lf 16711868629) (lf 16711868629)) (node (lf 141304224719069) (lf 17181016192) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 82814444134824463330082835) (lf 131954482937896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115557187765) (lf 6198817663272125448220) (lf 106115557187765) (lf 106115557187765)) (node (lf 1144036915530023070) (lf 98415821291534) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3318163) (lf 9445579720543152078862) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 1026919680415924276) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459221260487139394) (lf 7822230222052832739358) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1941613) (lf 990906279244038224) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 14898937892) (lf 3375425) (lf 3375425))) (node (node (lf 6912532487) (lf 136352864755832) (lf 6912532487) (lf 6912532487)) (node (lf 6375989319) (lf 1080980470076440616) (lf 6375989319) (lf 6375989319)) (node (lf 8121131109) (lf 7674737322161552801800) (lf 8121131109) (lf 8121131109)) (node (lf 3506553) (lf 8707863109667572662340) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1543626759) (lf 1116999920441557020) (lf 1543626759) (lf 1543626759)) (node (lf 1368215) (lf 774704908015468568) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 1035930175722487866) (lf 6241869851) (lf 6241869851)) (node (lf 70927023726687) (lf 1071965572361470022) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 117110136316053) (lf 116561320181844) (lf 117110136316053) (lf 117110136316053)) (node (lf 139100905971885) (lf 1080956280014962716) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772442787) (lf 12013649934) (lf 15772442787) (lf 15772442787)) (node (lf 3195157) (lf 7674539170375017906196) (lf 3195157) (lf 3195157))) (node (node (lf 12684861581) (lf 954865384912748602) (lf 12684861581) (lf 12684861581)) (node (lf 7896134315035445444742) (lf 9298122870339612098590) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298240007368015970476) (lf 639585916293333000) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195211) (lf 1071971067906097188) (lf 3195211) (lf 3195211))) (node (node (lf 3825541129) (lf 1117009265149542484) (lf 3825541129) (lf 3825541129)) (node (lf 1712209) (lf 1035923583350390830) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 846754804666957838) (lf 16443547861) (lf 16443547861)) (lf 3309953))) (node (node (node (lf 1188972292462395396) (lf 86870747512862) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12416622761) (lf 9297870665461944008728) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 131956697792612) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 666610812592488462) (lf 2105473) (lf 2105473))) (node (node (lf 14429642887) (lf 810743599766863918) (lf 14429642887) (lf 14429642887)) (node (lf 8523341883) (lf 810733701276532764) (lf 8523341883) (lf 8523341883)) (node (lf 134156258156740) (lf 2023460) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490079) (lf 130851816718356) (lf 3490079) (lf 3490079))) (node (node (lf 12819095707) (lf 109964048818240) (lf 12819095707) (lf 12819095707)) (node (lf 876623) (lf 1135001675372658728) (lf 876623) (lf 876623)) (node (lf 8855513644349823500462) (lf 84671522357256) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277149) (lf 130855037943876) (lf 3277149) (lf 3277149))) (node (node (lf 4228243471) (lf 1135024763170685014) (lf 4228243471) (lf 4228243471)) (node (lf 8043744303020015894674) (lf 139651399909502) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315284664) (lf 990873291277959188) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 109961364463640)))) (node (node (node (node (lf 1138823) (lf 878288799225069596) (lf 1138823) (lf 1138823)) (node (lf 1466515) (lf 131956697292900) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 1117002670428586030) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926889361469) (lf 122055186694180) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7600842271574514024582) (lf 109964250382376) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1548349) (lf 9297996766251510611992) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 1144050660901109880) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224751809) (lf 103363622961166) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 85232590831888008332066826) (lf 1135002772938129454) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248559295) (lf 6862945487022662680606) (lf 17248559295) (lf 17248559295)) (node (lf 197918938923048) (lf 891820483057057843) (lf 197918938923048) (lf 197918938923048)) (node (lf 3408183) (lf 140747824168986) (lf 3408183) (lf 3408183))) (node (node (lf 55528088969251) (lf 116561655455828) (lf 55528088969251) (lf 55528088969251)) (node (lf 15906513101) (lf 9297996775047603634216) (lf 15906513101) (lf 15906513101)) (node (lf 2007251) (lf 129751499767816) (lf 2007251) (lf 2007251)) (node (lf 3285391) (lf 7674737355146901635140) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 954848892238331932) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123072213014) (lf 138554572365948) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868569) (lf 9298122882434240004148) (lf 16711868569) (lf 16711868569)) (node (lf 141304224522429) (lf 1071960074803331132) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399665309) (lf 7895918118056491204636) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329681) (lf 1146931) (lf 70925010329681) (lf 70925010329681)) (node (lf 3383707) (lf 8707745986390446866446) (lf 3383707) (lf 3383707))) (node (node (lf 1279072875734867988) (lf 131953476067380) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 125908377215173) (lf 9297969747952281223198) (lf 125908377215173) (lf 125908377215173)) (node (lf 200119438647396) (lf 639588122027474952) (lf 200119438647396) (lf 200119438647396)) (node (lf 3547567) (lf 990895278289027108) (lf 3547567) (lf 3547567))) (node (node (lf 15503532199) (lf 139651399639166) (lf 15503532199) (lf 15503532199)) (node (lf 6375989263) (lf 1116985074618466344) (lf 6375989263) (lf 6375989263)) (node (lf 8389566549) (lf 8191291192222633558024) (lf 8389566549) (lf 8389566549)) (node (lf 3375485) (lf 8191291226307494019142) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10134560903) (lf 1144021518205829148) (lf 10134560903) (lf 10134560903)) (node (lf 1515577) (lf 7895909108658213191704) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 9298194943326812946490) (lf 14832853203) (lf 14832853203)) (node (lf 141304358985967) (lf 1062963870664851536) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 7822122132367603810436) (lf 125355869429860) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9298023808194401697964) (lf 837764099160358940) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315693637) (lf 936847138313863182) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 846758097832935444) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 107214866743354) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912455614661) (lf 8486529181489698734110) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291503) (lf 8117206978352254140424) (lf 69826438291503) (lf 69826438291503)) (node (lf 3211601) (lf 1071978764487606308) (lf 3211601) (lf 3211601))) (node (node (lf 11342758024) (lf 1144030862913814612) (lf 11342758024) (lf 11342758024)) (node (lf 184724396580942) (lf 131953476337716) (lf 184724396580942) (lf 184724396580942)) (node (lf 1040503) (lf 990869992743075854) (lf 1040503) (lf 1040503)) (lf 711652313336627224))) (node (node (node (lf 13490266249) (lf 1116979578335592478) (lf 13490266249) (lf 13490266249)) (node (lf 12953526425) (lf 900812294651707416) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 1117019164847833190) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023808609) (lf 7305577264003856629774) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10330428896601853558792) (lf 878307492130979886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575611) (lf 900822190524940316) (lf 12953575611) (lf 12953575611)) (node (lf 7449927751) (lf 135804584968228) (lf 7449927751) (lf 7449927751)) (node (lf 3227941) (lf 7305793440084505690132) (lf 3227941) (lf 3227941))) (node (node (lf 14966579343) (lf 963875882702389312) (lf 14966579343) (lf 14966579343)) (node (lf 1679555) (lf 8412499016312405999656) (lf 1679555) (lf 1679555)) (node (lf 132507192107217) (lf 9127100424) (lf 132507192107217) (lf 132507192107217)) (node (lf 3318163) (lf 122059079008326) (lf 3318163) (lf 3318163))) (node (node (lf 130853629116558) (lf 125353654517856) (lf 130853629116558) (lf 130853629116558)) (node (lf 12544308438262509879364) (lf 136355549380728) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523833435) (lf 84671790874650) (lf 8523833435) (lf 8523833435)) (lf 963877532842246168))))) (node (node (node (node (node (lf 286725) (lf 1035911486507892760) (lf 286725) (lf 286725)) (node (lf 20401471528) (lf 16107724896) (lf 20401471528) (lf 20401471528)) (node (lf 14295916741) (lf 1144052855360962684) (lf 14295916741) (lf 14295916741)) (node (lf 16980599003) (lf 990876589812842522) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171595) (lf 1144021518340046878) (lf 1171595) (lf 1171595)) (node (lf 9150449853405299277976) (lf 6862999526919656341528) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135028616763703452) (lf 1135023662652194900) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889394241) (lf 7305604285601620901902) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1261038683667202056) (lf 963865987097739310) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12819325087) (lf 1144024266984898588) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 16577511494) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 8191345242015231868948) (lf 3211569) (lf 3211569))) (node (node (lf 1302681) (lf 1026927930309902400) (lf 1302681) (lf 1302681)) (node (lf 1794255) (lf 6862999535715749363752) (lf 1794255) (lf 1794255)) (node (lf 1153054011731837136) (lf 990866690986508296) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3539297) (lf 129756331606096) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 783712100156669963) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337364) (lf 1135032463510175844) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134471) (lf 9298194936729743179822) (lf 14430134471) (lf 14430134471)) (node (lf 141304224768237) (lf 13154484292) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1155209) (lf 92368305651752) (lf 1155209) (lf 1155209)) (node (lf 68723570860085) (lf 9298122867041077215256) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 98415417786376) (lf 140202699612375) (lf 140202699612375)) (node (lf 1157564759124410560) (lf 122055320911886) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8043618172539944263818) (lf 878307492533633076) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 565315) (lf 9297915704756752678942) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 990899682174271556) (lf 8255299691) (lf 8255299691)) (node (lf 3359035) (lf 8781587012478017601562) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414891845003001860) (lf 13423370336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14832738445) (lf 1026930677478359080) (lf 14832738445) (lf 14832738445)) (node (lf 2056403) (lf 8781496930589865377800) (lf 2056403) (lf 2056403)) (node (lf 3391859) (lf 9445624786226239815748) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 1026906486276390940) (lf 10000375941) (lf 10000375941)) (node (lf 2023609) (lf 1135043458626453624) (lf 2023609) (lf 2023609)) (node (lf 136353804878024) (lf 9298194940028278063156) (lf 136353804878024) (lf 136353804878024)) (node (lf 9445872513900345131228) (lf 1062957273595084868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29138736029701) (lf 107214464712756) (lf 29138736029701) (lf 29138736029701)) (node (lf 106115557138605) (lf 6641584557038233780252) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 114358605185075) (lf 6913040483) (lf 6913040483)) (node (lf 3326217) (lf 8781541969884674048014) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1135014320561684532) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 9150422816960100646942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091597) (lf 891789701160681480) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293509) (lf 1071964470836232228) (lf 3293509) (lf 3293509))) (node (node (lf 1384489) (lf 116561319559252) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 9298185926231953539112) (lf 14966972615) (lf 14966972615)) (node (lf 16980582645) (lf 8707863076682223829000) (lf 16980582645) (lf 16980582645)) (node (lf 3359103) (lf 8781650092559614853200) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355835527) (lf 783713205909569566) (lf 13355835527) (lf 13355835527)) (node (lf 4362543145) (lf 6420178589958019465240) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 1144046259633373248) (lf 14967070875) (lf 14967070875)) (node (lf 140204578824415) (lf 1153042460282191964) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1237015) (lf 16107724972) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 6641611578635998052380) (lf 1564735) (lf 1564735)) (node (lf 130307497681093) (lf 936847138716516372) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244315) (lf 1071938082556903444) (lf 3244315) (lf 3244315))) (node (node (lf 17044242358287) (lf 131954483085370) (lf 17044242358287) (lf 17044242358287)) (node (lf 13490512009) (lf 783720904437121064) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735787) (lf 666607514057605128) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375445) (lf 129754989428796) (lf 3375445) (lf 3375445))) (node (node (lf 15839232173) (lf 1026938375871692886) (lf 15839232173) (lf 15839232173)) (node (lf 1080978823360118984) (lf 1135009372222488634) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023655) (lf 693635715870965780) (lf 2023655) (lf 2023655)) (lf 783709907374686232)))) (node (node (node (node (lf 548871) (lf 1116976279800709144) (lf 548871) (lf 548871)) (node (lf 434227) (lf 138547794247776) (lf 434227) (lf 434227)) (node (lf 14832803989) (lf 8412553062806469427246) (lf 14832803989) (lf 14832803989)) (node (lf 17114816699) (lf 1153006176398475290) (lf 17114816699) (lf 17114816699))) (node (node (lf 13758734477) (lf 810740301231980584) (lf 13758734477) (lf 13758734477)) (node (lf 138001394393243) (lf 9297969744653746339864) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 136355548954720) (lf 1826911) (lf 1826911)) (node (lf 141304359002361) (lf 891790796242845710) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1253525) (lf 1026927929101942830) (lf 1253525) (lf 1253525)) (node (lf 17114325151) (lf 8486529180390187106332) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 14764925020) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326257) (lf 936833390257405978) (lf 3326257) (lf 3326257))) (node (node (lf 12953297049) (lf 131954483134528) (lf 12953297049) (lf 12953297049)) (node (lf 1925315) (lf 9150395800859894513704) (lf 1925315) (lf 1925315)) (node (lf 958547) (lf 1152996279987765256) (lf 958547) (lf 958547)) (node (lf 3178861) (lf 140752253354076) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1597603) (lf 810733704162213916) (lf 1597603) (lf 1597603)) (node (lf 1098981675520925874) (lf 1117019160754192486) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 122609976631495) (lf 7896044232040197341236) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067180221) (lf 14899314782) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 114358739894408) (lf 1035920282600914984) (lf 114358739894408) (lf 114358739894408)) (node (lf 68723839311901) (lf 9150620972045170425880) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144036915530088654) (lf 1062947927477813256) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162371) (lf 7231970431693979353102) (lf 3162371) (lf 3162371))) (node (node (lf 33537051025429) (lf 963869285632622644) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728707) (lf 783713203023888414) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 1071964475467087940) (lf 16846266603) (lf 16846266603)) (node (lf 3522875) (lf 13288128548) (lf 3522875) (lf 3522875))) (node (node (lf 6912548903) (lf 126457260564582) (lf 6912548903) (lf 6912548903)) (node (lf 6376005711) (lf 1135017068535447592) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 8191237149027105013768) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3408249) (lf 8707854102468317904964) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1006706695) (lf 131951865454620) (lf 1006706695) (lf 1006706695)) (node (lf 1564839) (lf 1144052856904466556) (lf 1564839) (lf 1564839)) (node (lf 136353670561944) (lf 1144024268998164538) (lf 136353670561944) (lf 136353670561944)) (node (lf 9335178535360133824700) (lf 990900779068653638) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117110136283283) (lf 107215270019136) (lf 117110136283283) (lf 117110136283283)) (node (lf 139101174472877) (lf 756690505747988508) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772459235) (lf 130853897338990) (lf 15772459235) (lf 15772459235)) (node (lf 3293455) (lf 8781650056275731136526) (lf 3293455) (lf 3293455))) (node (node (lf 10537312397) (lf 878307492936286266) (lf 10537312397) (lf 10537312397)) (node (lf 98531217821735768159698950) (lf 954849988864278558) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007368016167116) (lf 1071933686255829000) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227975) (lf 1153030364848504868) (lf 3227975) (lf 3227975))) (node (node (lf 335909) (lf 1035944475614822484) (lf 335909) (lf 335909)) (node (lf 14966972559) (lf 1144046258022760488) (lf 14966972559) (lf 14966972559)) (node (lf 16980549861) (lf 693632417336082446) (lf 16980549861) (lf 16980549861)) (lf 3506559))) (node (node (node (lf 1122313) (lf 109964250300446) (lf 1122313) (lf 1122313)) (node (lf 8120639529) (lf 7822131139562495524888) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 138551887888480) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 1071986463082397804) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429659287) (lf 138551552737404) (lf 14429659287) (lf 14429659287)) (node (lf 8523358271) (lf 8486285986010308657180) (lf 8523358271) (lf 8523358271)) (node (lf 129757741859012) (lf 417828) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359007) (lf 120956211920916) (lf 3359007) (lf 3359007))) (node (node (lf 10551816850382935736334) (lf 1135014320964337722) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 14027399305) (lf 94569275064360) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735727) (lf 7674512142180183867400) (lf 140203907735727) (lf 140203907735727)) (node (lf 3424599) (lf 120959433146436) (lf 3424599) (lf 3424599))) (node (node (lf 129754989961356) (lf 131955758227542) (lf 129754989961356) (lf 129754989961356)) (node (lf 14698602707) (lf 1135012670757371968) (lf 14698602707) (lf 14698602707)) (node (lf 17249018101) (lf 882786900220870676) (lf 17249018101) (lf 17249018101)) (lf 878304192119652376)))) (node (node (node (node (lf 1138821) (lf 1143997877564981272) (lf 1138821) (lf 1138821)) (node (lf 1482931) (lf 139651063988320) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 1026930677881012270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926889607261) (lf 108861046964260) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 9961593105863866925062) (lf 864783496760524840) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9224227824150620029082) (lf 837753100017549336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001951) (lf 1135039062794535012) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358969537) (lf 1062927584633061390) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1269787) (lf 131954482987054) (lf 1269787) (lf 1269787)) (node (lf 8657575997) (lf 9298194926834138529820) (lf 8657575997) (lf 8657575997)) (node (lf 8121016361) (lf 882808893070671932) (lf 8121016361) (lf 8121016361)) (node (lf 3506485) (lf 107762474844186) (lf 3506485) (lf 3506485))) (node (node (lf 10699552943005363372067) (lf 1135014321366990912) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8634058124478226382986) (lf 8486340035802906968104) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2023669) (lf 114358336749576) (lf 2023669) (lf 2023669)) (node (lf 3342701) (lf 8117450201319434911804) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2483101701) (lf 878307490923020316) (lf 2483101701) (lf 2483101701)) (node (lf 516153) (lf 1144040762276560998) (lf 516153) (lf 516153)) (node (lf 14430150809) (lf 9297996781644673400884) (lf 14430150809) (lf 14430150809)) (node (lf 141304224719037) (lf 882808890453426236) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10134659219) (lf 1116985075893731368) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187757) (lf 6420178592157042720796) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144036915261587614) (lf 135799216635918) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3416479) (lf 7305793436785970806798) (lf 3416479) (lf 3416479))) (node (node (lf 1279055281468424212) (lf 1026927929504596020) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1459212463387459588) (lf 810734800788160542) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441399517284) (lf 1062963873282097232) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408193) (lf 15838576676) (lf 3408193) (lf 3408193))) (node (node (lf 11342766243) (lf 136352865214584) (lf 11342766243) (lf 11342766243)) (node (lf 7449731143) (lf 9298113868637915480104) (lf 7449731143) (lf 7449731143)) (node (lf 8121131093) (lf 8117459179931387346952) (lf 8121131093) (lf 8121131093)) (node (lf 3539321) (lf 8781650085962545086532) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617368583) (lf 1134992877333479452) (lf 2617368583) (lf 2617368583)) (node (lf 2023591) (lf 6420169582758764707864) (lf 2023591) (lf 2023591)) (node (lf 8255168603) (lf 8486529196882861523002) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711704186634747998) (lf 1153030365654286406) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 117110136348821) (lf 117660831809622) (lf 117110136348821) (lf 117110136348821)) (node (lf 139100905971869) (lf 9150341751067296202780) (lf 139100905971869) (lf 139100905971869)) (node (lf 8634112179769926238370) (lf 882803942785318926) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277077) (lf 8117261028144852451348) (lf 3277077) (lf 3277077))) (node (node (lf 14832345229) (lf 963872584167505978) (lf 14832345229) (lf 14832345229)) (node (lf 8486430125394151096454) (lf 1035914782559698974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298226494919463764140) (lf 78074452492296) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3260747) (lf 1153035862406725668) (lf 3260747) (lf 3260747))) (node (node (lf 335881) (lf 1117009268907638868) (lf 335881) (lf 335881)) (node (lf 184724396580942) (lf 837768498280611892) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443547829) (lf 882783601685987342) (lf 16443547829) (lf 16443547829)) (lf 3342721))) (node (node (node (lf 1188972293469052934) (lf 107212987695134) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12416622745) (lf 774711505085333528) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 1117018065336205412) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023841401) (lf 81373390077966) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 7895918115861830975622) (lf 878300895061114926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 8486313007608072929308) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 107764152565796) (lf 1892455) (lf 1892455)) (node (lf 3457315) (lf 140747421515796) (lf 3457315) (lf 3457315))) (node (node (lf 14966579355) (lf 109964250579008) (lf 14966579355) (lf 14966579355)) (node (lf 876635) (lf 6641611585233067819048) (lf 876635) (lf 876635)) (node (lf 9372026984762365821102) (lf 6936669400828223897608) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3293533) (lf 140750642741316) (lf 3293533) (lf 3293533))) (node (node (lf 7449468943) (lf 1135024766928781398) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 131955758039126) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 999880490532716564) (lf 2056315) (lf 2056315)) (lf 109964250251288)))) (node (node (node (node (lf 1204359) (lf 756690508633669660) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 131956697751652) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 1144024268192858158) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792364093) (lf 129751768203300) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9597722761) (lf 954855489308098600) (lf 9597722761) (lf 9597722761)) (node (lf 35738222026805) (lf 1135017067461705752) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 1144052859924365436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224686273) (lf 107761669537806) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 85232590957988797898440714) (lf 1135014320159031342) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953559225) (lf 756691605259616286) (lf 12953559225) (lf 12953559225)) (node (lf 197920146898984) (lf 891820490371940420) (lf 197920146898984) (lf 197920146898984)) (node (lf 3424567) (lf 8117414153830718210074) (lf 3424567) (lf 3424567))) (node (node (lf 55528894308389) (lf 116561655914580) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738501) (lf 900825489865179176) (lf 14832738501) (lf 14832738501)) (node (lf 2007219) (lf 130851011411976) (lf 2007219) (lf 2007219)) (node (lf 3309935) (lf 8117459212916736180292) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630814725) (lf 954870333855924252) (lf 4630814725) (lf 4630814725)) (node (lf 1515699) (lf 138554572824700) (lf 1515699) (lf 1515699)) (node (lf 16711852233) (lf 131953475715124) (lf 16711852233) (lf 16711852233)) (node (lf 139104664527069) (lf 891820487754694724) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1220629) (lf 1144006673658003496) (lf 1220629) (lf 1220629)) (node (lf 139100906021045) (lf 711654509474201628) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313297) (lf 1466508) (lf 70925010313297) (lf 70925010313297)) (node (lf 3178761) (lf 8781532962685419290638) (lf 3178761) (lf 3178761))) (node (node (lf 10537361557) (lf 131954483036212) (lf 10537361557) (lf 10537361557)) (node (lf 8412670172896167502018) (lf 900822190659158046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507057873125) (lf 693631317556019208) (lf 132507057873125) (lf 132507057873125)) (node (lf 3178821) (lf 1071960072789655588) (lf 3178821) (lf 3178821))) (node (node (lf 15503515811) (lf 139651400097918) (lf 15503515811) (lf 15503515811)) (node (lf 7449731087) (lf 1134999473396383784) (lf 7449731087) (lf 7449731087)) (node (lf 8389566517) (lf 8781587002582412951560) (lf 8389566517) (lf 8389566517)) (node (lf 3391869) (lf 8781587036667273412678) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208302727) (lf 756691608145297438) (lf 11208302727) (lf 11208302727)) (node (lf 4362543157) (lf 702645111196188696) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 9298276008120105762874) (lf 16846135515) (lf 16846135515)) (node (lf 141304358985951) (lf 1071971069919608912) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 7822230220957885309074) (lf 125357413204068) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9298023808194401697948) (lf 864785696924631068) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315693605) (lf 1062947927880466446) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 882786895388770324) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730837) (lf 1026922978950807610) (lf 121508719730837) (lf 121508719730837)) (node (lf 13490512069) (lf 9150611968144450551838) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538450182222) (lf 8190993954647226564616) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3244369) (lf 1153043558988234788) (lf 3244369) (lf 3244369))) (node (node (lf 101166412513416) (lf 1144030866671910996) (lf 101166412513416) (lf 101166412513416)) (node (lf 22549364817) (lf 1135006073687605300) (lf 22549364817) (lf 22549364817)) (node (lf 974951) (lf 999877191997833230) (lf 974951) (lf 974951)) (lf 878288798956634136))) (node (node (node (lf 7379454317793297612932) (lf 1116999920575774750) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711688377) (lf 756688306724732952) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 1144040762612105318) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023808577) (lf 8117234003248553295886) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1261021641035644936) (lf 109962840858670) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953575599) (lf 837755299040804892) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 129749620252708) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 7674728321559367811092) (lf 3260709) (lf 3260709))) (node (node (lf 14966841503) (lf 963877535526600768) (lf 14966841503) (lf 14966841503)) (node (lf 1794253) (lf 8486285992607378423848) (lf 1794253) (lf 1794253)) (node (lf 141303419363537) (lf 846751500763168776) (lf 141303419363537) (lf 141303419363537)) (node (lf 3375457) (lf 129755660517446) (lf 3375457) (lf 3375457))) (node (node (lf 130854635823246) (lf 125357412614240) (lf 130854635823246) (lf 130854635823246)) (node (lf 12544308438262509879316) (lf 138554572636284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523833403) (lf 846761401736724506) (lf 8523833403) (lf 8523833403)) (lf 83572212629528))))) (node (node (node (node (node (lf 90119) (lf 1035935126880305176) (lf 90119) (lf 90119)) (node (lf 20401618990) (lf 136348770959456) (lf 20401618990) (lf 20401618990)) (node (lf 14295916693) (lf 8486313017503677579310) (lf 14295916693) (lf 14295916693)) (node (lf 16980598971) (lf 999883789067599898) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269899) (lf 94569275416616) (lf 1269899) (lf 1269899)) (node (lf 11585104751533025091634) (lf 7896017195049270280216) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1135028616763637916) (lf 131956696973408) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 70926620958785) (lf 9529753614) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 84122774184073) (lf 95666840535086) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325179) (lf 8486466129995403804700) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846534) (lf 13960110160) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244337) (lf 8707854076080038838292) (lf 3244337) (lf 3244337))) (node (node (lf 12953313433) (lf 1035933476740448320) (lf 12953313433) (lf 12953313433)) (node (lf 1925327) (lf 900818892795314216) (lf 1925327) (lf 1925327)) (node (lf 140753663541456) (lf 999873890375467016) (lf 140753663541456) (lf 140753663541456)) (node (lf 3228009) (lf 130855843250256) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597579) (lf 783712106397941788) (lf 1597579) (lf 1597579)) (node (lf 93091568007182266614972436) (lf 1144039659006836836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038151) (lf 1144046258425413678) (lf 14967038151) (lf 14967038151)) (node (lf 141304224768221) (lf 13288702022) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14026907785) (lf 107213658783784) (lf 14026907785) (lf 14026907785)) (node (lf 68723570860061) (lf 1134990677303361560) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245099679) (lf 9127223304) (lf 122610245099679) (lf 122610245099679)) (node (lf 1157564759124345024) (lf 129751902421006) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 8043618171440365453450) (lf 109963243511860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 131952939352094) (lf 581699) (lf 581699)) (node (lf 13355992209000642732130) (lf 1112511166905303108) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3391803) (lf 9445669799132769419290) (lf 3391803) (lf 3391803))) (node (node (lf 10773348927599102173188) (lf 125357748478052) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15906480269) (lf 1035937876733116456) (lf 15906480269) (lf 15906480269)) (node (lf 2056371) (lf 7305793433487435923464) (lf 2056371) (lf 2056371)) (node (lf 3539315) (lf 8117504248913009967172) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221601413) (lf 1026927927893983260) (lf 13221601413) (lf 13221601413)) (node (lf 1564851) (lf 1144050654123114616) (lf 1564851) (lf 1564851)) (node (lf 117661972889752) (lf 9298276004821570879540) (lf 117661972889752) (lf 117661972889752)) (node (lf 9445872513900345131196) (lf 1071964472849842244) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 46732801155093) (lf 102266125246522) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115557138589) (lf 6862945485923151052828) (lf 106115557138589) (lf 106115557138589)) (node (lf 7181492323) (lf 114361222922320) (lf 7181492323) (lf 7181492323)) (node (lf 3162383) (lf 9445624756539425865742) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230805) (lf 1144013270727770164) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 9297996769550045495326) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 936825697434468360) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342661) (lf 1153029265336860708) (lf 3342661) (lf 3342661))) (node (node (lf 22542605918217) (lf 1026937272601968724) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 9150620980841263448104) (lf 16040714439) (lf 16040714439)) (node (lf 16712114405) (lf 8781650052977196253192) (lf 16712114405) (lf 16712114405)) (node (lf 3383707) (lf 8781650099156684619868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 810734803673841694) (lf 13355901063) (lf 13355901063)) (node (lf 4362543129) (lf 6641539518842936737816) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 1144030867007455316) (lf 14698569883) (lf 14698569883)) (node (lf 140203773386943) (lf 1062971567246245982) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080579607) (lf 136350985707640) (lf 2080579607) (lf 2080579607)) (node (lf 4362592315) (lf 6862972507520915324956) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079493) (lf 846761400327438362) (lf 134706081079493) (lf 134706081079493)) (node (lf 3375389) (lf 103364025614356) (lf 3375389) (lf 3375389))) (node (node (lf 52228882915343) (lf 1116994971498381370) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027399365) (lf 810742502201393192) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735783) (lf 81372987424776) (lf 140203907735783) (lf 140203907735783)) (node (lf 3391829) (lf 140750105870396) (lf 3391829) (lf 3391829))) (node (node (lf 15839109260) (lf 1035945571368353878) (lf 15839109260) (lf 15839109260)) (node (lf 5839167571) (lf 105564659777600) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 81373255991316) (lf 2023639) (lf 2023639)) (lf 878297595049787416)))) (node (node (node (node (lf 286739) (lf 1116999920173121560) (lf 286739) (lf 286739)) (node (lf 483379) (lf 138546787385411) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 8486340039101441851438) (lf 16443416773) (lf 16443416773)) (node (lf 16846119099) (lf 1146916) (lf 16846119099) (lf 16846119099))) (node (node (lf 7527046286980775231620) (lf 878300894658461736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 138001528610971) (lf 900822190256504856) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825498701915) (lf 138554572243040) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304359002353) (lf 936826793187639310) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10268876937) (lf 1035923581135798318) (lf 10268876937) (lf 10268876937)) (node (lf 9371810785588751483038) (lf 1080989265364287516) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870067985174806694) (lf 15839158380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375413) (lf 990876586591158298) (lf 3375413) (lf 3375413))) (node (node (lf 1581213) (lf 1116998270033264704) (lf 1581213) (lf 1581213)) (node (lf 1925339) (lf 900822191330246696) (lf 1925339) (lf 1925339)) (node (lf 958515) (lf 103363220307976) (lf 958515) (lf 958515)) (node (lf 3195245) (lf 130856782774366) (lf 3195245) (lf 3195245)))) (node (node (node (lf 7158066364012550996100) (lf 878300893853155356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857885867424759956) (lf 1117019164512288870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 837768493180338228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 15838838892) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1204243) (lf 1035935127954047016) (lf 1204243) (lf 1204243)) (node (lf 68723570810909) (lf 9298194924635115274264) (lf 68723570810909) (lf 68723570810909)) (node (lf 1004422578034032798) (lf 1071955126732570632) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195139) (lf 7305757407988951777294) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069845) (lf 98965375418420) (lf 51129237069845) (lf 51129237069845)) (node (lf 1859779) (lf 6862999530218191224862) (lf 1859779) (lf 1859779)) (node (lf 16040943843) (lf 1112519962998456388) (lf 16040943843) (lf 16040943843)) (node (lf 3326269) (lf 13959299108) (lf 3326269) (lf 3326269))) (node (node (lf 6912532515) (lf 16107765899) (lf 6912532515) (lf 6912532515)) (node (lf 7449747535) (lf 1144024267790204968) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157)) (node (lf 3424633) (lf 8781641078763290329156) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1543577607) (lf 131954482839580) (lf 1543577607) (lf 1543577607)) (node (lf 1564823) (lf 5829873772398985314328) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 8412670162993851039802) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 999907978323411014) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99516339658901) (lf 13423370412) (lf 99516339658901) (lf 99516339658901)) (node (lf 139101174472861) (lf 8412471988117571960860) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772475619) (lf 135805659086958) (lf 15772475619) (lf 15772475619)) (node (lf 3326223) (lf 9445732842930482954254) (lf 3326223) (lf 3326223))) (node (node (lf 12684861589) (lf 109963646165050) (lf 12684861589) (lf 12684861589)) (node (lf 127007083520135) (lf 963857188119035934) (lf 127007083520135) (lf 127007083520135)) (node (lf 9298240007368016167084) (lf 1152998479548645384) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293511) (lf 990906273405468708) (lf 3293511) (lf 3293511))) (node (node (lf 31338833158153) (lf 131955623551060) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040714383) (lf 109962841129006) (lf 16040714383) (lf 16040714383)) (node (lf 16980549845) (lf 78074721107982) (lf 16980549845) (lf 16980549845)) (lf 3539327))) (node (node (node (lf 9740061028098481635332) (lf 954870333990141982) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8120639513) (lf 711652310450946072) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 139651399532640) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445881518900173848766) (lf 1153051256375214188) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14429642899) (lf 139649520590974) (lf 14429642899) (lf 14429642899)) (node (lf 4228341807) (lf 9297942725255005323292) (lf 4228341807) (lf 4228341807)) (node (lf 134155788370116) (lf 1466404) (lf 134155788370116) (lf 134155788370116)) (node (lf 3408159) (lf 122055723565076) (lf 3408159) (lf 3408159))) (node (node (lf 10551960982613777399830) (lf 1144016569262653498) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 936859236700815496) (lf 1026915284315570216) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773452463) (lf 8191020976244990836744) (lf 140203773452463) (lf 140203773452463)) (node (lf 3490135) (lf 122058944790596) (lf 3490135) (lf 3490135))) (node (node (lf 1433647) (lf 1117010364661170262) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1144019870012129344) (lf 14430134419) (lf 14430134419)) (node (lf 16712114361) (lf 891794099475628052) (lf 16712114361) (lf 16712114361)) (lf 864774700667502616)))) (node (node (node (node (lf 1204357) (lf 1144021517937393688) (lf 1204357) (lf 1204357)) (node (lf 1532083) (lf 1035953267949748324) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 1035937877135769646) (lf 1761367) (lf 1761367)) (node (lf 70926889492573) (lf 114358605185060) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 9961593105864873598986) (lf 878307491728326696) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1126003273486450842) (lf 8486340027006813945880) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701855) (lf 9298276031209849946212) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358904001) (lf 1071934784022020110) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 32437673631771) (lf 1116988374428614702) (lf 32437673631771) (lf 32437673631771)) (node (lf 11806492703664705601592) (lf 9298275991627431346204) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8120999977) (lf 1112496872717058108) (lf 8120999977) (lf 8120999977)) (node (lf 3522869) (lf 114359544709146) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 1144019867797536832) (lf 15235080355) (lf 15235080355)) (node (lf 14027432133) (lf 1080966176425066536) (lf 14027432133) (lf 14027432133)) (node (lf 2056437) (lf 120955406614536) (lf 2056437) (lf 2056437)) (node (lf 3162479) (lf 9445615774628938547260) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630585349) (lf 109961632899100) (lf 4630585349) (lf 4630585349)) (node (lf 466967) (lf 136355549110392) (lf 466967) (lf 466967)) (node (lf 16711868617) (lf 1144024268595511348) (lf 16711868617) (lf 16711868617)) (node (lf 141304224653533) (lf 891816089708183612) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10403094675) (lf 1116999921246863400) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 6641539521041959993372) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051153) (lf 12013633572) (lf 53332690051153) (lf 53332690051153)) (node (lf 3514795) (lf 8117450176030667472910) (lf 3514795) (lf 3514795))) (node (node (lf 10478164998020038606868) (lf 1035926879670681652) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1459221259480481796) (lf 8412526032412612132894) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 200118431989860) (lf 1071986465699643500) (lf 200118431989860) (lf 200118431989860)) (node (lf 3440961) (lf 15972810788) (lf 3440961) (lf 3440961))) (node (node (lf 11745435815) (lf 138551888011388) (lf 11745435815) (lf 11745435815)) (node (lf 5302181903) (lf 1035920280117837864) (lf 5302181903) (lf 5302181903)) (node (lf 8121131061) (lf 8191246156226359771144) (lf 8121131061) (lf 8121131061)) (node (lf 3187075) (lf 8781713136357328388164) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 1135014318951071772) (lf 4764852231) (lf 4764852231)) (node (lf 2023575) (lf 6641530511643681980440) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 9150611983537613340730) (lf 6376087579) (lf 6376087579)) (node (lf 115457138711704186634747966) (lf 990906276626792528) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 117110136283269) (lf 11543863392) (lf 117110136283269) (lf 117110136283269)) (node (lf 139100905906333) (lf 9297915703657241051164) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876069) (lf 891811142040076302) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 9445426601454356086804) (lf 3375385) (lf 3375385))) (node (node (lf 14832607389) (lf 963877535123947578) (lf 14832607389) (lf 14832607389)) (node (lf 8486466154191170060422) (lf 1116979577060327454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007367613317292) (lf 6936615357632695353352) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3342667) (lf 1071977664975962148) (lf 3342667) (lf 3342667))) (node (node (lf 101166412513416) (lf 1135023663659057236) (lf 101166412513416) (lf 101166412513416)) (node (lf 184724396580942) (lf 864790096044884020) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443416757) (lf 891790800940744718) (lf 16443416757) (lf 16443416757)) (lf 702645114081869848))) (node (node (node (lf 1188972293469052932) (lf 1026907585788018718) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16711622837) (lf 6641584554839210524696) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 1144039663100477540) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023841377) (lf 6936642382528994508814) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1253401) (lf 837765197531136046) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 9150395794262824747036) (lf 8523341871) (lf 8523341871)) (node (lf 7449927779) (lf 135803645329444) (lf 7449927779) (lf 7449927779)) (node (lf 3178789) (lf 7231970434992514236436) (lf 3178789) (lf 3178789))) (node (node (lf 14966579351) (lf 954868683447631936) (lf 14966579351) (lf 14966579351)) (node (lf 12175328519692063621130) (lf 6862972514117985091624) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372022478413690945710) (lf 7231817306008113594376) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3342685) (lf 114362497499206) (lf 3342685) (lf 3342685))) (node (node (lf 131403384938639) (lf 1144031962425442390) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 16107536480) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523849851) (lf 1071938084570775572) (lf 8523849851) (lf 8523849851)) (lf 954870333587488792)))) (node (node (node (node (lf 1335431) (lf 878294296783290396) (lf 1335431) (lf 1335431)) (node (lf 33538661720085) (lf 1117018061242564708) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 131953073061934) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 114852675792889672658419804) (lf 130851279847460) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1171597) (lf 954870334661230632) (lf 1171597) (lf 1171597)) (node (lf 35738222026781) (lf 1144024266716463128) (lf 35738222026781) (lf 35738222026781)) (node (lf 105784551419033653416149022) (lf 98415687041032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956250817) (lf 108861181181966) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 102815008792731) (lf 1144021519413788718) (lf 102815008792731) (lf 102815008792731)) (node (lf 17248559293) (lf 8412471989217083588638) (lf 17248559293) (lf 17248559293)) (node (lf 197920146882600) (lf 1112497972765573188) (lf 197920146882600) (lf 197920146882600)) (node (lf 3473719) (lf 8191201130125690634266) (lf 3473719) (lf 3473719))) (node (node (lf 10773132748219717271556) (lf 117661167083606) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15906480325) (lf 864783493874843688) (lf 15906480325) (lf 15906480325)) (node (lf 2056439) (lf 140746616209416) (lf 2056439) (lf 2056439)) (node (lf 3342703) (lf 8191246189211708604484) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9463472261) (lf 963877533110681628) (lf 9463472261) (lf 9463472261)) (node (lf 1564857) (lf 139654083993726) (lf 1564857) (lf 1564857)) (node (lf 14295834777) (lf 1135006070466150452) (lf 14295834777) (lf 14295834777)) (node (lf 139104664527037) (lf 936856484028481604) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 46730922074131) (lf 1144021519011135528) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916399599773) (lf 8486213928416270598172) (lf 103916399599773) (lf 103916399599773)) (node (lf 1585337444088922204) (lf 2023564) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3211529) (lf 9445615749340171108366) (lf 3211529) (lf 3211529))) (node (node (lf 10537361549) (lf 1116991672963498036) (lf 10537361549) (lf 10537361549)) (node (lf 7822338331541218279556) (lf 7822257243650597011486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104396091627) (lf 76974941044744) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195205) (lf 936856480001851428) (lf 3195205) (lf 3195205))) (node (node (lf 15503581351) (lf 963886877818667092) (lf 15503581351) (lf 15503581351)) (node (lf 14027448519) (lf 1144006672785342504) (lf 14027448519) (lf 14027448519)) (node (lf 7852564565) (lf 8191345235418162102280) (lf 7852564565) (lf 7852564565)) (node (lf 3416479) (lf 8781650087062056714310) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 878294296917508126) (lf 13355786375) (lf 13355786375)) (node (lf 3825639465) (lf 8486204919017992585240) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 131954818678848) (lf 14832853147) (lf 14832853147)) (node (lf 141304358887647) (lf 1153035863212425296) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7822230218758660702340) (lf 126455381057638) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9298023808194401632412) (lf 94568469757980) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6778560549) (lf 1071955127135223822) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 936830091722522644) (lf 3522841) (lf 3522841))) (node (node (lf 121508719730829) (lf 1035930178205564986) (lf 121508719730829) (lf 121508719730829)) (node (lf 110514274869385) (lf 9150620975343705309214) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 8707502788712033533960) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3260753) (lf 107764756545596) (lf 3260753) (lf 3260753))) (node (node (lf 12349415560) (lf 117657073090646) (lf 12349415560) (lf 12349415560)) (node (lf 16174948559) (lf 864793394579767354) (lf 16174948559) (lf 16174948559)) (node (lf 974935) (lf 1062927586781134862) (lf 974935) (lf 974935)) (lf 756688309610414104))) (node (node (node (lf 122891) (lf 1134993976845107230) (lf 122891) (lf 122891)) (node (lf 12416524441) (lf 8486258962213521129496) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 139654084493438) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023611969) (lf 8191020979543525720078) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1261038683667218452) (lf 109964250431534) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953575583) (lf 8486340029205837201436) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 129754385448996) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8117450179329202356244) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140077751713934) (lf 105562445185088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1925325) (lf 1080959579355201576) (lf 1925325) (lf 1925325)) (node (lf 141303419347153) (lf 882780298319003656) (lf 141303419347153) (lf 141303419347153)) (node (lf 3440993) (lf 130855172161606) (lf 3440993) (lf 3440993))) (node (node (lf 1071961176664227982) (lf 126453166162016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308434414017740820) (lf 139654084264062) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8255266875) (lf 882790198755754010) (lf 8255266875) (lf 8255266875)) (lf 107212585041944))))) (node (node (node (node (node (lf 155655) (lf 131951597019160) (lf 155655) (lf 155655)) (node (lf 20401618984) (lf 136352529055840) (lf 20401618984) (lf 20401618984)) (node (lf 14832804037) (lf 9297969756748374245422) (lf 14832804037) (lf 14832804037)) (node (lf 17114816747) (lf 1062934183850901530) (lf 17114816747) (lf 17114816747))) (node (node (lf 11610988677) (lf 107213927809064) (lf 11610988677) (lf 11610988677)) (node (lf 94905178124558541550665754) (lf 810731502253277208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 1117018059967332448) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 14167680482238421467200) (lf 846754799298052110) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 1253527) (lf 107214061436974) (lf 1253527) (lf 1253527)) (node (lf 12819226783) (lf 9298122869240100470812) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 16577593424) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260721) (lf 10335059994) (lf 3260721) (lf 3260721))) (node (node (lf 1581215) (lf 1035935129564659776) (lf 1581215) (lf 1581215)) (node (lf 1695883) (lf 8486313014205142695976) (lf 1695883) (lf 1695883)) (node (lf 140753663525072) (lf 1062924286098178056) (lf 140753663525072) (lf 140753663525072)) (node (lf 3309929) (lf 140751448047696) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335443) (lf 783712101566103580) (lf 1335443) (lf 1335443)) (node (lf 134702859460757) (lf 1144039662764933220) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038103) (lf 900822192135553076) (lf 14967038103) (lf 14967038103)) (node (lf 141304224768189) (lf 13959790672) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1712269) (lf 1026913083346157608) (lf 1712269) (lf 1712269)) (node (lf 35738221977629) (lf 8486529178191163850776) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579599) (lf 12013600776) (lf 140202699579599) (lf 140202699579599)) (node (lf 1157564758855909568) (lf 130851414065166) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 8043618172539877081226) (lf 109964250480692) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1614019) (lf 6641611579735509680158) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 1062957276212330564) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 12616957988) (lf 3440955) (lf 3440955))) (node (node (lf 1368103) (lf 125357748936804) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 131954818482216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 7674728314962298044424) (lf 1859795) (lf 1859795)) (node (lf 3252619) (lf 8781587035567761784900) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 1035913685531148316) (lf 13221666949) (lf 13221666949)) (node (lf 1466535) (lf 1144050657881211000) (lf 1466535) (lf 1466535)) (node (lf 136353804877976) (lf 1026930678686318650) (lf 136353804877976) (lf 136353804877976)) (node (lf 9445872513900345000124) (lf 1153029266142658628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 46732801187861) (lf 107214867365946) (lf 46732801187861) (lf 46732801187861)) (node (lf 139101174472885) (lf 900812294920142876) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913024035) (lf 114358605504592) (lf 6913024035) (lf 6913024035)) (node (lf 3211535) (lf 8191345238716696985614) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 1144021519816441908) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 109961766764574) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057627309) (lf 999876092217769992) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162439) (lf 990900775847247908) (lf 3162439) (lf 3162439))) (node (node (lf 2751782921) (lf 1026937276360065108) (lf 2751782921) (lf 2751782921)) (node (lf 13893165199) (lf 1117024660258488360) (lf 13893165199) (lf 13893165199)) (node (lf 16712114389) (lf 9445732839631948070920) (lf 16712114389) (lf 16712114389)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 837756401438113822) (lf 13356032135) (lf 13356032135)) (node (lf 8120705081) (lf 6862900447727854010392) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 126457259802720) (lf 16846119067) (lf 16846119067)) (node (lf 9445881521099734106334) (lf 1071978766501003358) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5838675991) (lf 136352529481848) (lf 5838675991) (lf 5838675991)) (node (lf 4362592303) (lf 7895990175650529263644) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260036) (lf 882803943590625306) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440925) (lf 107762072190996) (lf 3440925) (lf 3440925))) (node (node (lf 52228882882575) (lf 1116999922454822970) (lf 52228882882575) (lf 52228882882575)) (node (lf 114912455598217) (lf 109962706878504) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192058031) (lf 6936642379230459625480) (lf 132507192058031) (lf 132507192058031)) (node (lf 3359063) (lf 108864805060676) (lf 3359063) (lf 3359063))) (node (node (lf 129754989961356) (lf 1035945575126450262) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430150867) (lf 131954281644096) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 9933258772) (lf 2039929) (lf 2039929)) (lf 878300893584719896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134990678310223896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 138551552344160) (lf 417827) (lf 417827)) (node (lf 14295802005) (lf 9150422825756193669166) (lf 14295802005) (lf 14295802005)) (node (lf 9372081034554964132026) (lf 103363488743460) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1171471) (lf 837761898996252712) (lf 1171471) (lf 1171471)) (node (lf 855787295844221082) (lf 7822257240352062128152) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034719) (lf 139654083887200) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304359002305) (lf 990869989521391630) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1253513) (lf 1035935128356700206) (lf 1253513) (lf 1253513)) (node (lf 1581121) (lf 9150611967044938924060) (lf 1581121) (lf 1581121)) (node (lf 8121016421) (lf 15972810803) (lf 8121016421) (lf 8121016421)) (node (lf 3391797) (lf 1071941381091786778) (lf 3391797) (lf 3391797))) (node (node (lf 1581209) (lf 1116999922857476160) (lf 1581209) (lf 1581209)) (node (lf 1794187) (lf 837761896110571560) (lf 1794187) (lf 1794187)) (node (lf 1007699) (lf 107761266884616) (lf 1007699) (lf 1007699)) (node (lf 3244397) (lf 140753461313646) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1089541) (lf 837755301926486044) (lf 1089541) (lf 1089541)) (node (lf 1098979476296319124) (lf 1135033559263707238) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430150857) (lf 8486340042399976734772) (lf 14430150857) (lf 14430150857)) (node (lf 141304224719085) (lf 15973056622) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1812111379) (lf 131952670761000) (lf 1812111379) (lf 1812111379)) (node (lf 11658900736126696718364) (lf 9298275989428408090648) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1144036915530088606) (lf 1112519958971924488) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227907) (lf 8117414147233648443406) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569883) (lf 107214464090164) (lf 51131384569883) (lf 51131384569883)) (node (lf 1613893) (lf 900818892124225566) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 936857586157355078) (lf 16846282987) (lf 16846282987)) (node (lf 3350935) (lf 14764703780) (lf 3350935) (lf 3350935))) (node (node (lf 6912598055) (lf 16107765955) (lf 6912598055) (lf 6912598055)) (node (lf 5436465167) (lf 954855486422417448) (lf 5436465167) (lf 5436465167)) (node (lf 8389599349) (lf 9445615746041636225032) (lf 8389599349) (lf 8389599349)) (node (lf 3449251) (lf 9445723865418042146884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 1116978478823964700) (lf 4764803079) (lf 4764803079)) (node (lf 2023615) (lf 6198808653873847435288) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 8486457139288823463994) (lf 6376104027) (lf 6376104027)) (node (lf 2089087) (lf 1062958373106712646) (lf 2089087) (lf 2089087))) (node (node (lf 117108525703317) (lf 116559776407636) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996946589) (lf 8486258964412544385052) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504007331) (lf 98415820439566) (lf 15504007331) (lf 15504007331)) (node (lf 3391763) (lf 84672327663636) (lf 3391763) (lf 3391763))) (node (node (lf 14832345237) (lf 109964250529850) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489772093634) (lf 9150548917749667250206) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855504637150434525356) (lf 5460875831733246869512) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3162443) (lf 999913472794427428) (lf 3162443) (lf 3162443))) (node (node (lf 2751766537) (lf 131955624009812) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092566125265038) (lf 95669055127598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549813) (lf 9530605582) (lf 16980549813) (lf 16980549813)) (lf 3277185))) (node (node (node (lf 1188963496369373188) (lf 963877533244899358) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12953526453) (lf 9150296712871999160344) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 1035953272043389028) (lf 53332555767837) (lf 53332555767837)) (node (lf 9408965512754617893054) (lf 1153052355886841966) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429708439) (lf 139651064365182) (lf 14429708439) (lf 14429708439)) (node (lf 4228341791) (lf 6862999529118679597084) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260036) (lf 974884) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440927) (lf 129752305074196) (lf 3440927) (lf 3440927))) (node (node (lf 10551960982613777367054) (lf 1144021520219095098) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 745551) (lf 131952939434024) (lf 745551) (lf 745551)) (node (lf 9372026984762366017742) (lf 8781316786604770230280) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3195229) (lf 129755526299716) (lf 3195229) (lf 3195229))) (node (node (lf 3154436111) (lf 1117010368419266646) (lf 3154436111) (lf 3154436111)) (node (lf 14698569875) (lf 16107765932) (lf 14698569875) (lf 14698569875)) (node (lf 17249018041) (lf 936830095749414932) (lf 17249018041) (lf 17249018041)) (lf 878307490654584856)))) (node (node (node (node (lf 1597573) (lf 711654512359882780) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 1035953271707844708) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 131954818531374) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926889492541) (lf 120955675050020) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11745353871) (lf 109962438205480) (lf 11745353871) (lf 11745353871)) (node (lf 1126004372998078618) (lf 9150422813661565763608) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451359) (lf 9298276032309361573990) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224751857) (lf 1152999578522648590) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 32437673615379) (lf 1116999921649516590) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953575613) (lf 6641584558137745408030) (lf 12953575613) (lf 12953575613)) (node (lf 1621361843396968488) (lf 1071960073394044988) (lf 1621361843396968488) (lf 1621361843396968488)) (node (lf 3359031) (lf 120956614574106) (lf 3359031) (lf 3359031))) (node (node (lf 124256760676515) (lf 1144021520621748288) (lf 124256760676515) (lf 124256760676515)) (node (lf 14832771277) (lf 9150422822457658785832) (lf 14832771277) (lf 14832771277)) (node (lf 2007267) (lf 122054918258696) (lf 2007267) (lf 2007267)) (node (lf 3211631) (lf 8781641074365243818044) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2483200005) (lf 109964250284060) (lf 2483200005) (lf 2483200005)) (node (lf 516119) (lf 136355549569144) (lf 516119) (lf 516119)) (node (lf 14430052505) (lf 954862083492184116) (lf 14430052505) (lf 14430052505)) (node (lf 141304224653501) (lf 990895281510514748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161191059) (lf 1134999474403246120) (lf 14161191059) (lf 14161191059)) (node (lf 103916399665325) (lf 6862900449926877265948) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329693) (lf 16577036324) (lf 70925010329693) (lf 70925010329693)) (node (lf 3547567) (lf 8191237152325639897102) (lf 3547567) (lf 3547567))) (node (node (lf 1279072875734867994) (lf 1035935128759353396) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 11953940565910645915652) (lf 9150395795362336374814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 200119438647402) (lf 1112519965682810988) (lf 200119438647402) (lf 200119438647402)) (node (lf 3522881) (lf 882808885621522468) (lf 3522881) (lf 3522881))) (node (node (lf 11342766215) (lf 138551888470140) (lf 11342766215) (lf 11342766215)) (node (lf 7449862223) (lf 131952670408744) (lf 7449862223) (lf 7449862223)) (node (lf 8389566565) (lf 8117504215927661133832) (lf 8389566565) (lf 8389566565)) (node (lf 3219847) (lf 8117504250012521594950) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 1144000076588236828) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361316282518) (lf 6862891440528599253016) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 9150620990736868098106) (lf 14967087323) (lf 14967087323)) (node (lf 115457138711704186634616894) (lf 999913475881549904) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6641530511650192507012) (lf 13087637600) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7084401006900703232156) (lf 810742501396086812) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806341) (lf 1112497969141694478) (lf 6778806341) (lf 6778806341)) (node (lf 3408153) (lf 9932406804) (lf 3408153) (lf 3408153))) (node (node (lf 103914386137229) (lf 102263910301754) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 1134993975838244894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 7231763262812585050120) (lf 1957999) (lf 1957999)) (node (lf 3178833) (lf 1062971565098647588) (lf 3178833) (lf 3178833))) (node (node (lf 12349415590) (lf 1135023667417153620) (lf 12349415590) (lf 12349415590)) (node (lf 22549241934) (lf 98967590010932) (lf 22549241934) (lf 22549241934)) (node (lf 991351) (lf 936826797214531598) (lf 991351) (lf 991351)) (lf 878287699444989976))) (node (node (node (lf 13490135177) (lf 1035935127282958366) (lf 13490135177) (lf 13490135177)) (node (lf 12953526441) (lf 6862945483724127797272) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 131956832010342) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023841345) (lf 7231790287708884205582) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 31337759285257) (lf 864786795295408174) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 9297969746852769595420) (lf 8523341855) (lf 8523341855)) (node (lf 6913024071) (lf 135804450734116) (lf 6913024071) (lf 6913024071)) (node (lf 3195173) (lf 7305757411287486660628) (lf 3195173) (lf 3195173))) (node (node (lf 12819095695) (lf 954870336271843392) (lf 12819095695) (lf 12819095695)) (node (lf 1695949) (lf 783718700582027304) (lf 1695949) (lf 1695949)) (node (lf 141303419363565) (lf 7674539163777948139528) (lf 141303419363565) (lf 141303419363565)) (node (lf 3162463) (lf 120959567364166) (lf 3162463) (lf 3162463))) (node (node (lf 104465350049934) (lf 1144031966183538774) (lf 104465350049934) (lf 104465350049934)) (node (lf 51132995510293) (lf 131956697563236) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 1153002877863591956) (lf 8389615675) (lf 8389615675)) (lf 963853892469833752)))) (node (node (node (node (lf 1597575) (lf 94568470110236) (lf 1597575) (lf 1597575)) (node (lf 93089501971846011145191444) (lf 1117018065000661092) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248573974) (lf 8486529190285791756334) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658288700) (lf 140746884644900) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1171593) (lf 963862688562855976) (lf 1171593) (lf 1171593)) (node (lf 68723839311931) (lf 9298113859841822457880) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664121374) (lf 806222407751811080) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1157564759124410608) (lf 114358739402766) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 120409073901723) (lf 878304193998700596) (lf 120409073901723) (lf 120409073901723)) (node (lf 17248559289) (lf 8486258965512056012830) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 936856486645727300) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 8117504225823265783834) (lf 3506487) (lf 3506487))) (node (node (lf 10773348927599102173218) (lf 117661167542358) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13758931085) (lf 1080969474959999016) (lf 13758931085) (lf 13758931085)) (node (lf 2023603) (lf 7231970428395444469768) (lf 2023603) (lf 2023603)) (node (lf 3482023) (lf 8707755023276515573828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 85771235885084) (lf 10000343173) (lf 10000343173)) (node (lf 1515687) (lf 139654084452478) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 1080989266974900276) (lf 16711852185) (lf 16711852185)) (node (lf 139104664395965) (lf 990899679557025860) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 29139004497941) (lf 95669055479854) (lf 29139004497941) (lf 29139004497941)) (node (lf 139100906021037) (lf 9150296715071022415900) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585337444088922192) (lf 107764153155652) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3227913) (lf 8117459183229922230286) (lf 3227913) (lf 3227913))) (node (node (lf 12684861595) (lf 1116999922052169780) (lf 12684861595) (lf 12684861595)) (node (lf 8412634141899923931268) (lf 837756398552432670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091621) (lf 9396355080) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 990899676335603748) (lf 3227973) (lf 3227973))) (node (node (lf 15503515783) (lf 963886881576763476) (lf 15503515783) (lf 15503515783)) (node (lf 14966989007) (lf 8486529186987256873000) (lf 14966989007) (lf 14966989007)) (node (lf 7852564533) (lf 8781641045777941495816) (lf 7852564533) (lf 7852564533)) (node (lf 3441021) (lf 8191345275000580702288) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10134610055) (lf 94568604327966) (lf 10134610055) (lf 10134610055)) (node (lf 3825639449) (lf 9297861658262689251352) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 1144024269400817728) (lf 14967070931) (lf 14967070931)) (node (lf 141304358887615) (lf 999920072951316572) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7822230220957683957892) (lf 126456924831846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9298010295745849426076) (lf 131952939335708) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328745918533) (lf 1153019920428040206) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162395) (lf 990873288056274964) (lf 3162395) (lf 3162395))) (node (node (lf 8117414155484147122316) (lf 1035935129162006586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027399367) (lf 9298194927933650157598) (lf 14027399367) (lf 14027399367)) (node (lf 13503584176538449985582) (lf 9445372551661757775880) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3293521) (lf 114361826410556) (lf 3293521) (lf 3293521))) (node (node (lf 130304812884109) (lf 117660831187030) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948557) (lf 102266124894266) (lf 16174948557) (lf 16174948557)) (node (lf 2040055) (lf 1071934786035892238) (lf 2040055) (lf 2040055)) (lf 878294296514854936))) (node (node (node (lf 221195) (lf 1135014319085289502) (lf 221195) (lf 221195)) (node (lf 16711622825) (lf 9150341748868272947224) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703500) (lf 1144050658216755320) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70926889590881) (lf 9445399576558056931342) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10330428896601853558792) (lf 954858787842981934) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114341567) (lf 9150422815860589019164) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 130853897093156) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326245) (lf 9445615752638705991700) (lf 3326245) (lf 3326245))) (node (node (lf 1302685) (lf 107215269396544) (lf 1302685) (lf 1302685)) (node (lf 1679499) (lf 9150368779262130241576) (lf 1679499) (lf 1679499)) (node (lf 140753663541484) (lf 891787497707962376) (lf 140753663541484) (lf 140753663541484)) (node (lf 3490145) (lf 120960238452816) (lf 3490145) (lf 3490145))) (node (node (lf 1071961176664227982) (lf 126456924258400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509764628) (lf 1135043457082949752) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114833147) (lf 891797398010511386) (lf 17114833147) (lf 17114833147)) (lf 1026904287253135384))))))
set_option maxRecDepth 524288 in
private def p26314 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21c4062819b09323b824bcc25d041604044e68a190dae1704062819b0d661c3c112488192ba13241ad84ec8a1710540128021071e0fc4009821b01ba090411e823b12f2142c4458881121a14042b285ab0bfe411451c490d847e08f433485a10a0d22061c78387010a020c255817d110219f44e0890d10e122064ec8881121b03146b0450b804a0dfc009834309e6008410d80dd047e08f411d80850a12142c1b685a1052e24343fd867d100e25b4409490d804a0dfc009834304ba1774073899d138a27e42e080c51176243450c499d833635f46b184d9018a27342bc8d8692f30084009821b01ba25d43f68981018a066c6b148fb84f608f42ef88fb0e3d25762648508921b08fc11e823b04ba082c042896d13fa1a0c0808a2f0daa17fc35c82970cd21c5c4ae856b05ca24340d4823892db159428548fb92e22684341867d136a26b44dc85ff0cd215ac10088fa91ff1ef4387489f8c1619aa44dc1ab0352272447f90551399071e12e820b039e071c7f382248d6b1ae438b823889e3177c35a85f104f608f438f84f1086a25e44ee86830cfa27c44f489f50bfe19a42b5889a89e3177c35a85f109e2227c4d085df0be20a04222827b048208f44b685df0be209ec4b885df0be208f433e899d05021fc24cec0e5137217fc33584a910d125b60428083206203944b6899110fa19f40be84a9149125b634189709257275434189749157250434189208d6b172435a85c9002617142e385c30e3e0e3c1bf8021115610d421c847f01ba26844cc892b03362692495c7f1018a3b7c23689b49207204c33a880e9167008c00c86690cd615ac2b28427208d22ae2e285c30b2a177c38f89e113e22774341867512f227a44fa82ff0a2219a42b289e489e313c421d889f8862267244dc201120513c644d84f1137a10d44cc489b84ea1ad64958435124913c6010801304ea0a0406e827b0e3e00642e084f10bb622ac06286b5086a01ec0e98ca08d6b082c12c89790d6a227a3fbc70f0d661b5c07e44f184f608fc11e871f0106226c3fb8979113e13c40d4890303fe159c4f447f784f610d44b884350e3e226c3fb88ab018a170412c823f0bbe22cc2d0850713421a0c48885ff0aca28e2488c6830cfa22ec3028a4891371fdc44d48b3847a08ec04282970e3e1fdc45580c50b82096411f8083116622ec4ab84f1140206a4482856703fd22ee105867d12da1ad607e829b0db6088c35a8712916708f411d8085052e177c38f86690aca15b44b08911035213c2455c28104f608f42ef87ed1006222e3fd90310cfa201c40985ff0aca19a23fbc1ab0fee13c4445889f847a08ec0428953052e182c30289f50cee27c244dc9e5086a26a2445c23d0476021421a89a1129a19f414b860b13711fde13d8979086a25c2278c5c104160a042f6827b04b20dfc012801305ca0a6c11c87170d721c341118221018a066c3fb87e10ffe10d419e90310a9213c238fc0851166177c45788a320b2224c819867d0b8622ec2f885ff047608f412c828104ea19ac33482970fba222c245856b0aca223c105888911560b942ed81af0e3e227c21884a91136216c06280e501fa225e11c8fe50da91c7e2ed80e704721c7c35a876d1fae226c21d8896a0b3228c45785df010a008c00c827b0be216542cd85ad0b8a170c2e385c9114e22dc44d888b0cea082c45d82ff0cd619a414b848b0ad6159444788ab038217dc2ed84c304ae038c213889f20af0f947f5cfeb1fad41560de85670a15414e36c87af0e6941462e185f0a09f412c335417580420064213817501e541362ff85aaa0970e3c1c38185095935b62e9822e9ac302140418d4f1ada05946b05049821e01ea823c1c104ad41163418a00a0871ad436d50419482407c4b2503f895205f281ec437207728141c78387131a400c34185e1207540a610a9028a07729042ff86670cd20c2c2565039842a178430585aaa06f23640cd88c0a06b084c115422f842608ba819c8b711261a0c45150318ff6203c34187eca05f043403d502d85da40ae2fb8285841a0a12814c60b1fa5409e04081e4a04b020c040810f0155408e3e2876683f717fc33441f983f2092c0fd46d38f321b4a810c45d024108a610982288c9b19342ca8648a03f08543028294a03b172c325901b8b4213a280cc215051d405e2e6864aa02b08e47f287308b2f178c0dd84cf0a0d13ae275859709e1404e2e884e6a02309f40ed500f884a0d423c3c7430a321ac63588786a01b3ffc800900b8f1e1cfe3d3873ea01309dc0ed900784960c8220fc5dd083d3f360228fcca00b1ebc38d435386520d4a801ca45140a19f44c641d983b208fc0ee48dd91ba144c44250018646136401a83349fff136429a47718f321dc27fec033039e01c27fdc52707253fe608480d69fef1d0c37ec7790df93fd60f980928deb3f8437a4ff388c60e4a7f8c03b1fdf07247f6c04f00e1024e03e80929fd716443b487a38f7a1e8a3a3c7b50e8d3fa63db86bc9fcf08e43868fe58f8a1c5a7f1c05501253f863da86c48dbf1ed436f4fdf8dc21edc36346f98f4e1be27eec4db0a693f6e11a823706293f6623685b90c3d1dfe3c0877e9faf0f9420d4fd58bc606e412b4fd3860a0a5a7e8c3050c160a4a7e7c3cd01313f361cf833e9f9706f42864fc98372141a075c42d01d6112a7e3c08903d5) (q (ReplayFast.packedGroup 6 0x24d649e80bf010a407c4b282a11dc913c645d837f071e12040ba84f092630084009840b01bd244626484ec917705d445d8911086e26c2495c5cb0a7e139c2d08642922322ec0878175140a0e1c0128019031e2634801903b0d0628d4520856506ae13c42218911204e2392488c37f004a004c29f857906860db245dc1750e3e06ac45d884f140a02140408021002624440c6898d0d0629042ff892102be191c20880dc92430b544724911831a400a0c0c181122122ee405893d04ba04a405f88bb043e1c3c35986d701fa039c07289ed10f2061c488d0030c270c2c309421f853209741058081043e088c0cd85bb11ca2874520854903c922ee427893d010a22ec15682a1208122ee427893d01020084009880b01ae0b1605f8de8835705d404280811176213c48881ab058a057a0d5c91102ea22ec42781ab04260e3c1bf815508fe173c118491182ea22ec427814f02ea22ec427814d031a28144c690030d0629042e785ff0c8d240e35b8736917706ac0108013025222ec47dc10b01b122ee09481ab071e0dfc24081750356274445d846f140922ee0ba89b1035627441098023003222ec4058273086e041c47d8185207a400c51a85e1061615942b5904691f727b4502838f070e020443c84ad0926397a45dc0c11dd50b1616282d3131a22ae520889b8d062812409d0530201201e3d786d890070be414741ab82ea06ac3f6c9ed085e26c2309c085010603bc81f41ab82ea28d40ba8a050baa084c38f81ab04de184c522867514820b1c115461385fe184c16188e48c2709bc19041ab882a2814109898d200640ec3418a410356202c278c43d136106ae2b5891505ce159451581ab0bfe105413185dd010a03d4073844909e2040436a86b90e2e3f4c11c820d12c913c6041808100d610761f080aa82eb05d40e3841d0876249220ec1c702ea13c42ef871f125a10742e285f104f62484455867d1272251429f85ff0c862204322441d838e24b420a802500420e3c1f885df0722008c498841d0be208ec11e827b124222ac33e8939128a17fc2d586690aca134a20ec5df0b2a170c45589410cea24e44a282ff0cd2159428889348503177c2e2895d047e17c20e3c5df0b9209d42f841758bbe071c2f885c50b8e170c2d685950e3e13c4140841d02ea27544e28675139a276417f86690aca14444e441758e3e13c42ef81c70be216b42e285c30b8e008c20e82810b36165420a80190c26288433a8a19144a0bfc334866b0aca15ac82581c102ea095a309c37f071e11fc20a85df0c2611044da867513720bfc82746138336097410d802100260374309890305fe19a440385110aca200a309c20b0bba039c06282251dbe1c3425b86b9113510761bf838f08fe0094009834304ba086c10585dd004227044fc8a0b07ca066c4d0844101ba1fec06282251dbe3b6c386861309ae1e82140c25d04160a0420e89c113f2282c0cd82a904421c3c35986d71342110481880e70a17031407e441d85020974341892b1442066c20e9031088226d220ec20b01ce03143fb822485e31ef436b428186fe0e3c23f8013043600844ba897d130226440cd846d12e2110406e9031018a3b7a0e3c71f04ba086c27885dd0bbe0084009823b047a09ec2f6828111f610ec06e850b083a25d44be87ed0b82031407388131292071c4ca82f10bfe19ac2458fd70ecf1d9c35c888b8daa03f2178c97512fa0e3c1bf847f132211b477541c78bba0bc40e34813810a0a5c302860b132219d44ca441d882a0094010838f07e208f411d85dd1026039c20e89c10b82031445d85a11116255c3029039141619dc508488b8b82177444548bb810a0a5c4ab888b85ca071a3d0c6b90f42164220ec0e7047e08f411d825d0bba1054042867d1116107414b88bb139a27642b2890c9177039c2ee85c1018a03f445d86d50cd61ae4245889b8ece3f5a20ec0e70bba16844a8850907ca03141a280fd083a408c36a488b8cfa0094010838f07e2097444585a112a21704062889b207224424a8c92b0bfe276244dc68304ba082c2e080c501fa22ec36a85ff0d7228bc4b48717035626b2445c387004a19f4010838f07e209741c8808500460a5c2d584d3111612b433589a891171a0c10d888b12d224ac17285c1018a071a445c38f06fe222c323817f0901222e44086430a9205fc16b4881871e0dfc4a84813804a00841c783f107220dfc01190310ff6222c409450b89e210540128021071e23ec21d83f1050217b413d823b0e3e09742ef8391070e0dfc01180190a160d5c440889b20621fec409c67d100e204c2ff85ab09a614fc321864512a30554240489b847a08ec12e820b0bba021407389791382226c495867d0202276436a85ff0d720a5c38b8951135b0b9411c497981ce082c2ee808507ca170406280ff0daa1b5c35c86b30ece1c3c3b28fd704460fec14c829b096e40644ab48818bba25d44be87ed07ca170406280e701fe1b5436b86b90d661d9c3b28fd7096e0fea285c8fb08760a042f6827b048208fc11e823b0e3e097410584f10bbe0214440850b06c614242d0829712f225d43f689810b820314073819b01fe08944cec8ff0dad25e601080130436037412e8415071e0e1c04280831116039c4bc896d095605f44ce867d135327642e080c5117526761c78415070e12ac4e089f91422) (ReplayFast.packedGroup 6 0x178410985cf129216ac29f84d2929317fc2f082130b9e0b4c2d5864309a6120420384ea9283250434289810a1e26124a0c9f90a1e27f2490c36b03b5244620085aa883b05d44748181083a0b44472441d82ea23a44a0859d0bfe0604040892112220c2c20e893d85ae15140f249398b9614fc321491190f224f42ce85e1140a05d41c7838706fe02144278939032209f408781db048e092c14b866b122212b42198481132a27424a0c17511d2060415a82cd058e25044b24945836a07da4a0c8e9127a213c0428939031e202c05f8ecf022a061c43c49398042004c0d54935861215ac0ffc1b503fd24464b289490d0a255a0c0c18102ea08ae10982710b9e08aa476c14f090106060ba818111d3177c13f905091c30c242b848dd940228d4342898891ab172c4a0485f849608f40ed47e1810225e20c0c1750302076408780790895167642f9002830305d42e6818108fa191c326859d0bfe1f8446e885f04ee0c8412581d69193280433c8a3c8fc323240ba41818b9a021480f817503021f842ff864511aa237651a854511c923562f088c88fc305d43f09003119f177c464c27f0be11f860ba82770fc2215e2ef85f08fc309dc1c78387010a28144b2893d109e2914150832105fa21e42588495022a3c720d5c10b01ad06062e681ab0c8e19342ff8180835705d42e681ab04ee021480f88c90bfe18a442b88cf11aa255c15087e091ab020433c81e711d923262e681ab0c8a23240c048cf925a19e44a24181830219e44c848c982ea224e13b81e985fe0c820d5c85f0bfe19140d581819402151446a4175830205d40f4885f0bfe224c4518a010bc2144c28a89fd13ea27e2460c5cf045d224e0ba868503d2060442f89890bfe224a459c16d04724014377485f92fa29220f4c18f03d11c7e0988e02830307a40ba821f0e3e27344f6827905fe22cc0c2885f030122ce17f85e104f2041c457904b0cd619b42d289d904ad22be1bf8025002610cc21b833c90bf17841c783870b2a166c33588b309591c56182841c8d6f1adc38a42238416088a425c5e10bfe199a401c7ab0e2f1ef43b246b98fda03fa324c6b90e460a12278c5e312b910760428209842a182c14b41e982ea02040f4820911461fec46a826b083a277432489cd13ca24140d481e1141616bc10f85d705320b0c16482b309e220fc4ab820b017e0bb47f382228c93235420e87fb1146008400985ff140215143248643126a24442e5892d107e035c4fc80bf0336272220ec9ed142225f420e8a00841307a40ba867f0cf2232438b820913d223b416589908e2f22dc44288af083b0b2c2a2864c8413232417f81750cfe175c042826b100623a44e6880f13ca24640d4881f083a082408086d50d721c5c11c82ed12d20854159828e84130214104820b041a13c44b482c3051d1076041808100d610744da481f81ce03944f8861310f9200e46481e9010a02042ff881f11c20b2c401864d12a2191c0af89610a92173c4258a1912720a840cd89b0903f232417f85e10bfe19a40f481750bce159440f84470b9a191c16588dc903f232417f85e10bfe19a42b281e902ea020c04080190026184c42f881f0b9a10bc321807b0af202aa42fc2ff0bc2084c13788b2903f008400980dd103e19342a288dc903f021448882b50596233c40f88c510be23044cac0c708de045476948c982ea1a1433c81e90bce087c4648989132a15142ff86490c860b542e684470c260642524c9950d0a284251cc73514571ebc3d64893912617842898515130a26044fac5650992141c125866893bb039c07289dd0c2621c24f6c9e9142219cc50549e98cfe19e452449e5810626b24ecc023003215942b581c0939b280433f8a3890af20fc33c8856939302046f249b18102383a4a8c021002617fc32385cd0b9e0372498c5cb0c8d1f8619082fd10e2045478841e982ea1f841bf838f08fe1204488818d010207a44a888d483d3020434281ab119218ec0f44911859a0b5449848bb82021fb682187b08463084c11847e182ea102c20384090fc205543f6862d136206444be89110d0a224c4c489950bc20c2c3348565117524460ba897d114628442f0830b140219a42b2891092fb19e433d897c937b0f842c349b182ea0b2c18b88d50cf2238447685e10cd2159446e49ad8ad607e2401c085042a200a4bac5ff0c891f863f089a911a925464bc8a008fc30e3c1bf867f0cf206ac4a8897502521214042901f132217fc32289a9110a1f8446288e1118202fc150853f206e3b624d4c08103c126460408a3d12f223b24a8c21304de08b20d5c951035525d6040897508fa212c40f89798a8a079a4bac08112e3078447449518cf21a144ca88c9131217fc2a28644928314fc3224935858e0b44498c8c90d0a2352488c51313f922ee28989848fdb060438fc8a30cfe22da278c92d0cfe250210fc1ab14161a044be41ab8cfe1a144c841818a2614540c0867f13f224444fe41819442244451741758e3e05d40d5893d1176087c0c48a051016060406289d108fa13c20c0ca05030213c65208683031a26320c0c80b02aa0974105808108fa274422385c1030221e407280fd0dae1acc38782250336239450e854903d1087e45d871f02ea06ac49e825d071e0dfc427893109021214278880b017e24d410f870f0d661b5c07e80e70fd9))) (q (q (ReplayFast.packedGroup 6 0xa5a14ac215052919be2f0866e8cd317843344121810a04821f8c32b07e10236040808c867b0c9c19e466d8bc219b205cc219017108b6109822c8a13178c2844fc98bc63f2a286c5e30a1914162f18504928b178c7e445078bc6141a1aac32906a90d46194835089a70cb4269433b864e0cea1a1c32706850d061938340867f0c9c19f4197842e065a216c5e50859167e2cf894491d31a5c4744fcd864e3f327e1c6db0d793ef622e896c9f770f141c949d988b627624b6c39b12d925061e189409f730ddc1c184808f371de43cd4f95864e101c1a14f8f8ca2157a02dc04107360c9c20383690679016602c805b04ad3c7630884d50a713c661e4845709593c4619a8ef3a01614d2361c72f0d851e8e11c85910f461c6213cc26f04f2035a4ecc4590b550ec64ec83b107663f0a390c2390e721c824c6c6a5131a1a9a370c7b70dc13b96193839506793ac60e980729d530cac1c94e059f2618547ca4d7f842a3f426b0c97f132e19e44c74ca19cbe04bc7024a498c1219aa522c61b0a6d0a4e10a8303052528f610a82928e171cbc38543e787ce16aa51ac1d31fd928460218143016a037a378c7810de1281623b878d8ede1d62368c78d0f6e1d6203ac7b70da101ce03a800100e52806203847e93fb28ac3be476b8f5e1daa148c215052127d622b848493e30e4c4f6c52f0a5a16aa4f4c4310d452776193804106d20cfa4ecc7651f760edc7dc4765875a0eac7de42f185e21d924e8c1d3039635fa4e6cfe90f1927260148392936b03d406c49b18cca12c24ccc65d0ae5264640c8187106526362e1864a931318141484985865a16aa4bec4b708f125c613b832092db101c240476f8f6e1dba4b0c4bb07b525760e9820692a70f6c4a8c207129b1c243af49498bca17842554945848e16a4283493d806a13740e787878f0e0cd249ac1d3124b07645d349158cba12c2482c04100f5189e31386330b5523ee02e835d06a523d60fb857491e317bc22448e58216237620780d88f23074c03847738f221dca464c319063e095a462c219042e00b245fc1e717dd22de0e182068e131de438447918ef21e42259c39f011912be2598383095d22ae1c2838d0959228e2b485630725227e2f08305113d19ae2f0866a91371814322488f84fe076a444c213019a09cc1164723810a0a3e10a828e8d8b1b143da86ba843f1c8c10f88aa90c7090411e817c8eab1d541ba485b8db61d62147c303051d1676041859c8d7f1e9c35f481f83ee06f42b747e38f6e1e32011c67100451f7634884488f87112422286910f83171c4674287841a0454143473d841a0a1a39bc7c50f851c8e10f898c8e2311540b281188db71edc39e46d9881612022f8c74b0f4e1b220bac7770f6a1d5a0b1c5f102ea279436d8715103e0e3c1bf80810f8223d4444820d053e17dc1318315117e1cd439887370f5e1f1439c87110db21c8c3c1828702c62094242890508e2398a0b1c71513ca23d410687dd02c605fc431416382c60594040808303121f8c4828101097e01ac3f8c3d101551f760418eb1059e06240bf88f10fc6218c2dd822101ca072408047c18402223c14f85f70f82216c3f88115103606243ee8265062a192439847f1810a3c623e0c38f06fe05fc242881b114611c47c546db916e080448c46138e6e1ce43e045f18be2020404183e100f202aa2f8c6db0c26178413f85f10b8e004c0e380211136409406e89990fe224940628ef2913702a40ec48678f5e1c4236dc6db07c2226c4d046db8c26178413f85f10b8e16b40e387150106020481280ab00d601e436d894d053e219a36dc7f10db6226e34189b48db709944ee81010db61e0438989c1125a202e06282228c271c54309896514820a7c2fb889b101522ce3e287229017020c7548083126a245438a8965103e020414281f30e4a23947c787bd0e660c54132880b204a1eb62bc81e48c271c540418935103e22cc30983e10f5a26d2433c081053225c23d6c2670bae02042d785e90f5a1ebc39a831505320a7c0f088c4903f0b9417388f48c2722cc13387150102020c81280ab00d601e446487ad0f621ebc3c087350db6184c3f4880f05ca0a7c18a46138e2a04040738fdb103e039414f89530c26219a464c5d70bd216bc4da48b3861e087a457c30703ed1c3e0dc85088d67008400988fa8b3b0bec4a2441d8d661c3c11142cd817e06063fb8222804705d4011818111d223720c0c02302ea09dc0c081d683bb177c828418187220e1c1258253036a06e42b881fb1192414451a402382ea167413b80230b0a02a40ee4023830216740ba827707220e3c1c3802500460b34315863d0a7e075c123824b04a606d40dc857509a619ac2d58421030e12b2166c1810b3a0b3415a817504ee10741c883870b0e0c5c05481db034e094c0da81b90aea17fc335848b07c2063c0c3894d106a1fc44348881841a0bbc08a85d704da0394459459d883a05d447481810b3a2204125830b127a22bc2f0838f070e15944b6884b12831094256493d85a60644808892b821e0642440c17511d216742ff85e1083a06041c8838f06fe009401180210cd2159444088af04e225241f88405118122be474859d0e2a17fc0408951127922060ba88e90b3a17fc2f086690aca10740c0861312a2064421988af110224ac4a0495182aa24e44a049498bfe) (ReplayFast.packedGroup 6 0xebc3da448980aa0d22241c48306f612227e7c1411f9d0d1e02a8346a22f118c0b984aca04b046c06482a308f51dd622890248e5b1cb43ba5115809e0d1a2aac85b066515362a6837d0aa9444e2b381bd0a0d444636e8782a21f039c12f80fd0daa1b5c81188ff0836162c111510d88c6048a885c0e50201180e30086030725442627684e9211f011c1ad908ea20f0bd432a51058746054c24051038bea1952880c5b904ca0aa440550ff8cee43f61758314a1f715943364c7985d20c52639c8a30cd131be1ca8fd091130b4c4444ba981ca142a149c11d05252e966378ba9174a143c5d14c6f98e614542898c6e98e731e42888c72a1f31bac36a50f787560f4c0ba849aa1eb0ba451cc68104ce17a451c8314a1e74004806873f06e21d6c1eb50f1875e0f5c3b08092a1df149c2a850ed8bfe19aa875c39907c525f6227897ca1d3115c1e48392a1cf2764314847ea1cb0eb41eb50e38ec23f4a3a6c5190d621d32337c30b0cdd22ae1c288ab09560c2c33450e1871a153a86fc14108ba120286ec38d0901436e021815901191ede200840920ed04460a187b6820f04440838256a04f0f248135021a0421aea1bac3750ee211d286cc13b02e61eda83ac5550a9e180483a4793a0421d5a3b0c6cd0ec11bfe37f8792a1af00cc7f787890d871b0c3b040b1801e02c435650d58cba12ba866d0cd0691434e31a847ea1a31d2c3ad50cf88a21c62866c5111fd90256101809521973f8438049f1865227c2788c32309b23c424d8c045136143262e990348dfb0cd43a187450dfa1b0c863c1a1218b00240384a3d8c0a28f2861c39f206d43063618070a17f006c06e50bd88c2117c85450bb8e421eca85cc03b09c20cda85bc055076a024285ac42906a126d601a833300de0fcc4da49b1816a26c450850a1881e42824f8c3c513e142ce0f98094a163017419483630ec93fd61dd8ff4a15f07cc7e986c90e961ef2856c4850902173430085aaa0b300e482c50ab88ce1194854c4e309ca16aa853c6bb0e8e1ef2852c55d0f361b2a851c40721430d6c19e509f8376133c0cb509989c2148429a504180820c9c1ce8fd1067a138c8209099207d42762e584e8a13709cc116509988ce0e4a84bc3cb0725425622b847e80c3073c039405f80be018412b5093a0ee0e4a3b4c3e508360fec38b8768a123011c847c39d081e0cf27f9c9ed1fe541fe194907ea05f00fc817508d80ce095a845c0b5211300fc205810d01b1421e21083f0a10b149c7f9c0851fe5420e243812506061cba840c04b00dd41fe2938fbaa0fb07cc83dc3b902ca025283cc0d70baa036283bc52b20eb14a42d5507381ae0364838c5d5206941be2e98230a0db0d240f684f30ae10386070819ca0d727642d5852b072541a6193839d0725237602388dca0c30ee48305067869217c47e940e18436036e070801501b5419623285aa9d5318ec31489d91d5216aa831c3010e5d239602388e4a0c30594048505f867e0cf41c984e309ca0fa423085aaa0bb09fc0eb505b8c5e16aa82cc3f70665415635486a70bfe19ba829c17f01314146182860b0cdd413e2648506a0971a2c32347bd87661ef2823c40f068524561dd8914a08b074c0388fc3066541062958529207f100c20685aaa07b137419a503b873a13942a985cd068540de020840f200940ce2e68646a0630d6c7e650278cba12aa812c0af025a0462810cfe101213e5602283a31f2940662e88412a023185429c4ff387923fca807c5d109d140161b4833ca00700dc0d280c91fd313541f983429fcb01740164fe38c2a14da7ebc425069d26c606c85d3131309cc81a491580963fd21a5c575095e13cc20a834a921b011c1a14239827608e23e8c4630f091f3e1fb83368f8b171426484e882371144057811a8f7b13e41a447bb8f361d32395c72b05091ede05a81208f6b012c04847af878a0d42309c6130c3d1e9e1e38063013108e605a80d88327064c11c47a58c160c14148479f83e63f4a3ccc1650e22001c04847958a4207cc2af478786461e1a075c5e501d51e261d483d68f0b0f2448a4781879226c2388c07f0e211de62f0890c8ecb0f0c807433386460cca19bc323066d0cc61918330866b0c8c19a441b8bba106a39cc5dd1fad17a62eb85e88caf176432b46538bb2194a32ac5d90ca90d2e192834a823701fc08d4349864a0d2208cc07f0231025603e80948443082c110422584160892048c07d01210d1e19283468e5f08544c443b187620ea43b2472b8e721caa36ec7390db91b3e3d786ce8e5b1cbc39646ff8e5e1bfa366c72f0d991c663db8718801f1edc00746f78f6e1bda3b6c7810ed91ba63c086e883271e7c0c940b18f7a02c23bbc7bd0f751c963de87248dd71f1437547538ef21f423a8c7990f9d1abe3d386ae8e9f1e9c3c2474b8f4e1d2a379c7b50de51aae3da86aa8e3b1ed43ca471b8f6a1dda2c8c7a50b2114963c4852486eb1d4c1ba47198ea20dd2379c74f06e908e638e82388d9f1c6c11c46ad8e3208e20c9c6f3032502c636780b0801f1ab400746af8d5e003a355c6ab001d3f4e1da807d1fc53f46020833e89670204259470f8bc61c3a0fdc5e103f5224e34a88929f9f02148104123810a048a092c0850249049e042812686af0ca41ab434f86520d3a7e5c0831f9d026604180988ccf17843334297842a)) (q (ReplayFast.packedGroup 6 0x11dc1d587710eb92366020835d0679229e0e7887580664632421c39b2145207e0e4918c8fff416407e47e1808a101c8b44745884a1112391c3b901211c56021808c8cab43043a245bf857e418a2cec3a5011910e6336889f05fe0b721bfc5bf04450a1624983fe83731754068909a8047008c46c416384da16ca011c1631442008c14c87e11431008e21c89810372256c172837f0e6222cc1428439130206e44ad837f0e6222cc39a8a2b05ca008c0b18a210ce21a2c50e8267238217a2142ca250bf60a1221cc02302c6288434d8a1886ff0b940b18a21004619c418a8267143a1a5c50c41b982c6288480f88d882c7008c0b181b913021a5450c41b982c61c544ad82e5053e06e451c8a1c8373058c01186911431058e0b1837f11b1058e01181630c221a8c4fc8981144a17d433881b9046a09943ff843f087227144f08fd9227e408c3dc41b98372058c4c090ff144906e601181630c221a8c4fc8a2513020bac39881b90e6e27148da8431092227821bfc299135106e6512816313020bac2fa80230ce21cc439987370eee46d47ec849505320a7c43a872312b5058e01181b912120c7c0b141b9944a17d40118671010a020c2ce82fb114e06e434e8a1d03f207dc2d7826b0aae09442f487a90e6e195432982f7091646c20dcc2fb07220e1c041881f03f1058e5128a1905ea17d40118671010a020c34e89f9143a16bc0b188a704d617a43d487370cae122c24a849110ea278417e80ef02f9058e011869d143a27e43388163220e1f24515876b0bd208d413687ff134a10f421b89c5227e27820b1c559142a06e40eb4023a386008c5108163239a28920b1d1c300461c544ad816314420e3c1bf8085031a061c421887513f2121408a8f1788e23c5a0b1d1c3004626040b18a18a39b19d44fc481381ca09944098c78a39710fc06b51c981ce03f28e3c8b320554716459870ca387020471851c18b120a128dfc5bb044546f613791bb8b9e40d28d5c155235545b62da916ca373219c11151b7861219b28dac677236717d432b501f810a0afc80f51b182fa21d28d7c5e90c3e1ddc3d5455f8776157a51cc5af147146b631386a2a35718e424248f784e235b2029c8f7031a2092028c05100a61b3a836c8970201282e13a822c93ab0ed483649c185a2121a41cc839141611cc4e0406d8d7e01b2429c6410aa120e641c846f08e2275241cc83908da214a0f4c27b0d2607a28d4c5c5119d469e18986190d11438e8718788a34b18e44f49150a34718fc2d551a180c600b28cfc4290a06095a8cec91503e6432a8a6cfe122991ed61dc87b4a197432c101519b88aa12e424e51998b5627b419690e8a3170e2c2ba5189809e462c3c4441d8b7e10722adc0630ebe46243cd83730ab53f5e1e18fd68abf157c0495167884a459a8cbc0550f791e363c68478a32b0e2c016519381ea06422cbc2ff079619b22afc6cb0f36157a00ec01d0b2e0d4a7f7c0331fdd45de1d9917686c30ef41b0919180ba0d4a8c7c4c90a0946361d7804b07ae462e3618070a14f013c8538fec820b09c411440b38166041406e5189878e1d7c3ab879b0e36127c24d8161082a02641ab81ed09e615828c3c179084a02641ab84af03da13cc3278560a30b12d41d583d8a3070c742c250e186f643828c0c041068145fe1e680630a020d4a866c0350eb21d5c3ad86db0e8e1afc866833493930214233828b13910d1e1da8346a2fb44dc8a4506d80aa3f843a3906d0125401601e839f2009447e01a8332868f1d1c7f08055068e024420a911ea2f70e5c1f1517987420e3429e8486a2ef013c1a451759fce44028b9c39506b20cf23b2c32906b61d928b8c3290ec9434e22b83a121a5142e12f850a87ff03a439c410388da16e41ff40fb820608d407d516f8bea194a8b6c2610bd14236032908ca2d7172413a9034a2d30e7c19e516788ae0f0c2554343808a0d0a8b2c76107b1458e086844aa2c303ac221515f87ca0fea3aec75d07a93eee1948fbaa2bb018c1e3835093932724092515b86b60cea810c39b06853ae601d903c97c701041a14bdd882a2f6e1da83468f6b05943da4bd587360cea2d9c5b30bd12b6e56d8e8909b23a4a56dc4dd09b63ae256cc3a302ba023256bcad917aa2b5c14d8ada97ab2b6414e82a117a92f4e025902100e12b861098be315c22f6c1528ad695b32b645e982a717b92b865f182a305422b825f1c21504262f8c5e982ad15b145668ac8beb17b60a6c5f15159a2b22f741518bd4a2b30a7c1548bd28d6f034435b5157806a01ba8aacccf0096328a8a9c035006633ca8a8c1550c72120a8a7c1cb1781336666d8cd9193e43cc669514d8eae0f5a3ccc6df1fc20ee43cc514b839608740d2514989b20cd237cc57721dd1b8e37c86e2a28f01e40ec5145809601546a14fc39f863fb28a1c0ed005945062808356927b0c8c49e46b78baa08ba2c8c6b70b2144fe2488738a27b1cdc3bd513b89b62e8a89cc3af07ad44de42d83d68aab0f5c01c85549b0f074c0e58d86a26b0e341bd85770a9544ce1c683832263178c2f0856ea25f00cc896c04b00e144ae0328352a253012c8785045806a4112893c4d909b633ca892d07b22473f7c388405980b201ea2bdc3c10af60f8a890c521075a1bca250c161082a128288fc1610959447622783ab0e31446e2188350a233) (ReplayFast.packedGroup 6 0x4a2e26a8342a5130d0c2598549090d01be018806e8997132c2745287879215d42b8865d0b0d4a16264903ea5074004055505f864e004400c905ea403077c56c51999fc23fd2820c0852081409e22b90270cba10848cc9200a5031d940088842a4ff077c31b86f8899f022456a41bb8376133c284527d844604d437487129c6f1a7442b4dfb84be03141124de99c6e37a40968dfaa23710ec88d527b874218d437c40ed87da03b405c472380961c8a93cc063078e0d4a93ac14f021649d208cc6e1023149de109821903553fe601f8ff8a4eb102c06d412788c6085410c8126a4e7190490c50f38426086402190f2a4e3074c8c6526fa1ca1d8448a51a18106085c10c8329234149660a09258a4db149c1d090e8a0db097c836526ba4da49ac65dc247048a08ec12480a3197549b69368cd09947072c651526d848e091411d8249013a32ea935cca7114e33b2934c04b01261b2435f8ffc824f05cc0935267843a2d92932cd1103e63342931c03103a6462201ec08100793f960408327008a231201ec03d1fc949860228842a4bf0e8483f525d848e091411d824919753f9610b821906523f9292dc1df0b39496622e91d4899b13342835121875a481288ed1210ead31be88e8c6e8f6f18d41d091d70f6e152a8bbc04f0f791d3627c81cf09b61d348bb52578d7e3fba92ac3270082231265ec8c30336236a65dccbd1976095a80fc03b203d1bee36986fa9a6f0eb41d58e669a6b34d469b8256a4a717942234149874205228d1c6350d49052632081488c5b18b48d148ed874223b2928c14d0c824872927c2cf01b9493622b89408db30e5c22e86d88a9b0cd419984d507e6153291ec3a907a9477e02e836300f6233c2254dc1877a48f24c4c0df131203626ded1df1b7a12e46e0524588ae23b28afd15f01ce4912925c61912f949261c68486a48f0eb4765524585e203f28e1d1c30669490e32083a10aa5289602e8a24a4830bfc2b9523f87e6488a8bdc3bd06be45ea91ec35f07c548ee39b8656a47311a41c9523786be0d4a460c17312810b5e16e88c105ad48d602e8354a4670e5c24252318a4214ca917c44f08e948b61b98474a413042c0a7840b24124872915c5df0bc21a9a8cfc3c50d521a942f7865f211a0d448cf8352a45342348b8522788761aa2337c66f032124462048910a44b35bc1fb8dbea4470e5c84a40e180120382910c1b5111d487e2908ffea3cb05048f247a385ca1e8a90ec40b09051cbe17c82b50e5d4846085814f0906064486080da817b042c205921080df02f4037452383a6429a229c52308a61bca90dc5cb09dd44f632b913d097948660aa84828f03115c3c05001813a4002879c14b01ad05e61e58179013140068798e269f8700d480081d31f851dce3b98538a1e7027487952178c3614e290ac75b230915b6031856ca42713e428c5211829e0362879d21121e638b22b6c42502f212bc1ab856d013107ee34781faa423027c69f520f8da214e2906c2fb0641482e2ef8448a41346ec06d52078a420ecc38c508785fe19b2202c405210d466631286312331481601a917ca40718e40f1520188fe10c434f51ff8a060d5a843c0b7210d47de27991f6a3eb47d435e50c5a18a06728fec35709e61e1a8f8c3a923e147ee2109026a24301fc890437186e235e28fcc06323ef10941ab51f58db63ae229bc5210a6d02f605e86aaa3e70f943d151f1809e43368668788a243114489051ef84e20b3c11451cd80720fdc8e651ed87ae1d6436d9149807245228f5c65d0d4d47a61eb894d04053bce3c4885b90b63ae265cccb90f410dc626c803b22fa0dc4779517989521a8a4e0c3c722f1044650881430746117486c89c10221479e29c82070fc61c0a8f2c45d0245426e270853493b30e8c84d463fa3c6120431f89d8a3c71214241840913b147861bd838d0aa145e62f185e500c60d5a2a6c3a10a9a45e42a951df896a12ec6e351dd87520eac6da51db8952111a8ecc5e306ad41ae1d0906aa3af0e842a5838d08fd3c86228844f1e41475610c82150249474e25c83d4a3a315cc327849ea39f19041cc814982921174242506588ce41928e6c3332387216c1ed51c186f60e342a951bd8b2a168427651b58bca03bc12b501f89ba407a8d8c3a10c8205544fa4f8f876e3e3a8b4c85b2309452e01b914a8873212c21c4ba984be2ea287ac5af21e926c64d88342907304a441c47cf80721f3a059c03f0165450617591b489130ed424450db878a4502843c45f210d428602390a08fa305cc3e8411b825a046a779cef3066943661d190daa1830b1c8de50af808a45a21a1c39f06851ade13986b69113173c44450a3a1160f5a429c3a110a5426e22e8fbaa117216c19a5083828a422a831c45d02821212823c2fb03f9407e19a885b21c904ee02e8363205e0ca401f8085016a00b40d9813a8d5f1abc3644fd1a26e0cca637c759230904ee01f80b5021204ec03d80d704e2075a470c8e10add25162648944944b0d8c81744b3808a12ca510c35d1fa10d9e1b38c6e943b013c8ab413f82e6118c09f8120943301548574a15877e45ea44dc5cf113527e605781f3224927861c98985865626120acc1d30caa4002088c3a302b202d422e908302210dbe1b783d4938b275435d49a580c61d924c0c047208d256e23190d8921311740a0896c8ebb)))) (q (q (ReplayFast.packedGroup 6 0x25e04b89ac9833448c3da41198f6a059422a80af02321b1a60ac4b5176d304e0e9919c8a07019c2818352940b3fec22d845921523e521e9ca0507a52f46025912d0d8a3fd22f8c5f122ed2f3602789c500e126661e4857713312e8e236867522791fb605f80fd0fda45b25c0c26d0b5e46ba5bdc26718f12de65d4899d101528f613d885694170bfc524461388e2184c87f47979bf62674285476d88c212aa3aac0e702011d3624c82f707fe46cc3b687ca8b53099436b87331fb603e22aec5c914150a3e08e828e8a6b172413a822e81e303c48a140ff81ce03fa160c2c114790ece82f884b0aa10d9e1f9928a86c30ebc1d68dde86b314841dd8754807b331401e8d2e84333f843da42178cba2632034c1fd0b52091c10b82490432142403491950ae107f665180a1048e091429a81fd1946166c11d82490f2e49941b3835916f234d21acc3670a6a328c5d1879706b20d849328247048a07f4680859b047613e45bd8bd1039633f42be854110ae307c28a8c2086cf14d4651879706b20d843a692651a2202941d9921f06ce346c27c855c86cf14841b343b38f161c741d98cc08e9b328c3cb835906c22e8c12382450a6a07f466a92650a6a337427c8b7b0396333a1accba3048e091429a81fd194616942cd823b06b21d3466d8c9f0afa074c334885719be49945c08b7f0cf22dda3a6c3590f2e091c122853503fa328c2cd823b04922f340e9804b16da34d42be885724ca1d325e6c3590f2e091c122853503fa328c2cd823b195a32ac0f98b798afa215c3a6c3e117990d6629a8359196232740e9804b16da332a1acc5351746091c12281fd194614d424e83590e9a136c67f915516d91d3629a85310b3616a4274849d24ca2de21acc5310b3616a42748cdd193e333c290874d201a33541ac8cd28f2f14d42cf455d8a6a34440f983bb0a4215743cb87e3196a426465f4bcd982a2f3460c85410a1e304a5d1c23b048e075a5b6c1f30776432a462c21304323fe229ad2db1a1a497465d85350476091c0ed85a90b3612742748ba3118a3f941238249013a0d6c03448c58476091c0ed849d0b3616a42748ba301020db4893832916da021c46291a100923364653915302b2463468f4ba39f9a449c5d14535814e49721acc3591f990d9e29a84d506cd4b6e2bc8ca3a4d6341224ec1d3194505d61d584b907b205d424e52d98da20f62254c4a9061603bc33585a308594b5e17980e50d69278627289e0a5ab15c433452d386560c9c1bc84850825132e29d84caa5a3183c4c244ef864e0de42a884eea49349244294fab85fe19aa5d9cdfd1c7e04b46f546ed81d2124c0b686ef0dda1dac392841b0b1e0a1a5d7cfab09b63cfa564cbb3175e11c42368ac897672ecc5dd846f15a92ebe5d78acaa32b0e448ca52cf8756216a6fbce63025a37da966c3790716154a89ec5f5092a0bdc89e428785de0a1a95cc49505ee46ca4fec9fd097920d641a883700592c3e96692b9161d4b369668acd0a1e2b3a966c5130a2a2c2a8c5c38123154b2e28a8baca5930e942a552c79ebe04c40978ed0975f2ebc2398bbaa5870a9496152c586ee0dec2584ca199423d828ffc067078a47fa961c67f1ec937a61bc838909011c7e38f8de8a4930df492443ff89320ffa960c5df0bc21a7a95fd2bf1c0a3d8a95fc6190c2e3eaa95ec32709cd4aee193853f09cd4a5619485089bc74a5451b471f8e3e378c0978df08e3f04ac38f52b99622144456952958a2a22c263bc47308e2270a0dbcc71174e144463b41b3836e06ca91cc1b5012e4a528b1c78921a22f6a89cc34f06a213240df85ab209e119c2978fba92db115c0a9896ca1d7015489c87bc836706cc01650dd854202fc1bf505f8c0e199a266c3c30eca0d6c82f8067099a3f5a862c40f22c5406e2bc90ea9ff7020c1e68ffa8e0b18d424141a586fa43720cfc0330e061c1437b86bf2189000e0d28003033d1c560e581d31b05169e2ca901a89a3169c2d08468832f00ac0cb85a70b42134491c415782ae1c5295bc16517a5424e0258159806a05624f0c327217a424a31dd0b70ec248f229ec6290a7a18ec4f052458816491295ac527079241a2959c39d11b104462058110a563071c2255139a1a244e2460c46311814abe1df83e28e2b0e940ef8714a3eb47d4896520d836a4832815c2ef20554ab63488308a55701041ae805d00f54a360e981cb1af549fe1d0928ca423099463c456d878615b24ecc40b242126c604289d88287050c4d8479587761e5271bc27b1c6d37ee2e08dfaa43b0e9493f478182f61e020a7c14f243934ce9358d32a30f0f0c8c3434b87920d2a2adc3b70ab542b61c690aca553181c1c95125815e04b48924c1783f2305a11cc0470216103c11c52a788ae4412952c10b0f27010c11c43d5875e012c3c983d4a547124c7b0506780aa19741e485730ade07b42799066a5430ebc42dc85b07ad4a7e01d84dd238544be0e4912ea53b169c274529b91c207da94cc56f11c22922948c047252142ce1dd90b2a52f0d943f0509d8a7e42728cbc3af22fa000487847bba32e1eec1d9c4f90a420ecc2ae43098ad60c243345295860e07f2906c30723690c0613b920c85af08f418b830105ad4a4e26d8e10a197432c049529186ca4a427efc1650eea3f7c85b5291881e3b92947c45d028a1202946c6350909) (q (ReplayFast.packedGroup 6 0x151c2c34139830e089416582c905660a6417f869519ce06f412c81391862259c5a18aff18b62594105825f01ca02fc8df870d0e26410c07c806b0c3e168430486070ed2303c1bf8c570aca43ec28689ad037e160c0bc81df01551da634a856b210e26b42c18547212e07e230fc3090cd2303c2b28c5706ff176c3f4413984b20bfc34a822505960b24159829919ce187c3fb85ad0b2a171c2e2866b0612122c09c80e506fe2bbc6198c2d185211c40608769185610d4613437f81ca089415982990f4a089416482b306fd1e9612f820b0bb63134605880b035e1faa1bfc2990a221e948a3837e8273171c2d68b2d167e2adc5a28b3d04be11c405f813910151fde34a8a3c86ff097c57c837f188d1e9612f8ac517220dfe05f87f706fd187e34a82ff147a16b42ca85c70cd215946178b41189e097c5bc42598d2a089415982ff031e06f454b8a9319ce2a0c53382c914ae0b2c54c85bb08e22a3421a843b15222a3c0748493018e1da20dec2ff0d2a063c11282cb05920acc67381bd0cd60c24334848b0aca096454a8a8d228e29da12cc29904da09648a38af90c3e039459d461f84da0b346198c2d0b5e19fc23889fd0bd1096630f82590b6a082c2eb80bf04461c343d28b9316322dd43f4c1af25ad1e962da80bf04461c3410585d70a262d04606870783524b5a0dec22505660bfc34a8ce7037a09841368a828c3f2e0c2898c2e84b31e9457e41bd844a0a6415982c9059617cc12c82ff0d2a339c0de861f185a2bec59f88931525187e14c861f15de2c0452b8ab70cfe45b43d89043221601ac0ec461f8be629ec5418a990b6a19fc238861f0f7e28ac8b6425992ae1fa44b489a9105d06f630386090b42175c11282cb05920acc14c82ff0d2a339c12c870718a230b457d8b3f1526143410585b5017e069c0de822318121fae96b870c8e0f181c30485f305321c1c53d8a950fd62a642b290fb0cfe11c44d6858323623e2a53dc9a9168a30cc449c0e5059b16d416647078c0e18242d085d715de2c0452b8afd156e082c33f850d22da069c0de8abf0f5109662f985e7044a0b2c16482b305320bfc34a8ce70e0e224c3d2825914ef144c53b425981ca096461989a98cfe11c45c04893844a0acc2898b8e8f4b144c562470795122c6212cc7ed0cfe144c5cc422585fe1a5467389a90642089430486070bfe16540c6818f048207a438387a507be09623d2c7a507ba16123d2c3930052005c06b92d308960f842c247078bfe181c30485950b4615a4383866307263eec0148017085a035c96984468d0f145450b450d8aca43ec286832907860e4c4d682598a8e160a112c2ff0d2a339c449818d031e061c3d2832104b207a4187866b061219a4245910d0aca1c1c343822514fa13542a088d513ea29ec5568c8918822c445558b5d192e11c455385bb022a02fc93e4aad955a2ac415282a315e52ac67b28f630c2a19fc78d8b53022a2c22556cb1316be308c6298aac954f0a841518b1294f72ed45c38bc515622a9a343c69511261e940f4868714f615044de8b8d0a26312255fd2d715c92a262898b4294f729ec5cb850f172129ee289851118a91a1e17f869519ce224c0c6818f030e0c2433487070aca19ac245832104b207a4327830f15121a1c53d85450a8227d455f87150146078255fc511161e144c64a8471190d29fe38f8b0e94f71a5453ac1e70ea3029c2c347078116151c0f3468785de08342ed87070d0e143c5698b7f14fe06bc0728fe721b91c1e5618a7517162afc5b9468795623d94103870714f61d445698bb914fe1a1c08a847119bd29ee5538acb14f62ddc55fc1af11012ac615082a315aa23545664aa79eca19fc10387030fc614e47b185450a822f0a544ca8915622c8458b8b1b05423d9433f850f1646235458e4a898a222a242898b5514de2d6c55f80bf11aa0a845b08471237e04e638986e902712a2659b8b33166a2ad446a92c3167129f633485650cd644342458309044a29f45ae8b1f0a2a2d6253eca89159e2e1c53e8bbf017e437407287f695132a246028c91154e307c6298b0a980b0bbc106851518422c4455581a90542045486e80e519ca3f9a544cc0518822bcc5448c5383522202112cce9185e2a5462b8afd1726314407285b5017e1fb407e867f0dae316447f85ff11aa08940cd8c5299d31e945a04ce784de0b0c1904cdf817e16ec156927c99bb15bc0de85728db30e7419e41bb83761424196802c828b051436c4cdb922a07cc1dd90a497db07cc7b84be997d22fb266cc4450f82112266ac5e52415334e25d92d9202132366458c8d0d023182667c4072431300e1b18501232130062b286a297ff3f8429086f300163fd231fcce719d210068f1863f080218b25f5c5e50bc60d3a13ec27d04fe11225f4cbff17d619cc5f44bff8cf619dc5ff4bed98062fb43408c00999719049244cc1a49e036265fd0bd256932ee37e81df259932d601a90a28e7b188c31789848dfb18ac31e89848dbf00d437e422d8b9e08b2369c0af08a20fdc82c873b0e821b7c369877120491bc6177873d02da1bc43944cb185ce28e2656c313040915863288f8f0ac20dcc279849b082a48d2655c39506750dbe3a0873f0ee21d6c1b784748ebb12d4227875c993f07248ce4761a16e1d843c44c9d8bee0a1a0eac1b503a926b61df83df0725) (ReplayFast.packedGroup 6 0xf7e8a38cd887bb1b54885409981ca097c04c437f9572293455a80e720d9017e0df82ff044a0c6c0458695141618243348565030e0c2402f838d0156077c94342cd8bb6177458241bf8d2a022c50584a3031e0f842248445026b171c51e408b811627942e0408b8d2a089417f8ce705320acc16482cb0272061c0df808b004604d418d818f06fe017c05583df07ba12b491984a7059a219443e87d9017e11c477544ada55231ca253c0210026035a02fc69505fe17840fe805f0ad2165a045c1df014e022c2c142cd804604e408a837f026a0bfc34a8ce7044a0a6415982c90596061c0df81230636063c701846f08e2151c16684a70be6014c07280e9153e10c455144a78bc207f433586690ac615a402f84ad015610c441c89ac859b1a540c3822505920acc0918135004604e408a8e030a8e11c417782ff031e0b2c14c8ce7059a2abc62280e504be02fc029816d0b1246e437742cd826a008c0c3822505920acc091813906360bfc34a818f05960a6467382cd022a380c238846f153e0bbc3768aa3085e2a6a166c1151c06151c23882ef04da039444086ed059a30e42538c068a8f12dc70544a78bc207f40d381af04ae310c21390fa86ff008c09a82ff0d2a339c112829905660b241658139030e06fc091818f0152028c8c185870aca15a42a3848511460dfc2d181151c0611c43038a2f123206bc2534607896e12d479245a390f221f43ec85f71351129e08a8e0308e22904440880e86ff0bfc51e85950b8e19ac41c84ad086a21a408a8e02850f29944d48b3882d729940b58a8a84b317dc378416b8bee014e08a86f080470bfc34a8ce7044a0a6415982c9059604e40c381bf0636063c187816b0aca15ac2b180230b2a19ac14380530faa0962029c1fd0bc215ac2b4805f0116097c02987ad0155014e2b1856b0aca083403580a9250e151c4518053102e211c1bac0e501330dfc36a810080bf017c04c42878ac615ac2b2882b04b326b44518547250d008e17f869519ce089414c82b305920b2c09c8187037e05ac045802303c9022e040808b1145008e2b286950a82151c4518a3d0046211c287884e82d70bfc34a8ce7044a0a6415982c9059604e40c381bf031e421c334860704b21f540b5425985fe1a543348607210e339c112829905660b241658139030e06fc12c882b02d5096634a82ff19ce0894164829905660b2c09c8187037e421c33485950c0e0dd4253828704b1129e412816a86eb0bfc34a8ce7044a0a6415982c9059604e40c381bf13ca1da2143c5bb0b6a38dc58a425984be0bfc34a86690c0e17cc8438ce7044a0a6415982c9059604e40c381bf02d6205c09b86d50e1a0964110806b0392076440d425981ca097c080416b935a161209bc2ed0c9104d617f869519ce08941648139030e08340c78135107e296c55d8af10b82039412f8ae9026e01ac05481010daa0dfc58485650b0904de11282c9026a20fc16582ff0d2a339c14c82b30272061c0df8137210e19a430389ad0b06151c0ef8393079602aa09bc83f1146022c2a381e4826b08940c382ff0d2a063c16582c90532339c09b80bb01b604d45368b3316ae097c344413585fe1a540c78ce7044a0b2409b80db07e602ec09c82cb05320bbc08a8259154a30f45068a0901ca129c37386ef0e4e04d40b5816d050e0ee422785fd06e9129e12f880701f9096609c8115044a04dc05d8299193a1ca4374813282f3097c8df413782720894165829905fe1a5467382590e0e04dc0bc8c371906097c05f85bb193a4714111413782721c1c08a82ff0d2a339c112829905660b241658187037e048c0c78aa50bee327439486e9094e022c09b870b0b45129e3fd869505fe228c63990870c0e122c1c986f1094e03a455045a38116151c703417982721c1c08a822505660b240c381231d9e1a5417f8ce7044a0a6416482cb0272061c15981230e0e05e40728115037e02fc61e892d0bee3274378872909161ba47d59087026e168c2ca86070ad2228c20990690116381c385c6151c1505e6919817909091c1e12c82ff0d2a339c11282990596061c0c78a6d16662d5c5a5825f017e1a268df8713208603f40738b4d085e2d1a2e0c2ff0d2a339c112829905660b241658139030e06fc2e0425985fe1a54673822505320acc16482cb0272061c0df8123031e193c18783f3090609644388a6d16662d5c060825f237e1c34459902d1656170618486070ed10966106811504b22a1c55280c708e63b4a12cc0c11da63b546708473187a1a2412f85c10fa6088c385870d040e1c1c10241bf82460bfc34a818f061e00a400b837901ae12140df86690b2a4b4c12c87fd10e6210450789c30182045463b8ed284b314341bc8485002e00a406b81230f4a0964436450d8fae264441688551076097c5d480c5133a46fa0dfc379090a005c01480d7024608342b2856b037e14343d288490fae264441688290bb606bc17780e504be225c5d447a588de3bac30fc0c701821f9a286c1bf002e00a406b850d10fe20643ed886d0bee4b4c4d485c710f5143600b802901ae0964424883b25a6171c2e888510a1e211212cc379090a005c01480d7022a3b3c12c8f171021096605f8943125217dc96989a90b8e24fa0dfc20d0ffa27fc439892f1082283c48380e50bb606bc177825f017e06f67f391be82f3))) (q (q (ReplayFast.packedGroup 6 0xca4369ce3b09f2391235cc32d064e1ad62e284ec8d5f269c28789b28d130ca41968505064e347469684f91451192e2ac8f708c9328dc51486078a2622c22e0c379065a0c9c19584ed20e916fe1c5837903ba215c2e2854a8b4708ec2cd88568b2f0e2c1bc832d004a0e0475485ff1261163e47388df0a26221a2c4c683140d158e5018a3b0cfe28da2a3c92f0cfa251a291c70f1129129e465829b1185110e2f1824f04a6178447a441f883e110c19383291c62028c1b681d9094e072c44c44a79ea6129c7a544ad80aa0ebc866400d801a0672253d1f11b1511ee1fb85548887107c0548329014e11ec25384431cdd129e6a685231ca5128e0e98bd088f700d40538d4c888702a41c58381065202840538de11ca6353401a8fc303a639b42bc8bcc87fb04ac1fe441f864e3dca1fec0390da50fc61ce89e087bf073c8fa43dd81ce09b435c85e886ff0e6c203915a86eb021422e925e8607444407d42f18e7e1d6c91e42ed82e64432174d0bf205d0b361d591d285833374278856e856f12d4634428f8022005421183f107060d42143c4b918d109762ef844284b30e4c7dd83c106d908ae65f839d067d089606e8cc122d508868578fcd07e613543b9847a83ab1f8c3b784bb0c2a48b47f141bf8bfe170c34586448367124439b9023236608dc89f41b1818a05e20d6c6050c9506062e284e682df16bc51c85e9046e22ea0b6c0bf054e088c38988ff20861ccc7ed80fc82d7039417486b481ff0f9407f82f107f903e62d7867f0bd1035612f80bf0b760ab40c040cd8d3228f2065cc7f18be05ac61a80cb04e62fc40b68299219231d406a8c8105562c0c06691ef259503561398299219231d409992ca81972fc40b680d5175a317c54e8c7f02d630d406587b1208603e460d8c7d035a03945a481b118960a7c0b78c80836316fc08b8c8105562c0a0d6c26703a604020b7c545053203e460d85bf18960a747e38b0282db31b462f8c7f02d630d406587b312061a14133831505ce0b9460d8c4b17e20adc2df86a31ec903560b58c3504e231b462f8a9d18fe032c3d989030f62410c342826701aa0a6481a85d50895035618a8fdb05ce040460d806b03a9032e62f8c6d0d0a099c4dd89b90b6631942f485b118ea05b45d688f704e2032c06a81b303ad05b613385e90b6231d42d78c810a2631f463d84c9213905ae63f8c6d18be1a148b68c7f18be31b40b68a9d02d61a1413387b3120631e40c18b4882db05ac2da868504ce45b43d587b10f6623fc821890304423f6c080806b039207645d6416b85320a9c1548bf11606320463e808912f104e623e9016826f039c3cb411d823a0c0c160413385a208aa08bc2bd051d03e61008bf118be0b0c13790c90a2a31d202fc0e909261a145bd82670e6a28ac3b5805e8187171471b4099880e120a045c3691209017e20d858b0bd1014e17f869519ce089414c82c9031e061c0458a0b0946122c02f80bb00a6026455c8a4d221e2ad204cc22505921a540458a0b09460bfc30486690aca014c166818f19ce017c06d80bb0612122c09c820d05960a64177809914be29545298a5d14b20dd40d780e90379026604c85f701862b8c07c826d04d22bd4561843b0f8503e607281371115030e2fb81790e1a04dc8878ae681332bdc8878b0680a70bfc34a818f19ce0894164805f01b602ec0458a0b09160b2c251818702720a6404c80c305de0454072805302da163c2fb86ef100e1dac20d80fd04be30e2061c6951416122c25182ff19ce030c59c910f16a1030e17f86951416182433485650612122c67385f7018605bc1438135166d030e2fb8a0b0916128c106825f01f205e4176870d01862d4c5a685db035e039c35a40c39416122c251910f135204d45a7409985fe1a540c78ce7044a0b2402f80db0176022c30483091416122c251818702720b2c14c816b0132298c53882ed0186045c8df40c384c2097453787c114c1026602f80bb0d2a022c505848b094604e40c7822505960a64177811502661b9445986eb193a05b40748aa280bf0bfc112808b0d2a282c2518609030e0c2424582c905960dec4fa84630272063c14c8ce7037e017c03580a30132030c0b581ad14da29c42388e031bee19fc5378df1018e29ac21d8a68835b045470181ad154211c455141ad822a0bbc07480530bee1bb4552416b950a2994074816a8187030c0b781ad018206c408a8e031c1612ec70041b196722cc42fb89a9166e10ec59741ad835a04545938b3905da03ec8e386d4835b380c76a84bb1da105be5998c3d022a039412c40c3817e030c07c82ed017e443c5a88179022f471c38640f9a21e2ca2061c25f017e0bbc08a80e502da43e407c409985fe1a5404586090cd215941848a0b0916128c0c38139041a063c11282cb05920a6467382cd01322b8c5298ab315da209c4118aeb15ce097c07282ef0bee1bc4887910b022e030c36a86eb20461ad40b7841f035a06c43578fd281330bfc34a808b0c1219a42b281870272063c11282cb05920a646738099157a2bcc5898a5d04be17dc09b83dc813304e4176822505921a540458a0b09460bfc30486690aca0b340c3820d031e0b2c14c8ce7035e0dfc04c8a5f14b203a41ba86ad0e4a40aa1bac2ff0d2a063c11282c919ce29540458a0b094609741ef8a4e813302641ba82691586) (ReplayFast.packedGroup 6 0x33cc32282d51979066e2e185df065a0c9c195862d130a06fc302854703363cdc14d89590cfa25ba2e0c5c1136e0b1c1c48379087611fa2e0c2250fce0b1c20f838906f21f4c3e085c108fe144415a843b13551f4e3f3841f0d060b1c452838906f21f6a112c7e7058e026c20f87d30fd6060411247eb864e13ac5118681143d1f4e19683270fa6486c4fd8685143d1f4e196832b0bbe06044fd867d14361f4c51347e98cf2265a3f3c02311960b1c3ea809b0fce1f5404d8fc68fcf05740f247db919e171c23f42c78faa0b1c01187db1326026c32682d511951f6e011809b083e0c9c2758983175e18547b742c7858e107c04d83271ede18547b542c78faa0b1c3ed809b0c9a0b5420f88e70d0a235a3edc2c70d12107a163c2c70fb50606196832703011f6e51d809b137a26da163c7d50136193416982d50b861f6419388e311d20b1c44347d9865a4af23eac0230136107c41987d50fb2214442086830cfa215442c85c30bfe190a3ecc02310661f6420f47d5804620cc20f87d510a21f6634288408fab008c41987ab0136107c196832b0bbe210433e884d10b21f4e0fe862d037d1eae1c4837909091e9633c8a368f2f0e242e392d28e4f107c00b802901ae037c21f85628dcf0bec920463f90aa214433f88408597221c28a88da856b0cb419487268047026c193832900460b2c53a863f0dce028c15a46e780460b2c04d81e68c7f0cb419480230596165c284809b14ea28a405490090f5a181c50d85c514790b2e04d88e3137a23320eec1dd12250b1e65e8f28822b378c50d40238136107c1c48379064e005c0148329031a061c0c78121022a0b0c16580d7090a008c5d980a70146161c15ac36d135d008e1c4884d10822154011867510b1045615a882106f2005c046802907120484193811517650ad600b841f0052035c16381c70dcd04561bc8029071204841968327090a0ad443088c7022a18fa377c6ef0f2e284c3398a0e8f2f19e433f8a4a8e27005c01480dd064e242c47987e51202066c3894773865a0ca42b38fc88d6b1704525867d141d030e061868994861a14507458987160de419683270d6a152a0eecbed1d3506d69358d1e81ff19fc4bf40c38d02162204dc32d065203fc0da809b0186151447381dd0d121454374c9ab0e1e2262344c1b5018603fc196832903ba145434486e90e4f159428246e9a28e22b2344c1fd083e148c33d86790a1a27fc325c32d0652178c28486fd0b2f08fc8034523865a0ca4519870f1179143619683290a46261a0eec53f03fa107c1968329142e178c28285090aca1bf411f824b144e0c8433d89828187026c0da80ff083e0cb419480c303ba14142b2850d0b2e14545118673144d165e377841e8a1b0ca419680ff036a026c0ee85050a8214242bc8565083e1ba45f4832706520db41288389065a0cac1c0810f030e12c421684470503174427641dd83ba107a061c09b036a03fc20f80c303bb28b4518867f13fd030e19683290a0a0cb4194870f0aca22d445c86731179026e0da81fd083e0e2c1bc832d064e005c01483290bbe071c06185050e1e14248898565050215e411f824b03ba215c2a985ad0b8e165c2f6832124320a6465d82b30592037c344809b111a2274325881c81370ca4193850d136e250c4eb844106da026c4084689802e00a406f8327138e24cc422864b818e37aa286c0170052037c1c481250d12110432581870cea143444189db128e26544b74689864e249c4cd8837033611cc79f464b864e0ca4220836d125e1ff404d89c28bdb264c4cb867512fd165e20f85970bda080448d45ed883e170634186771425165e45c867711790c061938f3703961c9c44c40c3836a03fc061854511bd030e07f841f1462030c519867513fd030e07f8a31036a0e2c1bc8301130e030c02985528603107c34189fe836b107c2cb80ff065a0ca45148509048e08fc12585bf0ee6262c19086fd0ac503fe07f85c10bda1e9407f85970b8217b430384f3064e286c51b898b04ee26bc0da8301048e49ac4908d1e836b107c1c58327070228ec33991bd03ae28fc12581b525a9165e1c5838122621a22180c38b064e0e0419486fd0b2e0c041608a3f0c96244a303c607146d17b62df827b1315170607f841f0f56177c2d185bf0f2e17b42e087ad143615243e1ca3b0f831a0c50147ad8a2222c23d5c0ff0ee51e962878a368ee71dcc51b479784fe16fa3b9c41f0d0a280a3b4c5e10bfe2612392c3e10dd91bae4c7850f13050896511868313f503fe39281d90dd603fc03c86ae81ff1c940ec86eb07160de447485530152233c2e385ad038e07648a3899b124e026c08787f2813701ac1938017005203d4062822501fe026c6f540ff864e0ca412f80c51df23bec73b80ff22c51cce49989c71002278c12f870a8e4b1bac39285450e6614442898a1f134e10ec28889c714460e241bc832713f611fc0e5846d1e7d1cce454850f113222d421d81c70e532234393c89d11720e241bc8327002e00a4220847f114a08943ef846d018a3bf2392c6eb11b6144444346eb8a8213cc37586b90b1d1c4e0628eda8e17031407f47078a2626ca378c46d10811bbe5218a470cea281a376c327065201e41b646eb83b246a429f841f00f226cc4db867f13451ba64d989b70ce626ea373c8eb11ce19fc46b46e5864e)) (q (ReplayFast.packedGroup 6 0x9b42f445bf84da09944c745a3856619c44bf897708da06cc3bd84bc8b231564883456381860cac19480ef22f210b2061c0c30566264a0cdc2b30336292a285c49313ed140e1c688aa836719d40d944a986d24312239c26d2391114e33a92b887370f146014317877a48da17ec2a519390b261e0901a819b170c06642c7878a140a0fdc2ff03f50ace3088052854748ac8cf427b80c6461a122c3b520cd08261b4904083630df4856418587364a2209fc3b708a504de192920681ab0cb4194870e813732f4443405381aa071c06180d500a6026c22089728137248c35c898300461fbc04d897712e610d44bd84dd026d026e21d897280a703540cd838906560e041948053049a091417f82fd05f211cc18b8a1312de220c25885c9085a251c4fb82a32545014e06a827b0642005c014809b027e0b2467382c70592005c029925b0ea1014e16480d50f2e00a415981850532066c0158017003e0794298820900a620b4418883b0b7617dc2368621106a1efc220886703621f5a029c4710952014c4dd44a9888203fc77542098336014c509418b818a443a0c2c38906f20554242413f831a066c06a813f038e0b7a09fc02911de04fc0c2409b91c6035413d832107120de41648ce7090a1c9c3cb827b004628f42df85c5109a026c50d8c7709b23c1206ac41f01aa19fc061897f083e035433f86ef0ac6014c46b4179831a210206ac19b0186263c52382ff01aa339c47340d5927e030c4c780d5055a082206ac0c3131e24fc06a818b101a05e405f8209831a21420c5c0c3031e263a0c2c2ff04110356061898f0336291c17f838900521c3445980d5101a06140c5887b0242214464e820912cd03560cd8a470652035407280e710f612a44f740d58186263c49f818d01aa21420cdc41f0c9e066c377447387160e2412782f925a10c2645c81af8a2a288a0cdc19b035e110421d8811086a283c0e389d713e6250c24880e7018a097c3b38738835f26dc0cdc6b9083e19d44fd85f5083e19d42ec80230b6e06bc220843b0ffa10d40e389c313be066c49741af883e19d44d1419b87ca082c26e84d70b2237ea061c41f061e066c32780c28337066c35c841f0f860c2452582b51462176c0e389430416096c4db843b13ae11cc4678435088216544f98811255a039c48d850b05ce06bc44b44739446144445c4309883e1a0c0cd84730d6a1f0c1848595119e168a239c19b08e6107c341832d06521ad448384a905ce277c2ee85c1038e233c387892f0b8e27fc105825b138606bc4d184410ffa039c8ba45c1883e1f0c2d186b488e7066c20f86830d6a1f0c483887308e6168e2d186b913f5168e45282b50a2227fa239c2e7083e1a0c1968329038e233c387892f0b8e27fc105825b1386176c0d789a308821ff488080e51fcd08962a0818082b70cb419486e881ff187c49480bf0fe9026e4e780c71275008e20f8023044a026c061c6b50bd9026e07f82250186177c0ad81290046026c20f838906f20cb41938017065600a42e184730b4626143168605024a121c0f1808c8b4b16944c545a383fa16942e044879bd638cc0958dfc88e7030c2e180ff02b604a404d838b06f20c9c1c0864d0c8627243e08ee681ff03fc061815b0252005c01482c6844b030c0e380c302b604a400b8029044a0b1e8e580de844b008c24382c71246264c061815b0252026c20f832d064e0cac3d592bf05b640e42e3897708e60892243c0c30b860b3e2d18768858f030c0ad812901360e241bc8327002e00a407f82c7087e121c06f82cf02b604a400b80ff0052030c163843f01be250c4eb80c70d110b1e163815b025203fc00b802901ae1eac04d8327059f3dbc20f861502b60aac1938efd0fa63812163c15b025203fc00b802901ae20444a180bf0d1103fe0e380c3883e03fc06180ff02b60b3c163841e859f03fc3f387db0faa0b3c10985cf0ed11f6e0cd80ff8046107c4c780ff0046263c3f385c10ed2172c4c185150a1e14323eac15b0252005c01487d50fb51f9e011841f0a8f151c6b040ff81fe264a3eac023083e084c2e787690faa084c2e787690a8d1f6e06f840b02b604a400b802901be1734011809b083e190c2ff85470fab1fa44bf45c183fa262a167c41f065a0c9c19586850cf60b3c2e684130a8e280c2f085ff03fa2442167c15b013617043268689059e1f4e0ad8129071200a43e08125027f04fc44f47c1864e3dac0968f128d130c9c77345c182b604a46f442cf93b6031c4a342c782520e241bc8327002e00a42a38a070bc217fc2e081fd130a17342e7848101be274c49f846f044b031c77e419b8186107a0adc2c70faa066c112916b02b614d2112c19b0fce1f5404d841f044a1a04344841f05a61f02112c19b0fce1f5404d841f059e08943e0c5cf12ea151a167c2cf11cd089620f809b064e3dbc52186171eb9066e0cd8225083e030c3f3422583361f9c20f82250c8b280c2e0c685146d089620f87e703361f5416385470bc2089404d832d065607f431685c10d0a239c0a981ea8b83281c2e085151149170619683290e1e143c4ff45478a8e284c33d8a068a8f1a1433e8a4683371f9c04d841f0b82170c0cd8547037e233c452867d1179169651f867d1405151e2ef82c7065a0cac2d1862c833717042e187d5058e089426a87e70136107c193819b0b4a) (ReplayFast.packedGroup 6 0xdb402f849902e608d40928191071200a4090841f002e01e4066843f02b61f0c2c3864b2182035c0d587bf0dfa29fa092c41f07120c9c1c080290652061c2d2854703fa215c2d9843506da090411e86050956027c092817c846b12640b9841f07120e042e18547030e12c424c841f0b86056c2a385cd06560ca4223842d04820934190863d0b0d05ce24c805f002e00a4273869b0d2e19e43428077032208d42e6863320f2079c22380ef02e61c7c410423589ce1a6c02f86790d0a01dc0c8900103fa0e24196832b070200a435782350c4e093c4a4817d024a0aec0d587be8d5f0e24014805f09ce19e40d681250f861bb434b80170d5e10bc06c871f10a2207428a88448d5f139c34b8447071212641c084ab09ce1a6c0c8805f0cf206b40d5838900520494800886320e119e634b81fd064e0ca431b862f0e7a0db42f28243237601dc0d5844689cf12641c483810d5e139c31186370c5e1bac08e8187096219e439e85e5022e32844264679802e49dc38f86788dd7005c2ef85b301f249ac93b81ab19c634c438f83f710751abe1c4802923aa04940908605030e16cc08e44e7909a017c941807900ee12643a8805f064e0cb400b832b005219242ef85c30876139c06c8a1b0e3e136469986268d1314545134685864e0ca41b6467983fa213232dc5cb065a0c9c27645b38bbe170c4c244a7894e231a046c379002e4a0c0a8808c8b630cb4193921a8b231644416829d123d1646153829b10610dbe1fb905909760dba24cc05f0dda0b3c24c868d056a163c285c5450b0d126602f86ed059e10fc0678114887f005c012801f00520ca412381fd03761922167c5c30d160b3a1ffc3890702196c25542fd8d1223aa17bc8ef11d6234c430874d11a1095619384ea849322744bb8201120108d6196832b0492095431341b98b961f0a0adc77b147d047632286a7083d045e08b8a130a16220a08bc11710e612444374117892a12644ef40f9865a0cac3e040eb863a1aa2069c3890ba24b4a068d0b92016426a067c5cb0ed1025e0fe80ce80bf26bc0fe80d100be025c067c6910ece030a04bc0d1135e017c4b989a313661a14133841f0d1a26dc04b80cf01f21ecc48180d310d631e414c82a90372249a069c0d1135e017c0c18096819f26cc4db897304ce268c342899b08da16cc3d8877f13460cac19484bd0916458204bc44b12e6268c4d98685083e1a344db832d0656025c154829f124e253c2ea9038812f268c4d989730d0a107c34689b721ea32c4435809711f9017e0fe897313460cb419389bb0cfa0bac20f80d313661a8c13380cf00be1fcc22585cd062a1cd466a8a2b0e7a17042d884e7134d017e4d189bb01d6266c219899f00be060c43540eb84ce19f42d987b3120643f2067c9a31376034c4d982670cfa07f41c4832b07020ca408b80cf133616cc3d4902302b62224493829b129e0474258886b01d60ffc4cf415b85320e241bc802b002e007c014883509020a9c14e8927119a253c2e785450359033e14c802b002e007c01480cf037220d41538926822f0cb401580170656007c014844b0b9a33542d58605129e0a6c14e892708fa20d2069c67d083e00ac00b801f00521a5c4db815b05320aac154829f119a20d4493894f0aba034c4cd8ba3022e21aa0adc67d083e1a5c4db815b0f9a240c3e387770bea3f644cd90ff04ca10fc3f9415ba282114c245849110d603bc4cf40d181a2056c0c789af03fa1da42e685c30895056e06889a3137626bc34d841f0cf203344d940d1936e0acc0688693136616bc338815b031e1fcc2e087a911660e240158017003e00a40c3818d10d620d409082fd1afe253a0adc9b7063a0aca068c9b70566034444c823502b626aa11ac235136e0acc17b89bb1346267c24889b70bea0acc33889b30d3e09ac3b980f911fa1ea417a923a846b26dc4dd85f5056619c44d1823513560bdc4d9869f04d61dcc07c88fd0f520bd439b865708a6122c077886a85ef1a743a84235936e0acc0adc7070d3a26ba068c9b7137617d415986711346070c13b89af03fa1a740ad89b30b5e034411a87a90e6e164422988fd241a21aa11ac5c1031e1fca068c9b30b5e0acc338899f09220bdc3e48a2b0ed603e48b685c1046a1abc49387f3227e23dc068899a85ef17d415986710b220bdc8b788fd10d6155c91c42f785ee12648d9450d931e1bac4c185150a191f0e19692ba8f83084c2e785aa8f7f177c92945ff8bfe170c825450f93a6272c28789c68f5712444f5447d81a611f2322c64513151e962ef85e10a8d1e5e4bd8491132d1ce639c88bc8827005c014883b01b21c7a13cc017005209e20d5c327002e0cac01481ab08251dee3d28a028ecf170c3b440cf819e173423ec327065611f42094751865a0ca435a85048ab328fc2ac8a288e731ce424a885c84a7094c123873c8a27287c2898a168e73122c24880ef11411c9e48d877314611c362458495092221fc07789f28ddf22d428788a88dd30e2c1bc90c90a951ad61c58017004a007c1c08029065233740dd856e8d13232c15488c28ceb177c2f086a08c5b28dc514850f1435188619692948b1707cc74f441b81ce1b5436e90230f66106c2c585c08c3f0aa48df45ed84ce16ca077c32b065203bc216417387120e040b984b08b8f0cb419385ad0b5e16dc2738a1e8b83))))) (q (q (q (ReplayFast.packedGroup 6 0x33601c83270652017c1f086ed06da01dc09c80530072143402f83e10dda014c03480c30d460ad4071805f00720334217850e819b014c2df805f064e0ca41b6806b00ee034c03480c30d46033401c80e4819b01a402980c30ce203340b787b105320a7c15590430eaa442c4aa883d10de182c14940d3807201a406940e380be0c9c194836d00ee014c03480c30d460fcc077844700d600e433881af0b7e038c3d8816301cb10fc45a40e38efe410c0348053018619c41958329020203ec07180e507ee10b4439848b097906be02f832706520db403b80390273203440085150fbd034e45c81af148500e6034805301861ae435486b900be0cb419384ed0ba6174427584d500d2014c061801700520ca41f085770a820db417e807701ba034c1d8803905b2414435140399ebe00e409c40d38056007c35c805f07c21bb4194806900a6030c19384eb0aee463c19684ed0ba20db403b8447084e164c2cd85d305061a8c33082570382027c0fc40398072428a066c06900a6030c33885af0b8217a413387ee80a70634193832903b60acc066869d00be0f841b68053085e10f434a806907120de424280d2845b16bc1ee40d387120e04255806b0ce200a40c3831d0146045c0908ca1107a21443eb826d08361d52066c18d00a6017c21e8069065a0c9c00b8029019a174406980d704f208b43749012845b0e2c19682c309dd033602f80cd0876014a0edc05300d2076c52181fb8876017a0edc06900a6017c0df83e10dda22e40d7832d064e0a020dfc069147506ae13687ec833720ec07f87d7018a20b2077c44723b603ba0adc255019902f605e89d710aa11bc50740bd98ee1bc441d405380d20e241bc80170052063c0c6847f01b2014c18e82b313ae204442a8a0f018211bc7754053831a0e2401481870242005c0c780d900d20de423f80bd00a6017c0c5871f0c7e107c34a884c80a706341c48029030e04846bf8017031e0364349855d00a6056a0c5c3270652029c0d5415b871200a4090837908fe275c42a896b141e21fc4ca8942817b017c1938329017a056c0bcc07706d9056e05e806907120de423f8327002e00a4194818d01b202341b6413986523d7c76c8ef31ded02360cd830f071200a4051831d031a061c090871f082605e40468990824b177c1c58389002e00a410985c9130a183c158855d031a036205ec06907120de423f819b0712005c01480a7031e0c740c6818701b2048438f841310322104046c85917462152034c0bd011a017c1f080690b62033619683290c5a1c3c08a40bd819a0b3c05e841f0b4a023408ec3e100bd02f605e85df011a0cb419586970c4e091c11d837907020f8c1b581db093a22c205ec1810b8601a40468379070206fc05e869707c61f6421d8435088228fc3a885d91406258c50d89cf101227ac514820d0bf616f426180e70922415a067c389070212ac7b08a030f5628fa05ec069083e06fc0c0808d0b4a23a435c80bd014e079c12640bd80d2193400b8029017a1572034c11d059e049420f811d0bc2023402f83e10c8a0bfc0fd8069019e1bf44b8811480d3005c1c08329048e028405481f700d1049608e85e1011a0de41c0868d0d16094c39e83e306d6005c014801f004a0ca40dd823b03b6192208ec08d06f20e0408e857d0c460f8c12981250bbe1a640c085b301f20dac21d84350882223c24e88a51122228444a888d113a1f7c39c829b03150496046811d0afa094c1bc838107c61d4409c873d0476049209cc75106f20e041f18243024b192403c81da823b023420f811d00be0f840ad411d883e023402f83e104590236308838906f20c9c00b8025070200a4194805f093208d4046841f0a8e16943d288e90d7210ec0c081fd06da071c28580770136129c06e85870a7a1bf479c8f5f06de3b62046c235024a126409c811d245602340c0824f0c461cf407c926b1ebe129c0448cc4849f126411a8139023a060402f868500f2023409285b122d63f1c126c4a701363c9a0c0c2150c0a16ca046c235027248ac24c811d024a017c196832b05aa0b4c31b86270302023403c809b19d904e6092805f065a0cac0fe86ed037204e416a82d30c4e026c678413980be0c9c194836d024a12641c48381027205fc258413980be0494094824f2002126400b832b004a007c014832902720c84216824d04a206ec2c081f7231510fe28985150a2228b2190c125093205fc08b413980be0494094824f0d2e3d8402f8077037208d409280170656009400f8029065204e4223842d048209440dd900109320e2c1c0832103da15d42c0432180be1bb409282bb2376026c7ab8f4f232e3a4215dc0891cae39948cb8dda8273173423e81390c0a3f1c253424f8dda07f41c4832707020ca431a873d0a8a14fc1b68243129201dc8dd87bf01360fcc67b8cf90eba33d211ac18d024908b606685a4824b0c9c194805f024a06ae051836c824b017c0928de9087604940b9805f09320e241bc82350356107c8d5805f093206ac20f863500f237a42e680292112093c121865b045a079c04d8cb6835706ac2a3424f87160de4196802507023aa44c28625083e26f40ad423580f210fa0d5c67102b607f44de838b06f20cb401283811d521904121824f064105ce342805e824b126402f8173083e04940c784410a8d049602f83270652) (q (ReplayFast.packedGroup 6 0x24dc1548300804b015c02f843b088200ac404893b0e16273a00fc0570bbe00ac011832d002e009400f802906521d440dd8505048e19640694057817a015c046802b00461aa415a86a2817b015c04680df00be00ac0118671064e0ca45168a31130e16bc13386a907c20db42f4806b00ee1ec4402904322161d5443b856313cd015e046805701be038c05e8987017e084c10a89370536257a05fc0df017a27fc02b802b004618bc1c4832707021cf43b485e5129228cc4f384911a4902f602b802b0046094c310408d80ae00ac0118329011a1a6c12980bd01aa13c408a40bd8056008c046869b01be28a2046c05f0056008c0468695017a451c32440bd811a0de402b802b00461a5407d85e107120cb41938017004a007c01483290a0a06ec32c8247130a047423f818d017a035c77e818f01fd023602f8327065203bc0bc80570056008c1968329011a14142bb8750811b03cc04680df100a24dc05f818d109103ce194805701be00ac0118671065a03ec2bb8505145a28c4519880513fe16bc2e087a90e6e114c0c38876811b015c06f802b004619c41968329011a03ec2bb850501e628b45188805139627fc2d785c11006040a07dc26f07160de42a882c30dd1023604680f381de015c06f805f0056008c338832d064e0ca41b6806b085e1a7c2bb8505145a28c4402822d13cd023600b802901ba03bc046817281df017c015802307c21a7a046c38906f211fc04640c381fe02f477e4057864e13ac195815b03fa015c2f1802b00460cb4061862701de017c193832907c20db405181e68187037c0ad805f0e4a040406180fb0e4d030e061815b00be1c94015832900ae008c19685050aae0ad43b986710b8e03cc3e48a2b0bd2099c28640f38056008c33880f3123a23e4175910281e700ac011867101e617d488340c382b6017c39280570ee6030a080c05f064e0ca40ad83e100ae0db403b806b0056008c19685050aae0ad43b987250ce2040445a8a43101a291c48b82690bea441c3e488072216061c43d410182b6017c392830900be0c9c194815b07c20db403b802b00461c9433885af020217a42e0826b0fbd04060ad80570ee6017c19480df07c20c9c1b6832d0a0a01dc0358557056a0404344852282031ec482187a90e6e00ac01186710bea440c8838233046e04043f240ef82b6017c39282550596239a02bc0df145a03bc51885af02b6017c39288ad04d6175c015832707c2008c338838906f20ca408b830f0d2a27fc519818d109212142388f9b1f4a34841d483d70ebe1d5c3848747040a0d242f481a905ea015c85d411781be03bc0ad805f0e4a22b41f089870402243c08b856b0b01045e01586a3004503be0ad80df145a017c39288ad03721a1a06fc0df00560c9c08b8f6e81bf03bc279805f01be1c942a0858e81bf017c8a3860681af017c00b802901be10f406b411d87160de42e685d10a9503fe07f819a822f03bc298825481f722e4100899281e722f4100899681df13cc02f862d087e1c9437740e38056008c31b83271a26345439e40d38bd62612061c8b5122e08044c740698bca0972029c559122500e601580230cb21ad2015c039005601e402f402b80be00e4015806900a6030c3548685087610d4077832d0d4a0cac2f5903907a2110433880f3139e11b440480e304ca223c26081a713d6034c4b187830bba039c106872081e700ac0df40ef8056280a072c4b50c75038e01580531315034e196832b05d60b9451f903912c503368688348807301a402980c3005619d401c832d06521aa435285eb012e142428282470cb2261204bca1b0f5a28a2015c0cd03f6038c02980cd012e177c0fe803900d2030c33885eb130a17cc01580e501a6276c4e3889d13ae25dc41d85b704c603ea069c05301a600ac072802901ea005c06c80690186033405e81fd0bbe017c2f589850be60e2404b8381086a12ac1bc847f0ce203cc2dc80ef12f627dc41e826501f70aac30940f39496215438680c11e0503be072802b03fa03342ef806900a6030c08e805f064e0ca42f589850be60db4035843501a6025c33880ef132e1e5c2d140ef84ca1d5436a86d703661ddc42c82ab1fb1039603480530186033401580bd064e0ca408e805f06da01ac21a80d30ce225fc4e18a0f13be21042dc83e5055603041fd87170b5100ae0348053019a025c061805f086a19c40bf802b01de284c50789df0e9a21ca015c06900a60cb4066809702fe00ac072911301c60922077c06900a6030c1968329019a025c069811d064e017c1b6843503fa177c2f5898502fe00ac07285050aae444c08b85f300d6038c33880ef0ca6265c45e8201123903be3e487cb100e1dfc07d83f70979039643b8a311466272c5d189fe805701a408e805f064e0ca4066843500a6030c04b838906f211fc1b6838b03fa177c2f589850c1e05fc08b8029003e034c07a80f30be601ac2f780e3007219c401584f30316027c07285530aee0af40fc81c104ae0b8c146815f017603ec36a87372046195c4ed89f714260a1444140e5864e0ca4034811d00be0db4066843500a6030c1c48097070212ac1c5817f022e027c27986710b0215d40f682bb05ed038e392805e81a701a402980c3019a025c01c867100be110421a843b10221ff440a88010ff21fd42dc846d036617d43dc84d90c39) (ReplayFast.packedGroup 6 0x13cc38486b11fc21afc85b80e902c2177402180bb07a2052c0db839f130213546bc81d300e6147410384730dba014c3d9858d19f607542e041b783b20db46be84eb036e074c5d2858700e61a748c9401f82960764117822501760f441a287890396458c87188a70eb21d7c3ab85dd03e207bc37b87090d623f8485b80e9046a0e7c4c084b309aa000c28e8207041616d413086ad11fe088c00f8299054e4074267423586da36b4275913a845f089405180bb0f1207648b190e30eb21d7c3ab875b0bba07bc37b87091fc21afc85b80e9029608bc6bc8ceb0467074c0398053040d08be0e588a702ae0e94021859d1b1e36344c0820709aa150400182a715a108960518224845b0f2406f42258f121d6436d8eb923e235e210acd5d1fde3a4a0eac7e320223fa40ea42118c3648b4522420187920802107c46102c508367b584ad1b29081601a918c84031184297816283f73ccc0c58f3083bb18d496087b6836b06d47fe41db8c82077c900815d005e15320e0c16123a106fe13782288377400475241b9879244cc4a441b58d860f6a0d9c21d0c320aba0d7c793142209cc8dd40718a3e01c203fc07f219d06a60b081ed0695005e00b8258834f005c4d640f1802e03c20cdc0171ff5063e00b90848317005c9364181802e41aa0bcc0170c0505ce00b90e882df005c7f94163802e0e4a016c0170059056e1e583f08273275439d4133889e0f4a092d11d21c904763c484db241d046e0f990f0822f185c25c92d90a71045625c8cad129a0f62081c32508a201fc3ac87570dc21c643a3811b0eea122417785fd098a1cac292410183da13cc94340ff89b2483c1eb40e582ca0392067c4db0396033a07dc017073e281207cc1310eb903ce306829480e31844964406f80661d643ab875b0db61afc19a833300e2066403740ef82560462071c03307bd037e32e82c081b30e441be902681af073c36f40d58626081a069c6c32309033e29c80030552081a066c59908d1030e4b0831312a102fe311905a817b10bc257409b841e084435540978baa09c4117408d85a246ea03cc5d107cd01de2908cda80bf165c8234057802e2924954866a80a709940b5888a80730ea406687888057171420691808053072c6c44025872a0d942bd402398021aa200fc25b0c3d005e015802300be015c00b869708761ae40144017802e16b401285310fb2007c50d4029802e00a451185bd13ad00a600b85b90b6e271a012c0570056008c01280290d161ad2014c025002e16b402b85df00560e2c1bc83270052152c69380391309009602b85df0056008c1c58379064e00947da8d2b0e7a00a42a5402580ee015c01580230d160cb4194850500a60094014805f06d6488404b40778052005c02b805f00560e2c1bc832d064e0ca42a58f9f0876141427c8a310b72272a014c0570cb6005c2d685890fb1009600b85ad00ae177c02f802b00460c9c0da8985003e286c3ec8623087628ec2dc89ce803f005c02b805f0b7a10ec4e7401780ae00ac0118017003e1a6434b898a803f015c02f802b0046007c0128693087604940c680be804b005c4c9802500ae177c02f802b00460e241bc832d064e0cac194843b0bd610d423f897712fe1a944bd83e508da40e42ee83f91f36348c690894b0ec626142fb87a1007213dc2828986804b015c02f802b00460e241bc832707021a74348897f132610ec21a847f12ee1e5c255846d1f51007e02b844100bd005e02b805f002e098c132801f0e4a1104404401f80ae017c22087de802f0c3c02b805f0056008c19380170d161a5c00f87510d6a00940148d2a804b005c012802b0046015c0c086970d16177c02f832d06561cf4313843500ee04cc0678fc70b2101de02b802b00461a2c34b8751061e007c04b4029812e014c03c9220804b015c01580230d2e238a00fc0570b8606042ef802b00461f6431180e30a9203e4253401780ae177c015802307160e2400f82130b92261401286910c1e015c02f84410876015c00b802922d60ae406c8534804b007c10980570bbe17244c285f3061e017c0158023065a0cac21a86a507fe00e481c805f00ae10ec21a80250bba0cb4194850507120de423f802b064e01dc7d68fa11a523ecc20b8419011a12d47d380a71c8902364ff895909fa13dc3d1407780be015c21d8435004a177419683290a0a0e241bc847f088200ac1938a2909f213d427d8d191f3a3e6c03b89590ffa270c17280e723e501de0158327065212d47cc80a70dc9009619683290a0a0e241bc847f00560c9c4f989bf13be279c2368f9b09f23eb200fc01f00ae017c01283e10e4a1a14035843500ee0234450402580ae017c21a89ea803f009402b802b00460c9c194805f00d617ac1b683e10b121f6400f80a1012e017c193832906da015c1f0801f00560e2c1c092210ae20772012c415061e015c02f802b004a1c9421d8077017a0234394407780be015c015802307c21a1403b8327087602fc1c583890d2207f42ef85eb130a183c1bc847f070212ac39282bd0d721ccc2a9809b175e3cf47a084b511ad02fe014801701ba0e241bc847f00560c9c061408d80be015c1f0843b00561a1403b8725061e0cb405e8225011a444c1008712817b015c015832705fa3cdc35c809a811b017c02b843b00560f8434280770e4a089439985111462))) (q (q (ReplayFast.packedGroup 6 0xcd20f8c24b09e223820e8c3f7208907061f6842c821b103c08680da836f0f440dd41a98bb2177487b4193a3da3722091d03f0cc61db206fc3470d7628d2067c4b5245d013e295820e801f013c0078e0c809f435c02740ad801a37ca04dc577176d013e0078d3f036e013c06791630f121d7c358818509aa0da4087809b0396147204dc4150bce1122027c193019e003c1a280ad0352013c020926b06d2026c04f8cb31bb62684115409b830a149c25d809f013637841e4857701bd013e8c2875f0d621d6437b876f089e12d402083690db20fcc3ae8475013e1844094818509c6135402083690db20e7481b852724d632cc6e4903f0396452c096851d1ba2372c104804f0516119c6f0860f02461a042b4818718c106a60078ef30351056e1e6820303da07047e540ad815a06dc02080cf24d6003c1b481850db2100c0e88ddf199a399c041815a83a3033c0c284d521ca1d7c35881cb242506de0078ef31c4506a604f8dd2815b064c06781a9096a003c1a28185231e06dc0568dde836f0da427c8c668353064c25a81a905e23ae20c9c00f032634fa0d4c00f1c45064e00787890eb21b6c75c8e2300b638a20c2c39d13b904766ec805b1ba5033e067800f1c59033e3c4875f0d621c243ac86f70fc6136c0e580cf0a3a080c08e8cb1040d04961d0840b251e06f2090c641199d03de854898081d3420c1d09251013e06f2056c09f1a95026e6ed809f1a8d024e2938998809f15dc31186590d4a43bc01cc31d03c1007e02a8fe10e8e024c0d490b6801f028c04e80390746013c0a380f7001e11741d4801f09020fcc2aa8e9a803f00e4235801f1cee07446a7400f801e026c50c8f351de63dc2014c1d30051003e051809b001e013c01c83a3031e051c298845d01d249fc05640e9807202047b68ef303f502b602a821523e23ca41128f728137003c0278039028e11742038184801f028c00f800f024a3bba007c039009e007c04d81b700aa00e4027814708ba0ea41eb87590eae1b6c7f0809102c20484056800f2292363a007c3a900aa0f5c3ab8fe101221d1c5ed80e909121d6c35f875921e207bc0f8832521ae003a07bc039009e026e0a38fbc801f176c03e80312102026c00780f7098e064a0dbc3a91dce48146b24125a4c63662081c44f096a1e348c240539d124164738403980721e243ad86bf003e0274051824324c6354a01cc053020600e4051820c8073015401c84fd22c617743c4875f0e121d6437b87e321e21d8417980e9075204940e584db019e081c0018cd304b60c541059014824b0ea409291ed1e51049600f8ed680a7040c09280a300a6028c0db4053808a0e7c02a803909fa458c2ee87890ebe1c243ac86f70fc643c43b082f301d21d5c03e832503aa35e40e5805309b6033c10380370006096c18a809b2029085e0518d9a8207040c092c01f00d6498c0924103842e028c6cc80a3008a0e7c00f824f0f121d6403a86f71af236546b28d8d0396003203fc0890a822b42027c223013a007c9318e730446498c1d483d70eae1d1c88a8415009e3f8403f801f023642dc0b081031e323bc2111c07f014635c404e80a30446354a123c153046f12cc7ca85490131085e0518215842a363a03fc0a300fd0406100821680ff01fc11b92631b2903961188b6480ff091c07280a30492498c6bc807f013a093203fc32507521e243ac807f0a3e498c3ab874707a228647ef90e30912366c0808d9681cb091c07280a324c6094412a8d70801b00dc098821d001a094a12ad2631af21e243ac812d015e01141d292630dee01d40e58253049e3632129c21d200509469318d7d0f121d6c35f8fef1b1d093e0a8925a849b435c6a942499ae2435c78342478146007c6b287890eb61afc7f78ed6848739c47f78d4e824b35944538ed682073b3c8308eec81cb039408183a923da08da072c103075247b4072801f1d9d039608183a9240a040c298801f07a2400407280a31a9d039608180e500aa0c940928531003e0ea41e8878921e21d643ab81ed00fe1d1c28f834909e63bb49438ef0846f007c7754103a3e202741d481030146216c6a841038752040c11b885b1e1908de00f83a908f63b3a081c0a3020508d642d8f2e82070ea4081885b1b05040e87583a9046a0ff408183d6846b359400fc01f0222007c04e8233a1b20e8c93a814f05a206f2117d14d0f69089625c81b480a70ea41eb875f0d621c243ac86f70fc6033c02941d1806a013c1d4878923123f4485187570eb607442de87470d7e44548af9156844701548758d9b0f121d5c7f08747216e41845ed81611b2e105478c42159de635e20ded24513b2218c904401f813a06f400f8ea0837b089400f8223037a430c1cf898109aa02743c4875b0d7e08543c487590fc61d7c35887090a72186c6a981d30a3a081c65882028447007c11283a5037a40dc1d281d9130213540ab8043029602742ce85410a921e243ac875f0eb61bdc38486bf04463a1c6a881d315a2081c1558bc884473fbc0e58d5515a2000c1568bc8837b028c04e8e8921ae355a00fc01f00aa02ec3c4876121e2458c3af875b01d2342c68481ef0e121afc05182331b2906de79790d71b29007e051801e80a7136c08e81cb040e000c28e8267041606f200fc22f044a007c02a83450f12458c87180390eb21d7c3ab875b03de) (ReplayFast.packedGroup 6 0x7141d79268838b3ad40818eb683372eec33b8bbc832f0d6c1ce83c50a4e44c4042822320d2152c19f833b002217341a9850120c9056e713815b1c1905f618984b912a5056e0e2820b007a02ac0cb89c124d60e840cd845b08b208dc01e8197039a09041d0819b03a6076422680630756149c0e382551c8e0b3425c875f0eae1c24358871b0406056c0f6817c84ab19042bb8ba724320c7491341c784aa1c243af82cd038d095671980d5038f071c7234241a59e07360e681970106062c7154237a1520dfa0cbc1971c19087e0e98518832f38a40e2820b007a073c0ec8197096a087c11b423b882a126a11bc1c5032e46143ab871b0ebe1ac438480330116113c25a83ab007a082c0e681d9039e018c293815b0aee391c0be81ed040505f62bb80630a4e1e9c0be8161030e150c24f8b9d0cee2eea0cbc03d041607340e281d9039e018c0cb8e23046e12ec3b28e6906b615dc5d34237839a082c01e81c503b2065c71181cf043f0d6c5d041978ada065a0e6c03d015500663b2835b00220064115412f825e1e620e2c03d1a7d05f624583cd01063f2c0b08177030e127c02b8b9d0aea19ec0be4199914e3b020b4c8a71d7d034e02580d28163059425a83d480df0c8c019804b00fa12d48c283d50eb21d6c037816702d21b6c35f911f066a44b41fa81cd038a066405840d381a63ff2106c03b09ba1e1a0cbceb90e7e4854715417580b6392a01ec09f0079051e1b187ae81ef1ebc1638429017103a601d808ba2d240f201ec0a3007901e60cb846907d647fa01ec52700f2022c0ba90b1073600f41d0837501d203dc320821f0b3607f4276854a81ef3d7c0a38e3c807b022c02e83630f5e108c2148415078a464427982c7073642c40ba800d01ee08dc01e80bf041a375c70a8e551cba395c6f784dd039612dc1dc844f07ee1f3c3a1873b0e821ac438d87710a2e126c3398474846f05d403c8f6881ef022c02e83630f5e108c214839b02ea00347af803d017e42c46eb8e151caa397472b81cb01ee37bc09d8e0101aa04bc3cc870082eb05d4045926b00ba01e4858836307361ebc2148423017e37346e98ddb1bc2083e01d84dd21160b320bac08b02ea0e84935820f043f05541e2836307362fac200420f811605d41ba83a100ba01e40e390b106c606f43d78415043e0ebc1eb87590eae1b6c38d8eb91bf2387c1078e18843f391c72084871c2238cc6fe879903961c0406a420da1620832107c16523350836512814d0276075c18d8863125505d6935808b078a017403c90b106c60e6c8c887af09e610542148423017e083c10f8175041a37320bad2a11c2e37e470f81751c31087e6e98e3f1c8e37f4720817588a205940ba420f8276388c1068e171c3e379425d91cc841b00ec10640bf878a2fac1638577119202fc151420d89ba072c3c3417d89e6146a045c00d1c92003403c8dd51c764a84709407980b6082c1ae805d22e2082c045839d11b20d7402e87af1442138c27283c517d60b1c47d80410a4e10cc955905d03ae090411d823d04ee088c03c817d221206440af862b041a008c10f8e5c81170e7451084e309ca23641f983c506ba2fac163805d0f5e23ec020852724d6088c03c90b12212446c08784290116075c13b8863032204a40af862b0046083410f820f1f1508361e285270419083e01183c50a4e1d74734821f041b02e47dd420b801a38920d9c3ab075e3b020a4c04106d2100c36c40bd8792149c2bb80bc81930e7411885d509ca2f8a01bc037043a452c37d80c8828f375c70a8e011cae37bc26e812b015e452c371871081ef04c4189861912fa1cb40d94017825e3802006c00d002e0834007809d1d3d005e00783450416083c11b8147042a076422e80850742149c07b9105121205242428409002e3d7c1188b85158e0a9c1508b9b0e5e2e3211bc08f0155083e051908300b6003c70a8e3d1bde137401d83a121be05241f98f5f066e3fdc8a5420b811e0e842938255041605cc04080aa8417003c7c08255068a003c07b820b04ba08dc107425d801e38546a28e011fde1b143da42558742003c293825502e602047134255801e015402d808f0742028c70a8e571c0238f401d906109ba1b1c37b86db066e0fcc9398f5f037a452c6f7420f801e083c7c0421383be214a107c00f1ed20154007820f20c21b2435f8f2d001e3fc46c9420f801e3c52105c12902a6351470081191bdd071e0f0927a8287053c93a810b081618d495840f78742102c0a79275021623b43df86290c6a084c22c81c7089603dc1b6400d801e3dfc106808104aa0e741078055001e00340ab9037081e26040a18f2d04161b2435f8ffd1b25082e0078d051a0e364c78a8cbf0f6a3e02006c255041a01141ce800f01460854105824f1ebe003c7748d93001a1af47f74259801a3ba212ac20d041e028c007820b1b2600cc1ef8f6884a70314539425188da2daa126c09f1d3d092e8de824a832f11a40cb83ef0059092e26884690b3213b2124c1d3039634f205bc0b7016a11a2006c0750dee0032121d29b0ae102f6049865d19ba02f2107c243041e029c12440cd82f203343234249801e3a7a05ec8af0179090e1078dce844702148558162841f027410740b9832e00b41f780b8842b074c6c941fb89ba07ea107c0a1041b003c713420b801e3cb20fdc0350caa)) (q (ReplayFast.packedGroup 6 0x3d12030ce87010e3cda021c04300ae00f46bc404380ae3cbc29383c502b60734221803d03b2010c02b8081074a41fc04480f300c246141eb83af1d21022604083a520fe49ac044406183a61d7c3ab87091fc23cc403087b51e0d018674380610aee01fa044d0ab2061010e0ad805700863cfc01a9271013a3a3a021c1cd00ae010c0448035011646143ac92710db6014a045d2711d21022676d8e8900df00c49384043839a056c02b8081074a41fc1e28043029601bc12580b7226a022425a84bb1eb502261ed875f0e1201847948087806a49c2037c14b074a010c040907f24d6149c05a80870aee01bc8c289611eb501be3ac875f0eb61b6c38486bf00c2012c4da8f2880c33a1c74b81d301a9015e01e800d00c23644030815b00ae01bc1d2818f007a00340ec808906da00cc0468f9b07be022a046c157013a05440e788a7158e39e40968e8280c3018402b806f011a00f40498da910b60ebc2b68d58812700f40ad805700de023403081d9074a063c90e8157039a093c01780931ad236bc6ba81cb097604b40a88aca8127137485191c3075e12ec6af406180ae0184046c08902b5018603783c902b6015c030824f0022024c7b540618066056c1d28527010201bc1e48163089a063c02b921d03be055c046824f0022073c8c680931d7a39dc74084bb036a258409680090eb21d6c3b786f70d7e11dc23c80610c2203148e084d50345024e8fb893c811b056c02b806f074a149c04083c902c6117c10081df02ae49ac4e091f909e614042d5863d0aa247042b384d5203217143d384a5039e111c07a80730d821ac410f406f807a056c02b921d00de36f4046929f011236a2046c03d02b6015c0378089243a36f404680e91b1d023694f8daa8117027475f406f82b6015c0378089808a093a037c15b00ae487403781cb013a047c019918d259e3b1a037c15b00ae4874019809d011649c474d405780ae01bc006803d1b2101be02b800d1eee229c0ad800d00ae07341d2806f01020804935808d008a00cc04485270792058c22f8cd7045642a40e480c3068602f4762408d914e071c7594089a4e23ab2037c1cd00ae00347bb8e9d01a63de2032c0b100dd015e0e6806500ae0f1493585270886006203cc5770125015e032842523fe00f402b81cd018e365403c81cb0186367203fcb6f172a022456882a1053a0a945c48b9f179209bc046406580ae056c01e80cd013602041d2907f24d613441e2835b17d642bc81f860d02f20fa41f98fcd211e01140ec852701ee019405f8dbd032a072c03f854116d501fe1d2855117922e54152807e832b36847b08d731ace04b43ae409b807a015c0ad80cd01020e9483f824b039a031c0e581d91b2a026c6de8194813715dc04d8bc1096a13746d540cda4d6056c06681f5032d03360e5803d00ae0734063815b019a36f40ca929f1b5106560ca8313040e1c243af83d9230a0ebc6ad41959b5e03a46e340cd878a149c2bb9131027a076404083a520fe11949358087019a36540cd85490c5e0654832419ba26a406456440cd878a149c2bb913108ce1be4317906504621404470856f05221a3c56b40c79aaa4a846cf4087878a44c409e8043016a042c83c907320ca08fc280824280af073402b83c524d6149c2218019039a06bc293815b074a020483f81cd00ae08049358093078a110c22f8425039e47fc043824309aa140496485ab2066170c2238107017305ec33284ae81270f14293913101020e9483f845f0402024c32e856f19ba14040fb85ab05f618bc35085c52591021e36f80c680f3024c45790d480af00f40ad808700f215dc05c83a500ae073404083c520fe03342688527088603cc0ec926b06b642bc7e6840d207e15041188609096606340e981c5033612e48ac8f608337066c5ce41c5a2b23d9207bc3c501ed02e6847808680f300f40ad83a500ae07340438045211e149c040907f078a076403c8067038a090a03cc3c500f218241ad856f19ba1ebc84f80f10171021e0e68087035f15dc0d74087878a149c0e6805702b602041d2907f007a076412592c921c205e423483eb23fe090c0438079038b0d340e78ba6816f05e40668469016e18bc1f4898880f30f1403c405780ae056c0e281f583ea082e09e84b283eb150481841c580ae15dc0e681af838e073c063411f9d6a3ea47d780d780960892063cf6b114e3af40618eaa811700cc26e91c3214612d425d83af1d99015e9358197007a071406384d503b2015c2e585d101ae073c7b581291591015e0e6815b01020e9483f83c50a4e44c493580c709aa065c0e2812908c600cc01e9065099223842b78057035e1524347859d0022010c86d8353046210dc0c88161023e2b5c7b0928d07562f4c755808b1d5d06be1e2852703b2035c12181cf23fe0b1c2178ac91ed5031e0ad926b032e07141e28527226202041d2907f007a4b240e6819520ca18bc2e685cf035e07640e381cf17622e240638ef51dfa030c77f41cd813a056a0e2c3c50a4e44c40ad8081074a41fc233846324d600f40e6854f23c213542e586111262076483284c911c215c42b785ff0d1e07d406b81c483eb018c8bf81f521b610bc21b8429035e095c1188282839b056c01e81d90112073c56841c789ba035a0cac3c50a02134c0ca8242838b149c898926b04464194264857103da) (ReplayFast.packedGroup 6 0x7640148bb681af003401d84b9001e017c3288e5106b631a206ac135147a13948eb405f8ce2017a067c00d1c5d01c61e380630ca20eac25c875700e2156c38d81ed09e61e9c250835680bf323c843884b01ca323201dc03b013a38ac02f803b013a389a038c3c700c612e41db86510ebe1d5c2ad879b0e3613cc7c7835706e608ea02fc0cf00be00ec338800d00e219b482f884b236e027c0bb87a701aa1e9c1db8035001e428c26a92c91c4903560078d90819f00ec338800d00e219b48db81770f4e003c7b3407180be12e4076405f80ca00ec006809d00be083c722405f801a3cd201dc03b1f0200ec338800d01aa033c328805f01ae3d7c18981f90b1603a202fc6510b1619c400680711ebe0c4c07491b700be318a074cc25210e3042038c671001a077c0ab815100e2028c21c84b7184a36dc7a682d7039207fc5e540d58076389a067c03b00cb00347c2403b801a035403280cf0146035c7b0803b062603a47488d5b0392081c4a690e480773ecc7ac8ecb1b8a00ec40f40cf80ca3a8c00680d500ca033c05180e9a1ca1d5c7f089151b2d033e7ac8fc51d9612ec1d783d90eb6028c35f912f1b89019606a84b90756019406780a301ae03a474c831307b21d7c3848e85040e07246a940e981ae0eac25c81f301d20f643af8709195a028c6c640e9a2ca245206bc153074a19040ef80e8819f019432884b901aa19c400680cf00e219441d584b907b21d7c3a98e99234e3a82067c651075612e43388071019e0f643af87570ea63f8448a885b01ae469c0518d8281af028c6bd40cf83e60eac08a8f93230a1d5c0518fe1122a367a038c3a503be03c2032c0d5001a0194753800d0146054c79a80710972049406b8d6f1b4608741898c3b037e3182038d26b001a077c1098ccb01ae14ac2948caf1221019606a800d00ca3aec1078e9480cb12e468783ab01e63dc41ec875f0e1201c40328313040e072410b40659f2e345c03280a31b4501c61d584b907b21d6436d876f064601f40ab80a301ae35bc6df92250f9e31bc06784d500e103ce03e8f431eaa0c8c8c28c6f0eb21d5c28f876f0db603cc79d8619025e492c0678f0f02620fcc9528ee281e70e940ef81570a9e3b8c26a87ce81ab03547208ddb2542386206ac0d51b9e4a8471140d5801a03cc1d584b91b9a02ac0f983d9001e1d7c3ab8e130f361c6c06a40f39e6a377c9508e4481ab0d8c06a40f18766323a076c651191d03a68f084848127024c72b40e58cda199c11e859510ad02f61c19298802b005405e40538bc2014a015c36900550376042913881ab0edc2b040d380fa2ffa00cc0190999033612f816c8197003494340c784ca05aa061c25f19bd02fe03e83588167111405981c101b9010e06580430cfa317202cc319063e043c02c40bd87da03c421640b78dce01e205ac4b71efd023602e8363209101fe02e807f06c6023204dc3c5058e2fac04640939c0239546f791251bad023684690b504ad022e5ef8bd705362f92016c0ed005900f60b8803c8113104406d407f8bca476203cccdd03ee15ca00bc0171ebd018618583070ae5014e2e6904c802f005c72a4043991e322c33d8c60807b46d484687ae801b010c0068f7502b6014c04083a520fe116c29389b1007a055c0ef815d0c82490c030829700c208f417c8d6d05c1018616f82dd04de35b201ec043007a364c021815b00a6149c4d88081031607347af807f00f2018203fc0791e2a3a7c77481191f0101e61d281bc80c33c540958ee880af40ec0724053807a010c6c9804302b6015c0ab80531e9a3b740e68e8d049e012c022806080a7056c02b8043039a093c022805280c3074479e405780863cb40308057039a010c01e821502b6011401980431ebe0e9474f912d0d7a09647bf4061a11e015e02181cd00a73da40718e9e808700340298f2b00a6056c0408043031600f4006852700ae077c56c9243005e011426a806123ba428c6d240618a4e077c92184d515b20114017921d0102062c04e81b31ef2428c75980d71f45015e029803d001a364401e800d02b6010c02981d90102062c02b81b3039e216c7bc8247001a3e441b6817d174e15dc7d14057801a056c021805324d6015c1d5885b1ece340c07d405782b6010c0298081031600347bc4053807a015c6bc815b0102149c02189b1039a015c0c581d300a601841d580791e1208bc744407983a601e2030cf41040a3a4202bc03d02b6010c040818b00ae01fc0ef8ad9008a01846c7407f82b602041d2907f0a4e010c4d8803d00ae03cc0ec818b1b1a072c029807f0aee072c0308dab02fa36ba030c85b0756365a02bc15b0086020429389b1078a062c02b81df15b20044022809d039e01840e780331eda0eac78992b71d35018610684f324e60d4c217835680af00f40ec81cd039e056c04083a520fe149c02189b101e600cc0c58053038e3d7403f857700ae44b435d8f1304323db202bceb702fa3af2029c15b24c2010e0ad804302ae015c01e81cd00a6360c6a88d63075e093c022847b1af9014e0e6805702b6010c90e8157007a093c017804500a61c548c68e8e80a7014c39f875b12c20f5c1d78e9680a749c40294043801a015c7958057007a35e402b8f2f00ae07340ad8061008501e601a918d1d0901861e2926b0a4e110c03c81d3003201840618e97010e)))) (q (q (ReplayFast.packedGroup 6 0x43c00680d5074218d4070814303ba418c04f80eb07e603c47228e411bd6374c24389f91bf903c60068d3709aa44dc19840d59c4e003404f80f11c7e391472080d51ba503c61b180f101e634dc07d8e5f08f637ca07dc36318d212d407d8dd881ab12d406a40f386c6027c09d8d3701e203cc6ed80fb83e6305a079cc6907ae12d43ab8dd91c063f8483e40f19cce0adc73040eb8c6a0e841b18cd508fe112c1c1838f08b217ac8c884c90301030e02980c3001503861d091ab063a055422d866f2345030e04f80bf801a3a7c72d8a191c91021e02e8146808f13444f8401b86b6053485080470216103c47283770682112c00d87c506a501be0a6810906d2103c46e86b3002a1112005c00b00de3dbc043800b025e01bc05f8f2901c2229c0b540bf801601bc711409b88aa059405f408780163da4037d00100de3a94092806f0136021c6cc409b824a03c403780a30756216c70d406f81e2049406183ab001601bc0ec84eb09b22f0465a80f280df002c037809b0186076427584d902b62f0424e815301fe454418e80eb0c72489c20582a30d4a14d407d40ff89b2078c5fb40c38146026e09280f100de026c06190011bc20eac8a8840b0325030e04d812501e2400406183ab240a34e2061c12501e201bc1d580ff01860d8c45f40c3801e030a07fc14f0c2203fa061d1ed1bd9026e078900100de002c941809b018638c40aa8639063a1a940f2902905b9030e0f580c31eca044c592886302fe061c904822915be2f9c1538bd88227059470540c3821e2a040618b2510c605fc0c3920915be2f9c1148169058a2f62061c10f15022fd4035816102ce12544ec8bfd1afe2f84061818d17ce204c14f829b02ad030e0878a8115be24ac18f81e904522fe40d58bd88137026c71880eb0c720504089846b021e420c27584d90a6a324c5548b0d018630fa04dc14103d62b7c04d8b25030e2f9c09a8f6505560a741538bfb17c2226c5ec413583d62f9c56f81352106383c0b4c2ab054e055e5fd8bd90c6208c209ac4e10239026e0b091e50136227c5fe849517e9026e0b091e51f9e050492c808517ea124c24a8bf317fa0054182905112560d8c18f809a824b04d47c140d18a42034208ec4eb03d62fda06ac1f301a901be08e8f8901e2055c08e806f096a0492037c0a3023a03c40ab806f06c60ada09cc1391d71055e08e8f8281c3076427580e0823b05a4005811d02ae028c0b5c1d909d603840e98bc1013a2b6a0abc15702d2002c08e80a31e52229c6c740e181c235f20b4c15701e20eac11a815701e2002c25a84eb09b232120adc4eb09b20db4638415780163da409ad001026a3a7a05ac323016a245209ac12f2126364a097c0a3023b389c08e8052825702d43cf411d823a04ac005836309d61364638412ba50604760058e2281330474069406f801e393a005c06f00160264074c00f1ef501be03780a301d104960ec8d87176d03a6005835b03b2361c5d3406f9c5a002e03780a3001501be005809901e201bc7ca83ab0fc2054c19c83d70da20492037c099001e01bc6c8809901e201bc005800f013a04ac25a81d901d104ae6d981691e8d01be0058045108601ba092c3431e3a120a08ec795092e42ca079c1cb1b1501be00580f3013203c40ec839f214201bc08e8c1481e703cc005411d83a6072c6bc4115a42e0d9c108406f9d4236540378eea81eb003c0ba40958396136c0d0400b81e2026408a800b00a7003c712400b801607945fa400b80820234087805b06ba0eac25a8cc91cc6002c11e831f04fa17bc211844b0d521a9c82a839b00a5002e04f832f023a01f402d8cc9008202340e180f51cc214845b681f30016080c04a8703091e1c6203dc40f00f503d6087836919aa017402d83c507361ebc04d84230632197c07a82a3131a079c3008bfd00c212545924115822a38c208fc4db218d045604c80f1022a0764007811f080e45440f589d116dd047e00781d91c96092460a411586b607641248ba6813302647c140fba0a20b6a07ac6270545026608a821503b203ec08f846b02a63e54203809909aa2ec407a86110982479c29c877d0f1e28ac3a785ed0a39047e7c381d9042a2dbc0f180f503b208545b7829902a20c745688b9f1efe047c2388bb117920afc1688b9517120b9412d83150e6a28ac8b68bc70876249207dc115042a076407d411f88de11b456882d5179103ae31c80ea8233166494e4115814603de1b481e517dd01ee1b4807b095103d60ec8215176d038626d914e812f03d4070407b808223641a083770f8a23ea013c6b7012e01ea00ac027002903c67c0811501e204647d880f71b8504660788115023202747b68d9721263a8a08cc115015603c404780d681f707945b740f181f63e0408a800f03b203c404e81191b6a06647a440fb9f0204540ec80f101f604661ad8ba6822b028c71540fb801e393207bd001006a49c476440f386b63f3485792790992403a078c1d303963612076d2170dfe000a06bce412002376a06ac1f91839031e0638730817f42cc05ac6cd017d017e014803b0ce2003405a80d70ca2017c425805b03b208545e5405f801a19c402f803b073a03543338609140103a60e98bb681ab19c464d86830cfe318c06a8c98816b035c3288029001a02d402f40d780ca00a600684b900be194406b800d0146) (q (ReplayFast.packedGroup 6 0x49bc74e4047801e3894002c3d1001a00141d08089009a011c0ae81db0c821cfc4fa875b00f20f5a023c3d1001a02240238079009a01a4002803502a6013c1eb8fd10eb21d7c3ad83f30dee1c2435f87051e6a44bc045404f809a00140a98069006a0f4400683d700e23f42023c04d000a49ac1e8800d074202041e1845702c614a4027815324fe140c4a4804680e30fcc3ac875b0dee1afc0388f3481130274026c04d00d301a49378088811707247fe820700e600240ce80c51cea0c4c73f4069813a01a2038c1c91ffa025c039406987a200141d689c1078e018c87280351fa20fcc935800d00d238ac0388e310e0a022c8294005800a02341e8800d01260ebc753409387ae1d6c35f83d1001a024c8978f3481270034753408da4de0014044d01f1d090016002809d009b0f440674005875a43943ac875f0eb61bdc38486bf000a0a6465a80351fa2027471483f71c1a07247fe8073040e0024026826501fa067420e86d6800b001404e8e20800b022404e80048117074c0f691e8800b43943af87091c5225741d680351fa20fd4872875b0d7e1d6436d8cb50b7a1d5c191831109ae1e447588e2b000a01343ff84b5089e04fc36a81a919710226872875f0f360eb413d408787a2003401f407f875e0eac6ad407b87920f0c7614047885606c200ec047003901d61ad8b6680df00cc0188ede80d30e841e3808308ae013c0b18529084a2444869850280cb101c421835b06fe0a3c27184e5080e0e7403490e72151018601685650bde46b2014c02900c1011e5f5839d09ca011a013c35b004e1d92030c35b07861d942128fd717d60044033904f0a0e0cfc2d0837b128212ac0bd86692452041c4784019873a0d6c00c405d914e3cca02cc8a71e55011e83b8222808340741a1401987862fac00c403f801e3df2014c3c900520d6c5f54037801e3a72014c35b058e0f142128fd70172140408381230e89006e1e2839f01020d6c7e690af17d604642e8900f0036011a013cfd700ce413a00dc35b215e3f341cf80811fae08049424017801a3dba003c059007e01941ae805d0036001c00b802d063a01040468029001a18dc9598185004e15044a2803705b100a600b802d000e00a42c0401b80360166858803f8146018200dc00700ca0da40379091003500de82889e92469001e04f8006804712d4099400780ca0da4020801703fa00b400380a3011a42c401f8023001a0e740c2908f0db203242a0853f128a48d42188e210386016c1b48041006e016471487030e1201d437b875f230a02b470c4023807e01940038369021e005c0168cd503fa16041638087085223241e288fb06d20b1c8588041011a028c02d810f00f607ac08281d70bde112c011840d035a38840458e29096a399470c80391be500de351905122b1001e0328369008200fc03f800d030a1b6484884d507e6028c07a8361001e37547288e351bda384c0f98131039600dc00390ca80ff00fc00b802d00ca028c07a800f1c9e38d4709803900fe37b202cc10f19aa0c3c45b805880ff12a4348916b081e40dc1b4810f00820434059817f258901e61d5809280cb028c71180a3013e389c70692a11b9d00a60fe83c506c646442b285670051017e0f98e2e807723243514039843a072c26d80ec805b161c0068584805301741b187af0bca10a416388c908460f141a9839b0c4e008c2f585ef0b5601fc0eb8289144a0c3429a817f05b5005e01d805b00be00ec0168039002e0d7405190b1005201e472f405f807200b400b80a32162017a01dc039005a005c858803a80bf017c72b40398146014c126802d00ca28647ba402d814603dc051802d1c8600b401f90011c364a846ee402d9c4600b401f801700c242c41b18039050e035a01cc363216219c41d7803900f312ec63440399c5200e48f68c69097237ca030c053007d00b6016803f002e38cc0078e3b216239041d59293022d00fe0518e26807305340878089007e102c8ef40178146005c01c800f21623892016c4d9023900761a8801d0059005e0518039002e027c85880be802f005c01c90b1013e39646eb8e491cb600ae0f987ba802f00e404f83c90372005c7c38d050cba3dfc3c080d900f1005e01c81b92162027c7c38017063a47ac2f58d050056018200fc3b5003d01866eb82451c9100ae1c691fb13d9005e01c8f870fa2005c05d846b02be00e472e81e71ebe11ac0dc83c9013e1974015852f0a5a01841be804106d20cf481f901715c1018604f83c90cba00ac1c68785072211ac1d38187020100ae03c80b700c224aa00bcee908d600e400b803f2162043c1b49037081e12a41a0837d018600ac1168856802f00e420281b90792043c04f8f870cba005c18e814d12562314044817b13da01e200bc0391f0e0e9c4ad810f091601ac00b81e701aa05fc0c68785071e040206acadd14a20c0c25f40c3807e09d413f82e88113089c0444039814600e2049c3af248d00e600580c31c620da41ce9037013e016c087800d19aa00e41e7809324d6003c1048e4b1baa37b47268e511bfe07cc8924093873a40dc02d800d1bae331472d81f30412024a01cc369021e335402086d9030a13942718149073a4aac02e894506aa46442188385070e49542d586230aa200e435440c38186391c04f8e5d1bc24a8470f40c38186002c713926b06c6) (ReplayFast.packedGroup 6 0x11c031807100061bd4391402181b20084042c35b00d1008606c839f215e100c2068069078a2fac651808513e2419401680208203003405880d90202009c11c8103027a001c1da823900e2024c0e980311fda2f4c35e86c102c21f8c3848207061e064421e834309aa076429c86111591040e031800703b20ed403880930062074c51a8bd317421aec24987472229040606c890900dd03fe1e48463129205ba07ec03101bd03c630a8e308157023c00380aa81b303c405480a7078203f412480ff1c863504708852701b20e640198dc1225a271471d40ff81e202a40538249078203fc29380d9073237048a28101006a44b435d89d503f6384a080cd3d0272350a07fc0f1014e38b407ec0f1014e388c07880a9014e424c69f40f1800e003405880f100e103ee0538e2c81f3029c07940f78152001a07ac0a9014e34fa010c501004103ce003807081e3424c03240ed876a0c9403e86f30a3e275204bc007012d03ae1cb817281d3136c7fe89cd242d038616081f121d902f601980311bc9006638e8018812b001c04a401987760062010c38d01790056010801481bb0b2400640d98af2003206bcbeb01b9034e1dd80d2818f0c94095844d018d03560bc8642819f0e541f189a118d605e449c86430b9a32aa066c0350945032626c87e30db6032491840018a423c447ff800123321e2a064c3310c2248fa004c1cb001200045b64009839607cc00440c78a4207cc02a879f0abe1b24327874b17ba12aa002c005042903160028f208187001496340bf800a3d7a05dc005198502e60028e5a816f001466340b3800a3512058c0051f0502b60028e54813f00146984099800a3efa04bc0051b7102560028da6812700147744091800a3c02046c0051ad5022e0028dee811300147d34087800a36ea041c0051f8102060028ed080ff001478a407b800a3c8a03cc0051e1501d60028f1e80e700146bb4071800a364a037c0051efd01a60028f7480cb00147b44063800a3e02030c0051d3d01760028f8480b300146d84057800a3922029c0051f6d01460028db6809f00147a7404d800a3602023c0051e59010e0028f4c807f001476e4037800a3d4200ec0051c7900265b68203001200743814027800a389a00ec6f70129005e70d81cb0405001600283d1000d003e3288022800b003c002801d1b1d003e00b800f003a3642011c5810015005e01b801d004634fc0228843002d00667f08098802f005c00e8d97096a365200bc017003a01fc1ec87571fc21d7c38487590dee1f8c01f80271b2e329465480191af2136c0e590110006081c101825b05ce07bc18a87350d9e01440b38090807f00746a94037803a329c0144027803a3652011c09d1a7e0076011801d008d008e011800f003a3892011c01d07a202ac0e9801d002e14c41e889a506b6457493c842900460b1c8bf915d084610a493c89c103b224d40fe802d0ace23243d38177236a01840f58b66804716042cf800b174e19c442f8fd50cda09dc13f8042803b008c00780590046003c00e4023806e009c4538022806f027401380051d35009e0228843006e074c01380170a620f440ec839f078a0d6c8508fcd215e0b1c5f5893520de407480781fd005a2e145d584c9003619c42dd912b069e04f44648433158e2e6c0668a78806f074c1cf8045013a005c14c8037075e44a445383d703de3cbc6778ceb0eb21d7c3ab875b03aa1c247f086bf040e446403980c7242100de00b8ea11d0a334401b918500523a8a01bc75b0d7e1d6437b81d30066047a013c027013a003c00b803f0a4243943ac87570fc63f8448a8fdd1d15009e04e8027009e00147b84027813a01141cf835b067e009c1e880170a62160400581d903a600dc25c8bb6806f3e3479881c9233a3a8a011c0051e51006600b83d90eb21dbc3f18114802f003c00c80171b21006600b80e9001e005c1e8800d1efa006400b804c803b027474e401980a6005e00c80171b31006600b8019006e498400e4019806e005c935801900463654022824f06b6423c85783f31b2e363407c8d648033006400e4037802e34fa011c017003b00146c74017802e007402e8ea4802f005c011926100ad008e00e801700ae49ac1ad908f00320f440068fcd03b2074c022824f174e150429d820b096600dc094802280af1fc400ec09d002e00740f281d303b201d200ec01724d60f440068057008a007202bc01724d6015c0328e2880af07640e98057002e0d6c5d084b51c5500761ad915d0846423c1ce8063078e020c00e833e80af269400b404f800a43943ab8fe1122a3a6a00bc005009e0f4400b8f2903923dc48ce8e9a809f0274023c0051c4500de01b8875008e01bc5e88f54808f012c058811b1e1d00de43a8f591dc200c45e8402387a2003403c80371d22008c747403787a2003403c903b046200dc0118e7b1d5e087402b40238046094408140379ec2499c73e4005806e00141b84037808e001601a9271000a0f448008035009e01a401b917d07563a8a01bc3d12002003c03d807107a2400401b4071806a10940ac84d903a601248fe4069800a06da027c04f000a0f448008068809f013c038406980d2354a038c04700d300141e8926f224206ea027c1f3232d011e6cc800587a200340028d9b000a407c6bc4005808e00140434047800a011c026c09d001e))) (q (q (ReplayFast.packedGroup 6 0x3892007c001000a38aa006c001000a000c02d800d1cce351c64f8e18801b016c000800300264a0405c80b3005e015a003c001000a390400e8017000639140548d4100ee13cc01086d2800300340008007014e25b404a40079826001a006c0a7000e005c00092a707e6034405190930099001e00680a70002000c003400d8006017400b90930019000600280031f1a003c94b8015000a00040528daa8003000400b4015800a000c7c68005193e3cc2007c00500c5002e1af801522f5002602a87bd01921d22003c96d0111001600280a7000d001600280030036002c041814f0c220062003c007002e012c0ac800700d60014004800f252200b2007c0050012002e00380170a420094328848b0045002600180b925223912003c0050036001c9488009015a016c0594009881e4a4400d808f200a01440888232800f001400b800301f203cc0218145015235046a58d3b0646026a002c009014e005c298848b0006002c002800f002e1e543ce86cd000d0016001800b000a01ec02587b50d921afc7fe8036801700242458017000614c4014803101ee160c00580330746437c1f9805d01ee005c290865101a200940264033802e000c00d80328063122c00b80030a62160c005801b01ee005c00180310067020c0288521007900c648480648053122c33880170047000c29880228033000c02e80170a6e00643c54009801202aa008cd43193e384a004c00900522864712400981ee010c8bd848b002e000c298857f0012352c8498e45080e24248a880408013005c07b801109e601dc0048d3c802307cc00b8521000614c4021917b0afe03dc0fe835f077a2fac1dc807d011e0c5c1a7912b0022012403388430abe3fd4464864f0d8e469401683230e3212340f381f9179d00b66098d40802f00e401680a9002e00b401f8043239e46c40548003007609240188d4b1c12399c01983b9256d00c601f8043005a02a409080308087006c71440419c72352c6fa8e0901de399a01fc08f005a02a4001824903b2017c0fc81e116c5007e0258055003d00ee02380a71c190036052800c8037006c01cc0a70059006e01680a9007234fc849801b1c4500e601c8e2c803700e400d80179a92000c73581f3122a1b2c3848016803700a400d8d3f007e38ac0168365077a2fac2278521072a01dc01280d309e6193c328878b069e0c5c8958dc10022019c0fe9173067e10c426a85330c2200ec718403f9c4a4514715844f00fa04dc3638ff48073000c01c801b1c5500c60188e22807b19440124039805a03dc717808f03e600e42be81d9049207e45be403981ee122c7178e310ca212dc0ec8249177a0394425908717722eec3408b9c8063033469f402f8be22452003c1f3122a41ec0038072803f02cc85880568037007c0018031005e006a018c0f7003e01c2017c0350946038c01b401f814e006c00f8035094600a60018e2e803f02a469f401b805a02a40538d3f003e00b4053801b03fa00a40178e25000600c492b86c88063017c7e9402f803e00b400d81fd0052029c00192911c3a074c05e90a71c2500b6079800318260172012c04b03e6157a010c35f1fad007e71180a700c9006e1ca8365255d004e1b28a1508ae0e5c2038bd51dca425400985cb0996069a00ac1fd249a3f5c8b3801502f61de49144015a49a459c21281830fb900360018d9a800b001c043400381b2000c1b280dd01f6000c06c83c1014e0d9406e81e5015207641ca83e3000a0094124888516d60054714800d081a03540788b70802b0d94075840724462f54296909c801b32ac5b485a708da24e45b8400581b2000c01283650782029c00280dd1c5238ac7188615096e033a002c00301b20e541e0836507c6029c05480252522101c77281d9049200bc002804b1bce03742038bd50b4e003446a81eb20de120c5b48b650312094a006c40717aa135406e8ccf02aa18440f2853916d22b043c780c100d9001607a8003801a02c400680d9000e0054013839f12da000c20784050216052c48690f30f7e12cc06d81d9000a086c2e984e913da132406581ed00362b241688040803700140288043033e080a001c015004e03644b6801b0792001c001807100fe11440498ca303a600c40148069225a037c35d838d003d006e1e4800701b2024404f8051006200a402980df146a0e3435d801b13a9007e1e480ed0037007c32e802c802b0364055839f0036103c085814b2142237406d8015004245ac223402181b2006c003814b081e042c00284b303b200f406d806f05a22b2200dc0070006036401e801b017e008406280c30072013c0468045007d013e30d800704420d6c02c8097009e011602580e88073020401c80788037001c06c803d000600340a8806f008a01d40fe801b0126018c02cc12d015e3f7c60c805880eb07640028ad1025a024a022c00300fd00860108074807b0114006840702a6210c8108fb9096606942419203005a0382010c091013203bc028400381b2242400680030792049c88b8421000e00841cf813d041603fc176800503b2078c20682bf159201ba010c00700060f2423188c101b208e4045805701fa02ca001c10101b2009c042800d004219c400581fd01b20e7c09e8007215e3f34201840d09aa076403483c5058e2fac06b8005085210c421988c90322058401e82830436) (ReplayFast.packedGroup 2 0x3c00283bf018d0016004800f002e00340038001000a000c05c80b70176007c059852103e6157c7fa8035016a01dc32785f90d8e1b248b386db0d7e1d2c02b8a1d17b613fc199833501ce0f9426f8fea8013003c00b8001000642c400480b90056015a004c001000638bc00780172162003400380090002)) (q (ReplayFast.packedGroup 1 0x29c0008dce80070184000c0390086005c0018001001a001c0048005228a00440ac8d4a800b003c22b8005077e2524001800a802300240008011002e) (ReplayFast.packedGroup 0 0x3000a0002001c003000b028404e80268003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26314 : (runProg 6 (evenMask 217) (s26314,get4 s26314 0) p26314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h24 h36 h38 h52 h56 h72 h80 h82 h85 h88 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1206 24),(R (R Z4658 u56 56) u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2144 108),(R Z5507 u22 22),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z3136 121),(R Z6924 u6 6),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4250,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1430 91),(R (R Z4962 u22 22) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2377 u112 112),(R Z5788 u36 36),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3277,Z7058,Z3277,Z3277⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4388,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1590 91),Z5136,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,(R (R Z6414 u21 21) u85 85),Z2632,Z2632⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z806 80),Z4530,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 Z1894 101),Z5339,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6798 u82 82),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,⟨Z3763,(R (R Z7607 u21 21) u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4132 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1329,Z4686,Z1329,Z1329⟩,⟨(R u108 Z2197 108),Z5578,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3183,(R (R (R Z6960 u6 6) u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4284,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1506,(R Z5029 u112 112),Z1506,Z1506⟩,⟨Z2407,Z5963,Z2407,Z2407⟩,⟨Z3312,(R (R Z7101 u21 21) u85 85),Z3312,Z3312⟩⟩,⟨⟨Z666,Z4426,Z666,Z666⟩,⟨(R Z1654 u88 88),Z5205,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u37 Z2703 37),Z6545,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3579,Z7372,Z3579,Z3579⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4562 u36 36) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1939 101),(R (R Z5375 u36 36) u112 112),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2939 121),Z6833,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3833,Z7739,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4164 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1381 91),Z4722,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),Z5644,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3204,(R Z6996 u6 6),Z3204,Z3204⟩⟩,⟨⟨Z472,(R Z4318 u22 22),Z472,Z472⟩,⟨Z1536,(R Z5073 u22 22),Z1536,Z1536⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z6066 u6 6),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3357,Z7140,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z701 80),Z4462,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1762,Z5253,Z1762,Z1762⟩,⟨Z2792,(R Z6721 u6 6),Z2792,Z2792⟩,⟨Z3637,(R Z7526 u82 82),Z3637,Z3637⟩⟩,⟨⟨Z985,(R Z4594 u112 112),Z985,Z985⟩,⟨(R u101 Z1987 101),(R Z5404 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2956 57),Z6873,(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨Z3879,Z7806,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4196 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1398 27),Z4921,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R (R Z5734 u56 56) u112 112),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3247,(R Z7025 u6 6),Z3247,Z3247⟩⟩,⟨⟨Z511,(R (R Z4354 u22 22) u56 56),Z511,Z511⟩,⟨Z1552,(R Z5100 u22 22),Z1552,Z1552⟩,⟨Z2560,Z6171,Z2560,Z2560⟩,⟨Z3443,(R Z7210 u82 82),Z3443,Z3443⟩⟩,⟨⟨Z724,(R Z4498 u56 56),Z724,Z724⟩,⟨Z1851,Z5310,Z1851,Z1851⟩,⟨(R Z2831 u56 56),Z6748,(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3696,(R (R Z7583 u21 21) u85 85),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z4626,(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨(R u72 Z2056 72),(R (R Z5450 u22 22) u56 56),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6900 u6 6),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4062 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4108 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1254,(R Z4665 u112 112),Z1254,Z1254⟩,⟨(R u108 Z2155 108),(R Z5525 u112 112),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3143 121),(R Z6930 u6 6),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4258,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1477,Z4986,Z1477,Z1477⟩,⟨(R Z2381 u112 112),(R Z5844 u112 112),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨(R Z3288 u56 56),(R Z7085 u82 82),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u80 Z602 80),Z4398,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1597 91),(R Z5173 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u116 116),(R (R Z6425 u21 21) u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3550,(R Z7310 u82 82),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4538 u56 56),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1898 101),(R Z5348 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2915 57),(R Z6804 u82 82),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3809,(R (R Z7620 u21 21) u85 85),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1354 u82 82),(R Z4696 u56 56),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2205 108),Z5589,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3192,(R (R (R Z6965 u6 6) u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4292,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1513,(R Z5043 u56 56),Z1513,Z1513⟩,⟨Z2427,(R (R Z5979 u21 21) u85 85),Z2427,Z2427⟩,⟨(R Z3316 u112 112),(R (R Z7106 u21 21) u85 85),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z671,Z4436,Z671,Z671⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5227,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2732 101),Z6561,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3595,(R (R (R Z7491 u21 21) u82 82) u85 85),Z3595,Z3595⟩⟩,⟨⟨(R u27 Z941 27),(R Z4570 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1959 37),(R Z5379 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2943 121),Z6842,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3858,Z7754,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,Z4172,Z88,Z88⟩,⟨(R u91 Z1385 91),Z4730,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z5669 u36 36),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3208,(R Z7001 u6 6),Z3208,Z3208⟩⟩,⟨⟨Z484,(R Z4326 u22 22),Z484,Z484⟩,⟨Z1540,Z5079,Z1540,Z1540⟩,⟨(R u121 Z2516 121),(R Z6078 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3385,Z7164,Z3385,Z3385⟩⟩,⟨⟨Z707,Z4470,Z707,Z707⟩,⟨(R Z1788 u36 36),(R Z5276 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2797,(R Z6728 u6 6),Z2797,Z2797⟩,⟨Z3644,(R Z7534 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u24 Z1001 24),Z4602,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1998 101),(R Z5413 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2976 121),(R Z6884 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3883⟩⟩,⟨⟨⟨Z139,(R Z4214 u36 36),Z139,Z139⟩,⟨(R u27 Z1402 27),(R Z4927 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,(R (R (R Z5770 u36 36) u56 56) u112 112),Z2325,Z2325⟩,⟨Z3259,(R Z7030 u6 6),Z3259,Z3259⟩⟩,⟨⟨(R u27 Z531 27),(R Z4362 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1559 27),(R Z5108 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2589 u82 82) u116 116),Z6256,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3456,(R (R Z7219 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z744,Z4506,Z744,Z744⟩,⟨(R u108 Z1859 108),(R Z5318 u22 22),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2840,Z6754,Z2840,Z2840⟩,⟨Z3718,(R (R Z7589 u21 21) u85 85),Z3718,Z3718⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z4634 u56 56),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u121 Z2096 121),(R Z5461 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3075 u44 44),(R Z6906 u6 6),(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4670 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2159 108),(R Z5538 u56 56),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3158,(R (R Z6949 u6 6) u82 82),Z3158,Z3158⟩⟩,⟨⟨(R Z322 u8 8),Z4268,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1495 u85 85),Z4994,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2388,Z5854,Z2388,Z2388⟩,⟨Z3295,(R Z7090 u82 82),Z3295,Z3295⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4406 u56 56),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u24 Z1617 24),Z5184,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u52 Z2651 52),(R (R Z6442 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3566,(R (R Z7321 u21 21) u85 85),Z3566,Z3566⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4546,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u101 Z1903 101),Z5357,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2929 57),(R (R Z6809 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3816,Z7688,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4144,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1358 u82 82),Z4704,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2252 108),Z5595,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3196,(R (R (R Z6970 u6 6) u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z429,(R Z4300 u56 56),Z429,Z429⟩,⟨Z1527,Z5057,Z1527,Z1527⟩,⟨(R Z2432 u112 112),(R Z6030 u6 6),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3326,Z7127,Z3326,Z3326⟩⟩,⟨⟨Z690,Z4446,Z690,Z690⟩,⟨(R (R Z1733 u36 36) u38 38),Z5238,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2753,Z6606,Z2753,Z2753⟩,⟨Z3614,(R (R (R Z7496 u21 21) u82 82) u85 85),Z3614,Z3614⟩⟩,⟨⟨(R u27 Z956 27),(R Z4578 u36 36),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u37 Z1969 37),(R Z5386 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2948 57),Z6848,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3863,Z7760,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4180,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1390 91),(R Z4906 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),(R Z5688 u112 112),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3219,(R Z7007 u6 6),Z3219,Z3219⟩⟩,⟨⟨Z501,(R Z4336 u22 22),Z501,Z501⟩,⟨Z1544,(R Z5084 u56 56),Z1544,Z1544⟩,⟨(R u121 Z2532 121),(R (R Z6118 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3413,Z7180,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z711 80),Z4478,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1813,Z5290,Z1813,Z1813⟩,⟨Z2803,(R Z6734 u82 82),Z2803,Z2803⟩,⟨Z3663,(R Z7544 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u24 Z1006 24),Z4610,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2011,(R Z5426 u22 22),Z2011,Z2011⟩,⟨(R u121 Z2980 121),(R Z6890 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3891⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4226 u112 112),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1422 91),Z4935,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R (R Z5775 u36 36) u56 56),Z2345,Z2345⟩,⟨Z3264,(R Z7039 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z558 91),Z4370,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1566 27),(R Z5120 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z6352 u21 21) u82 82) u85 85),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3465,(R (R Z7225 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u80 Z753 80),(R Z4514 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 Z1880 37),(R Z5325 u22 22),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2855,(R (R Z6766 u21 21) u85 85),Z2855,Z2855⟩,⟨Z3746,(R (R Z7595 u21 21) u85 85),Z3746,Z3746⟩⟩,⟨⟨(R u24 Z1156 24),Z4642,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2112,(R (R Z5472 u22 22) u36 36),Z2112,Z2112⟩,⟨(R Z3100 u116 116),(R Z6911 u6 6),(R Z3100 u116 116),(R Z3100 u116 116)⟩,(R Z4082 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4678 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2188,(R Z5548 u36 36),Z2188,Z2188⟩,⟨Z3174,(R (R Z6954 u6 6) u82 82),Z3174,Z3174⟩⟩,⟨⟨Z352,(R Z4276 u36 36),Z352,Z352⟩,⟨Z1500,Z5000,Z1500,Z1500⟩,⟨Z2401,(R Z5870 u56 56),Z2401,Z2401⟩,⟨Z3303,(R (R Z7096 u21 21) u85 85),Z3303,Z3303⟩⟩,⟨⟨Z640,Z4414,Z640,Z640⟩,⟨(R u80 Z1642 80),Z5196,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z6533,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3574,(R (R Z7331 u21 21) u85 85),Z3574,Z3574⟩⟩,⟨⟨Z887,(R Z4554 u36 36),Z887,Z887⟩,⟨(R u101 Z1934 101),Z5361,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2933 121),(R (R Z6815 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3823,Z7733,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4154,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1377 27),(R Z4714 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2259 108),Z5630,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3200,(R Z6990 u6 6),Z3200,Z3200⟩⟩,⟨⟨Z455,Z4308,Z455,Z455⟩,⟨Z1532,Z5065,Z1532,Z1532⟩,⟨Z2443,(R (R (R Z6049 u6 6) u21 21) u85 85),Z2443,Z2443⟩,⟨Z3341,Z7134,Z3341,Z3341⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R Z4454 u56 56),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1752,Z5245,Z1752,Z1752⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6713 u6 6),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3620,(R Z7516 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u91 Z971 91),(R Z4586 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1973 37),(R Z5400 u112 112),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2952 57),Z6858,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3873,Z7771,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1394,Z4913,Z1394,Z1394⟩,⟨(R u101 Z2307 101),Z5700,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3239,(R Z7013 u6 6),Z3239,Z3239⟩⟩,⟨⟨Z507,(R Z4346 u22 22),Z507,Z507⟩,⟨Z1548,(R Z5090 u22 22),Z1548,Z1548⟩,⟨(R u52 Z2553 52),Z6138,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3434,(R Z7204 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z715,(R Z4488 u112 112),Z715,Z715⟩,⟨Z1845,Z5298,Z1845,Z1845⟩,⟨Z2824,Z6742,Z2824,Z2824⟩,⟨Z3690,(R Z7559 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u88 88) u116 116),Z4618,(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R (R Z1038 u82 82) u88 88) u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5439 u22 22) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6895 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4054⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4242,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1426 91),(R Z4942 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R Z5780 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3270,Z7044,Z3270,Z3270⟩⟩,⟨⟨(R Z586 u16 16),Z4380,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1580 91),(R Z5128 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2600 52),(R Z6384 u82 82),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3491,Z7248,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z759 80),Z4522,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 Z1890 101),Z5334,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2888,(R (R (R Z6793 u21 21) u82 82) u85 85),Z2888,Z2888⟩,⟨Z3756,(R (R Z7600 u21 21) u85 85),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R Z4650 u112 112),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2138 u44 44),(R (R Z5503 u22 22) u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z3117 57),(R (R Z6918 u6 6) u82 82),(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4102,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R Z4660 u56 56) u112 112),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2145 108),(R Z5508 u22 22),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3137 121),(R Z6926 u6 6),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4252,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1446,Z4979,Z1446,Z1446⟩,⟨(R Z2378 u112 112),(R Z5800 u112 112),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3280,Z7059,Z3280,Z3280⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4390,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1591 91),(R Z5156 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,(R (R Z6416 u21 21) u85 85),Z2639,Z2639⟩,⟨Z3546,Z7278,Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4532,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1895 101),Z5340,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2909 u88 88),(R Z6800 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3764,(R (R Z7609 u21 21) u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4133,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1330,Z4688,Z1330,Z1330⟩,⟨(R u108 Z2198 108),Z5579,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3186,(R (R (R Z6961 u6 6) u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4286 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1507,Z5034,Z1507,Z1507⟩,⟨Z2420,(R Z5974 u82 82),Z2420,Z2420⟩,⟨(R Z3313 u112 112),(R (R Z7102 u21 21) u85 85),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z668,Z4428,Z668,Z668⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5206,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2714 37),Z6546,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3589,Z7375,Z3589,Z3589⟩⟩,⟨⟨Z907,(R (R Z4564 u36 36) u112 112),Z907,Z907⟩,⟨(R u101 Z1940 101),(R Z5376 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2940 121),Z6837,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3835,Z7740,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4166,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1382 91),Z4724,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2270 108) u112 112),Z5645,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3205,(R Z6998 u6 6),Z3205,Z3205⟩⟩,⟨⟨Z473,(R Z4320 u22 22),Z473,Z473⟩,⟨Z1537,Z5075,Z1537,Z1537⟩,⟨(R u57 Z2490 57),(R Z6069 u6 6),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3359,Z7143,Z3359,Z3359⟩⟩,⟨⟨Z702,Z4464,Z702,Z702⟩,⟨Z1763,Z5255,Z1763,Z1763⟩,⟨Z2793,(R Z6722 u6 6),Z2793,Z2793⟩,⟨Z3639,(R Z7529 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z989,(R Z4596 u112 112),Z989,Z989⟩,⟨(R u101 Z1995 101),Z5406,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2973 121),Z6875,(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨Z3880,Z7810,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4198,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1399 27),Z4923,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R Z5749 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3251,(R Z7026 u6 6),Z3251,Z3251⟩⟩,⟨⟨Z512,(R (R Z4356 u22 22) u56 56),Z512,Z512⟩,⟨Z1553,Z5102,Z1553,Z1553⟩,⟨Z2573,Z6202,Z2573,Z2573⟩,⟨Z3445,(R Z7213 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z735,(R Z4500 u56 56),Z735,Z735⟩,⟨(R u108 Z1853 108),(R Z5313 u22 22),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2834,(R Z6750 u82 82),Z2834,Z2834⟩,⟨Z3707,(R (R Z7585 u21 21) u85 85),Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u88 88),Z4628,(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨(R Z2058 u112 112),(R Z5452 u22 22),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6901 u6 6),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4110,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4666 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2156 108),Z5526,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z3144 121),(R Z6931 u6 6),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u72 Z289 72),Z4262,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1483,Z4989,Z1483,Z1483⟩,⟨Z2382,(R (R Z5847 u56 56) u112 112),Z2382,Z2382⟩,⟨Z3291,(R Z7086 u82 82),Z3291,Z3291⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4400,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1598 91),Z5178,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u116 116),(R (R Z6427 u21 21) u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3551,(R Z7312 u82 82),Z3551,Z3551⟩⟩,⟨⟨(R u80 Z815 80),(R Z4540 u56 56),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1899 101),Z5349,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2917 57),(R Z6805 u82 82),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3810,(R (R Z7622 u21 21) u85 85),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4138,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1355 u82 82),Z4698,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2207,Z5590,Z2207,Z2207⟩,⟨Z3193,(R (R (R Z6966 u6 6) u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4294,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1516,Z5048,Z1516,Z1516⟩,⟨(R Z2429 u112 112),Z6018,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3317,Z7118,Z3317,Z3317⟩⟩,⟨⟨Z677,Z4438,Z677,Z677⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5228 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),Z6562,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3596,(R (R (R Z7492 u21 21) u82 82) u85 85),Z3596,Z3596⟩⟩,⟨⟨(R u27 Z945 27),(R Z4572 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1960 37),(R Z5380 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2945 121),Z6843,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3859,Z7756,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4174 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1387 91),Z4732,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 Z2275 108) u112 112),(R Z5671 u36 36),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3209,(R Z7003 u6 6),Z3209,Z3209⟩⟩,⟨⟨Z495,(R Z4328 u22 22),Z495,Z495⟩,⟨Z1541,(R Z5081 u112 112),Z1541,Z1541⟩,⟨(R u121 Z2519 121),(R Z6094 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3388,Z7165,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z708 80),Z4472,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1791,(R Z5278 u112 112),Z1791,Z1791⟩,⟨Z2800,(R Z6729 u6 6),Z2800,Z2800⟩,⟨Z3645,(R Z7538 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),Z4604,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u101 Z1999 101),(R Z5414 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2977 121),(R Z6885 u6 6),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4216 u36 36),Z141,Z141⟩,⟨(R u27 Z1403 27),Z4928,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,(R (R Z5772 u36 36) u112 112),Z2329,Z2329⟩,⟨Z3260,(R Z7034 u6 6),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z548 91),(R Z4364 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1560 27),Z5110,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R (R Z6349 u21 21) u82 82) u85 85),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3460,(R (R Z7221 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R Z745 u16 16),Z4508,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u108 Z1862 108),(R (R Z5320 u22 22) u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2841,Z6756,Z2841,Z2841⟩,⟨Z3719,(R (R Z7591 u21 21) u85 85),Z3719,Z3719⟩⟩,⟨⟨(R (R Z1147 u82 82) u88 88),(R Z4636 u56 56),(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u121 Z2102 121),(R Z5462 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u108 Z3090 108),(R Z6907 u6 6),(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4118,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4672 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2168,(R Z5545 u36 36),Z2168,Z2168⟩,⟨Z3161,(R (R Z6950 u6 6) u82 82),Z3161,Z3161⟩⟩,⟨⟨(R Z323 u8 8),Z4270,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1496,(R Z4995 u112 112),Z1496,Z1496⟩,⟨Z2389,(R Z5858 u56 56),Z2389,Z2389⟩,⟨Z3297,(R Z7092 u82 82),Z3297,Z3297⟩⟩,⟨⟨Z618,(R Z4408 u56 56),Z618,Z618⟩,⟨(R u24 Z1621 24),Z5185,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u52 Z2656 52),Z6494,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3569,(R (R Z7322 u21 21) u85 85),Z3569,Z3569⟩⟩,⟨⟨(R Z852 u21 21),Z4548,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u101 Z1904 101),Z5358,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2930 121),(R (R Z6810 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3817,Z7691,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z1363 27),Z4708,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2253 108),Z5596,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3197,(R Z6982 u6 6),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z434 65),Z4302,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1528,Z5059,Z1528,Z1528⟩,⟨(R Z2433 u112 112),(R Z6032 u6 6),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3331,Z7128,Z3331,Z3331⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),Z4448,(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5240 u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6618,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3615,(R (R (R Z7498 u21 21) u82 82) u85 85),Z3615,Z3615⟩⟩,⟨⟨(R u91 Z964 91),(R Z4580 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1970 37),Z5388,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2949 57),Z6850,(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3864,Z7761,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4182,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1391 91),Z4907,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2290 37),Z5693,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3232,(R Z7008 u6 6),Z3232,Z3232⟩⟩,⟨⟨Z504,(R Z4340 u22 22),Z504,Z504⟩,⟨Z1545,Z5085,Z1545,Z1545⟩,⟨Z2537,Z6130,Z2537,Z2537⟩,⟨Z3417,Z7182,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z712 80),Z4482,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1814,(R Z5293 u112 112),Z1814,Z1814⟩,⟨Z2804,(R (R Z6735 u21 21) u85 85),Z2804,Z2804⟩,⟨Z3666,(R Z7545 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u52 (R u24 Z1008 24) 52),Z4612,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5431 u22 22),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2981 121),(R Z6891 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3892⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4228 u112 112),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1423 91),(R Z4937 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R Z5776 u36 36),Z2348,Z2348⟩,⟨Z3265,(R (R Z7040 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨Z560,Z4372,Z560,Z560⟩,⟨(R u27 Z1570 27),Z5122,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,(R Z6362 u82 82),Z2594,Z2594⟩,⟨Z3483,(R (R Z7226 u21 21) u85 85),Z3483,Z3483⟩⟩,⟨⟨(R u80 Z754 80),(R Z4516 u36 36),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 Z1885 37),Z5327,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2856,Z6768,Z2856,Z2856⟩,⟨Z3747,(R (R Z7596 u21 21) u85 85),Z3747,Z3747⟩⟩,⟨⟨(R u24 Z1158 24),Z4644,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2117,(R (R Z5484 u22 22) u56 56),Z2117,Z2117⟩,⟨Z3105,(R Z6912 u6 6),Z3105,Z3105⟩,(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R Z4680 u56 56),Z1307,Z1307⟩,⟨(R Z2193 u44 44),(R Z5550 u36 36),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3178,(R (R Z6956 u6 6) u82 82),Z3178,Z3178⟩⟩,⟨⟨(R u72 Z380 72),Z4278,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1501,(R Z5019 u36 36),Z1501,Z1501⟩,⟨Z2403,(R Z5871 u56 56),Z2403,Z2403⟩,⟨Z3305,(R (R Z7097 u21 21) u85 85),Z3305,Z3305⟩⟩,⟨⟨Z643,Z4416,Z643,Z643⟩,⟨(R u80 Z1644 80),(R Z5201 u112 112),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),Z6534,(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3575,Z7347,Z3575,Z3575⟩⟩,⟨⟨Z898,(R Z4556 u36 36),Z898,Z898⟩,⟨(R u101 Z1936 101),(R Z5363 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2934 121),(R (R Z6816 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3824,Z7735,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1378 91),(R Z4716 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2263 108),(R (R Z5634 u56 56) u112 112),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3201,(R Z6992 u6 6),Z3201,Z3201⟩⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨Z1533,(R Z5066 u112 112),Z1533,Z1533⟩,⟨Z2449,(R (R (R Z6050 u6 6) u21 21) u85 85),Z2449,Z2449⟩,⟨Z3351,Z7135,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z698 80),(R Z4456 u56 56),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1759,(R Z5248 u36 36),Z1759,Z1759⟩,⟨Z2780,(R Z6715 u6 6),Z2780,Z2780⟩,⟨Z3632,(R Z7520 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u91 Z977 91),(R Z4588 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1974 37),(R Z5401 u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2953 57),Z6861,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z3874,Z7774,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4190,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1395 27),(R Z4914 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z5705,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3240,(R Z7014 u6 6),Z3240,Z3240⟩⟩,⟨⟨Z508,(R Z4348 u22 22),Z508,Z508⟩,⟨Z1549,(R Z5091 u22 22),Z1549,Z1549⟩,⟨(R u52 Z2554 52),Z6158,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3437,(R Z7205 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z716,Z4490,Z716,Z716⟩,⟨(R u108 Z1846 108),Z5300,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2827 u56 56),Z6743,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3691,(R Z7560 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z4620,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5441 u22 22),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6896 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4056⟩⟩,⟨⟨⟨Z191,Z4244,Z191,Z191⟩,⟨(R u91 Z1427 91),(R Z4945 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R Z5782 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3271,Z7047,Z3271,Z3271⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4382 u36 36),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1584 91),(R Z5131 u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2601 52),(R Z6389 u82 82),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3493,Z7249,Z3493,Z3493⟩⟩,⟨⟨(R u80 Z760 80),Z4524,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1891 101),Z5335,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2893,(R Z6795 u82 82),Z2893,Z2893⟩,⟨Z3758,(R (R Z7602 u21 21) u85 85),Z3758,Z3758⟩⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z4652 u112 112),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2140 u44 44),(R (R Z5504 u22 22) u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z3118 57),(R Z6921 u6 6),(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R Z4094 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4104,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z4662 u112 112),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2147 108),Z5516,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3138 121),(R Z6927 u6 6),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4254 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1469 u21 21),Z4983,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2379 u112 112),(R (R Z5839 u56 56) u112 112),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3283,(R (R (R Z7082 u21 21) u82 82) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z593,(R Z4394 u112 112),Z593,Z593⟩,⟨(R u91 Z1592 91),Z5167,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u116 116),(R (R Z6418 u21 21) u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3547,Z7280,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z809 80),Z4534,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1896 101),(R Z5342 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6801 u82 82),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3795,(R (R Z7610 u21 21) u85 85),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1331,Z4690,Z1331,Z1331⟩,⟨(R u108 Z2201 108),(R Z5583 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3187,(R (R (R Z6962 u6 6) u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨(R u72 Z392 72),(R Z4288 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1510,(R Z5040 u112 112),Z1510,Z1510⟩,⟨Z2421,(R (R Z5977 u21 21) u85 85),Z2421,Z2421⟩,⟨(R Z3314 u112 112),(R (R Z7104 u21 21) u85 85),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨Z669,(R Z4430 u36 36),Z669,Z669⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5218 u22 22) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2722 u21 21),Z6552,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3591,Z7376,Z3591,Z3591⟩⟩,⟨⟨(R Z909 u22 22),(R Z4566 u36 36),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1941 101),(R Z5377 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2941 121),Z6839,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3841,Z7742,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4168,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1383 91),Z4726,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z5650,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3206,(R Z6999 u6 6),Z3206,Z3206⟩⟩,⟨⟨Z475,(R Z4322 u22 22),Z475,Z475⟩,⟨Z1538,Z5076,Z1538,Z1538⟩,⟨(R u57 Z2499 57),(R Z6070 u6 6),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3382,Z7144,Z3382,Z3382⟩⟩,⟨⟨Z704,Z4466,Z704,Z704⟩,⟨Z1765,Z5256,Z1765,Z1765⟩,⟨Z2794,(R Z6723 u6 6),Z2794,Z2794⟩,⟨Z3641,(R Z7530 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z992,Z4598,Z992,Z992⟩,⟨(R u101 Z1996 101),Z5409,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2974 121),Z6876,(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨Z3881,Z7835,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4202,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1400 27),Z4924,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R Z5760 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3257,(R Z7028 u6 6),Z3257,Z3257⟩⟩,⟨⟨(R u27 Z518 27),(R Z4358 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1554 27),Z5103,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2584,Z6251,Z2584,Z2584⟩,⟨Z3451,(R (R Z7216 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z739,Z4502,Z739,Z739⟩,⟨(R u108 Z1855 108),(R Z5314 u22 22),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2837,(R (R Z6751 u21 21) u85 85),Z2837,Z2837⟩,⟨Z3708,(R (R Z7587 u21 21) u85 85),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u88 88),Z4630,(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨(R u57 Z2067 57),(R (R Z5457 u22 22) u112 112),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6903 u6 6) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4112,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4667 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2157 108),Z5527,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3150 121),(R (R (R (R Z6946 u6 6) u21 21) u82 82) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z298,Z4264,Z298,Z298⟩,⟨Z1489,(R Z4992 u36 36),Z1489,Z1489⟩,⟨Z2385,(R (R Z5848 u56 56) u112 112),Z2385,Z2385⟩,⟨Z3292,(R Z7087 u82 82),Z3292,Z3292⟩⟩,⟨⟨(R u108 Z606 108),Z4402,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1603,(R Z5179 u56 56),Z1603,Z1603⟩,⟨Z2646,(R (R Z6438 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3563,(R Z7314 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4542,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1901 101),(R Z5353 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2918 57),(R (R Z6807 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3811,(R (R Z7625 u21 21) u85 85),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4140,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1356,Z4700,Z1356,Z1356⟩,⟨Z2222,(R Z5591 u112 112),Z2222,Z2222⟩,⟨Z3194,(R (R (R Z6968 u6 6) u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z406,Z4296,Z406,Z406⟩,⟨Z1519,Z5049,Z1519,Z1519⟩,⟨(R Z2430 u112 112),Z6022,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3319,Z7119,Z3319,Z3319⟩⟩,⟨⟨Z678,(R Z4442 u112 112),Z678,Z678⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5235,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2738 101),Z6564,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3604,(R (R (R Z7493 u21 21) u82 82) u85 85),Z3604,Z3604⟩⟩,⟨⟨(R u27 Z951 27),(R (R Z4574 u36 36) u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1961 37),(R Z5381 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2946,Z6845,Z2946,Z2946⟩,⟨Z3860,Z7757,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4176 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1388 91),Z4904,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z5674,Z2276,Z2276⟩,⟨Z3210,(R Z7004 u6 6),Z3210,Z3210⟩⟩,⟨⟨Z497,(R (R Z4332 u22 22) u36 36),Z497,Z497⟩,⟨Z1542,Z5082,Z1542,Z1542⟩,⟨(R u121 Z2525 121),(R Z6096 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3390,Z7166,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z709 80),(R Z4474 u36 36),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1801,(R Z5285 u112 112),Z1801,Z1801⟩,⟨Z2801,(R Z6730 u6 6),Z2801,Z2801⟩,⟨Z3649,(R Z7540 u82 82),Z3649,Z3649⟩⟩,⟨⟨Z1003,(R Z4606 u56 56),Z1003,Z1003⟩,⟨(R u101 Z2000 101),(R (R Z5421 u22 22) u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2978 121),(R (R Z6887 u6 6) u82 82),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4220,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1404 27),(R Z4930 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R (R Z5773 u36 36) u112 112),Z2341,Z2341⟩,⟨Z3262,(R Z7035 u6 6),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z554 91),(R Z4366 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1564 27),Z5113,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R (R Z6350 u21 21) u82 82) u85 85),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3462,(R (R Z7222 u21 21) u85 85),Z3462,Z3462⟩⟩,⟨⟨(R Z747 u16 16),Z4510,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1867 u116 116),(R Z5321 u22 22),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2850,Z6759,Z2850,Z2850⟩,⟨Z3722,(R (R Z7592 u21 21) u85 85),Z3722,Z3722⟩⟩,⟨⟨Z1148,Z4638,Z1148,Z1148⟩,⟨(R u121 Z2106 121),(R Z5463 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u108 Z3094 108),(R Z6908 u6 6),(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4674,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R Z5546 u36 36),Z2170,Z2170⟩,⟨Z3172,(R (R Z6951 u6 6) u82 82),Z3172,Z3172⟩⟩,⟨⟨(R Z324 u8 8),Z4272,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1498 u85 85),Z4997,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2392,Z5860,Z2392,Z2392⟩,⟨Z3299,(R Z7093 u82 82),Z3299,Z3299⟩⟩,⟨⟨Z621,Z4410,Z621,Z621⟩,⟨(R Z1629 u16 16),Z5190,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2662 52),Z6496,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3570,(R (R Z7324 u21 21) u85 85),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z872 65),Z4550,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1932 101),(R Z5359 u56 56),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2931 121),(R (R Z6812 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3818,Z7696,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4150 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1365 27),(R Z4710 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2257 108),(R Z5616 u36 36),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3198,(R Z6983 u6 6),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z437 65),Z4304,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,Z5060,Z1530,Z1530⟩,⟨Z2437,(R (R Z6046 u6 6) u82 82),Z2437,Z2437⟩,⟨Z3337,Z7131,Z3337,Z3337⟩⟩,⟨⟨(R Z694 u16 16),Z4450,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5241,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6702,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3616,(R (R (R Z7499 u21 21) u82 82) u85 85),Z3616,Z3616⟩⟩,⟨⟨(R u91 Z967 91),(R Z4582 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1971 37),(R Z5398 u112 112),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2950 57),Z6851,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3866,Z7766,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4184,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1392 91),Z4908,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),Z5695,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3233,(R Z7010 u6 6),Z3233,Z3233⟩⟩,⟨⟨Z505,(R (R Z4342 u22 22) u112 112),Z505,Z505⟩,⟨Z1546,Z5086,Z1546,Z1546⟩,⟨Z2541,Z6134,Z2541,Z2541⟩,⟨Z3432,Z7187,Z3432,Z3432⟩⟩,⟨⟨(R u80 Z713 80),Z4484,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1815,(R Z5295 u112 112),Z1815,Z1815⟩,⟨Z2805,Z6737,Z2805,Z2805⟩,⟨Z3670,(R Z7555 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),Z4614,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5432 u22 22),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2982 121),(R Z6892 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4050⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4230,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1424 91),Z4939,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R Z5778 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3267,Z7042,Z3267,Z3267⟩⟩,⟨⟨Z565,Z4374,Z565,Z565⟩,⟨(R u27 Z1571 27),Z5124,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2595 52),(R Z6372 u82 82),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3488,Z7238,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z757 80),Z4518,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5328,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2858,Z6769,Z2858,Z2858⟩,⟨Z3749,(R (R Z7597 u21 21) u85 85),Z3749,Z3749⟩⟩,⟨⟨Z1193,Z4646,Z1193,Z1193⟩,⟨Z2122,(R (R (R Z5490 u22 22) u56 56) u112 112),Z2122,Z2122⟩,⟨(R u57 Z3106 57),(R Z6915 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1324,Z4682,Z1324,Z1324⟩,⟨(R Z2194 u44 44),(R (R Z5568 u56 56) u112 112),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z3179,(R (R Z6957 u6 6) u82 82),Z3179,Z3179⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4280,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1503,(R Z5020 u36 36),Z1503,Z1503⟩,⟨Z2404,(R Z5954 u6 6),Z2404,Z2404⟩,⟨Z3308,(R (R Z7098 u21 21) u85 85),Z3308,Z3308⟩⟩,⟨⟨Z647,Z4420,Z647,Z647⟩,⟨(R u80 Z1648 80),Z5202,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z6536,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3577,Z7348,Z3577,Z3577⟩⟩,⟨⟨(R Z904 u22 22),(R Z4558 u36 36),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1937 101),(R Z5366 u112 112),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2935 121),(R (R Z6817 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3825,Z7736,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4160,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1379 91),(R Z4718 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2264 108),(R Z5636 u112 112),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3202,(R Z6993 u6 6),Z3202,Z3202⟩⟩,⟨⟨Z463,Z4312,Z463,Z463⟩,⟨Z1534,Z5068,Z1534,Z1534⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R (R Z6052 u6 6) u21 21) u85 85),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3352,Z7136,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z699 80),Z4458,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1760,Z5249,Z1760,Z1760⟩,⟨Z2781,(R (R Z6717 u6 6) u82 82),Z2781,Z2781⟩,⟨Z3633,(R Z7523 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u91 Z980 91),Z4590,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1985 101),(R Z5402 u112 112),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2954 57),Z6869,(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨Z3875,Z7789,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4192,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1396 27),Z4916,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R (R Z5713 u36 36) u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3245,(R Z7015 u6 6),Z3245,Z3245⟩⟩,⟨⟨Z509,(R Z4350 u22 22),Z509,Z509⟩,⟨Z1550,(R (R Z5095 u22 22) u112 112),Z1550,Z1550⟩,⟨(R u52 Z2557 52),Z6162,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3439,(R Z7207 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z717,Z4494,Z717,Z717⟩,⟨Z1848,Z5304,Z1848,Z1848⟩,⟨(R Z2829 u56 56),Z6745,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3692,(R (R Z7578 u21 21) u85 85),Z3692,Z3692⟩⟩,⟨⟨(R (R (R Z1041 u82 82) u88 88) u116 116),(R Z4622 u112 112),(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116)⟩,⟨(R u72 Z2047 72),(R Z5443 u22 22),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6898 u6 6),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4058⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4246,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1428 91),Z4947,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2374,(R (R Z5785 u36 36) u56 56),Z2374,Z2374⟩,⟨Z3274,Z7048,Z3274,Z3274⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4384 u36 36),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1585 91),Z5133,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2604 52),(R Z6390 u82 82),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3495,Z7251,Z3495,Z3495⟩⟩,⟨⟨Z776,(R Z4526 u112 112),Z776,Z776⟩,⟨(R u101 Z1892 101),(R Z5336 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2899,(R Z6796 u82 82),Z2899,Z2899⟩,⟨Z3760,(R (R Z7603 u21 21) u85 85),Z3760,Z3760⟩⟩,⟨⟨(R Z1199 u88 88),(R Z4654 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2141 u44 44),(R (R Z5505 u22 22) u56 56),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z3123 57),(R Z6922 u6 6),(R u57 Z3123 57),(R u57 Z3123 57)⟩,(R Z4096 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4106 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z4664 u112 112),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2154 108),Z5519,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z3142 121),(R Z6929 u6 6),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4256 u22 22),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1470,(R Z4984 u112 112),Z1470,Z1470⟩,⟨Z2380,(R Z5840 u112 112),Z2380,Z2380⟩,⟨(R Z3286 u56 56),(R Z7084 u82 82),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4396 u112 112),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1596 91),Z5170,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),(R (R Z6420 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3548,(R (R (R Z7307 u21 21) u82 82) u85 85),Z3548,Z3548⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4536,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1897 101),Z5347,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6803 u82 82),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,⟨Z3799,(R (R Z7611 u21 21) u85 85),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1352,Z4692,Z1352,Z1352⟩,⟨(R u108 Z2203 108),(R Z5588 u36 36),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3188,(R (R (R Z6963 u6 6) u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4290,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1512,Z5042,Z1512,Z1512⟩,⟨Z2425,(R (R Z5978 u21 21) u85 85),Z2425,Z2425⟩,⟨(R Z3315 u112 112),(R (R Z7105 u21 21) u85 85),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z670,(R Z4432 u36 36),Z670,Z670⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5222,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2729 101),Z6558,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3593,(R (R (R Z7490 u21 21) u82 82) u85 85),Z3593,Z3593⟩⟩,⟨⟨Z936,(R Z4568 u36 36),Z936,Z936⟩,⟨Z1957,(R (R Z5378 u36 36) u56 56),Z1957,Z1957⟩,⟨(R u121 Z2942 121),Z6840,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3854,Z7746,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4170,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1384 91),Z4728,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5666 u36 36),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3207,(R Z7000 u6 6),Z3207,Z3207⟩⟩,⟨⟨Z478,(R Z4324 u22 22),Z478,Z478⟩,⟨Z1539,(R Z5078 u36 36),Z1539,Z1539⟩,⟨(R u57 Z2503 57),(R Z6071 u6 6),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3384,Z7158,Z3384,Z3384⟩⟩,⟨⟨Z706,Z4468,Z706,Z706⟩,⟨(R Z1787 u36 36),(R (R Z5270 u36 36) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2795,(R Z6726 u6 6),Z2795,Z2795⟩,⟨Z3642,(R Z7533 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u52 Z999 52),Z4600,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 Z1997 101),(R Z5412 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2975 121),Z6877,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4206,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1401 27),Z4925,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R (R Z5769 u36 36) u112 112),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3258,(R Z7029 u6 6),Z3258,Z3258⟩⟩,⟨⟨(R u27 Z522 27),(R Z4360 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1558 27),Z5107,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2588 u116 116),Z6254,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3454,(R (R Z7217 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z742,Z4504,Z742,Z742⟩,⟨Z1857,(R (R Z5317 u22 22) u36 36),Z1857,Z1857⟩,⟨Z2839,Z6753,Z2839,Z2839⟩,⟨Z3716,(R (R Z7588 u21 21) u85 85),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z4632,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),(R (R Z5460 u22 22) u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3052,(R (R (R Z6904 u6 6) u21 21) u85 85),Z3052,Z3052⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4114,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4668 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2158 108),Z5529,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3155,(R (R Z6948 u6 6) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z300,Z4266,Z300,Z300⟩,⟨(R Z1494 u85 85),Z4993,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2386,(R (R Z5849 u56 56) u112 112),Z2386,Z2386⟩,⟨Z3294,(R Z7089 u82 82),Z3294,Z3294⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4404,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1606,Z5180,Z1606,Z1606⟩,⟨(R u52 Z2649 52),(R (R Z6441 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3564,(R Z7318 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4544,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1902 101),(R Z5356 u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2924 57),(R (R Z6808 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3813,(R (R Z7632 u21 21) u85 85),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z35,Z4142,Z35,Z35⟩,⟨(R Z1357 u82 82),Z4702,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2251 108),Z5593,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3195,(R (R (R Z6969 u6 6) u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z411 1),(R Z4298 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1526 u22 22),Z5054,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2431 u112 112),Z6024,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3321,Z7122,Z3321,Z3321⟩⟩,⟨⟨Z681,(R Z4444 u112 112),Z681,Z681⟩,⟨Z1712,(R Z5237 u36 36),Z1712,Z1712⟩,⟨(R u101 Z2740 101),Z6570,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3613,(R (R (R Z7495 u21 21) u82 82) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4576 u36 36) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1962 37),(R Z5383 u112 112),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2947 57),Z6847,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3861,Z7758,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4178,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1389 91),Z4905,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z5675,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3211,(R Z7006 u6 6),Z3211,Z3211⟩⟩,⟨⟨Z498,(R Z4334 u22 22),Z498,Z498⟩,⟨Z1543,Z5083,Z1543,Z1543⟩,⟨(R u121 Z2529 121),(R Z6114 u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3403,(R (R Z7175 u21 21) u85 85),Z3403,Z3403⟩⟩,⟨⟨(R u80 Z710 80),(R Z4476 u36 36),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1812,Z5289,Z1812,Z1812⟩,⟨Z2802,Z6731,Z2802,Z2802⟩,⟨Z3661,(R Z7541 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u52 Z1005 52),(R Z4608 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2009,(R (R Z5424 u22 22) u112 112),Z2009,Z2009⟩,⟨(R u121 Z2979 121),(R (R (R Z6888 u6 6) u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3890⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4224,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1421 91),Z4934,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R Z5774 u36 36),Z2342,Z2342⟩,⟨Z3263,(R Z7036 u6 6),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z557 91),(R Z4368 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1565 27),Z5115,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2592 u82 82),(R (R (R Z6351 u21 21) u82 82) u85 85),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3463,(R (R Z7224 u21 21) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R Z749 u16 16),Z4512,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u37 Z1879 37),(R (R Z5323 u22 22) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2853,Z6762,Z2853,Z2853⟩,⟨Z3743,(R (R Z7594 u21 21) u85 85),Z3743,Z3743⟩⟩,⟨⟨(R u24 Z1154 24),Z4640,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u121 Z2109 121),(R (R (R Z5469 u22 22) u36 36) u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u108 Z3097 108),(R Z6909 u6 6),(R u108 Z3097 108),(R u108 Z3097 108)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4676,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,(R (R Z5547 u36 36) u56 56),Z2181,Z2181⟩,⟨Z3173,(R (R Z6953 u6 6) u82 82),Z3173,Z3173⟩⟩,⟨⟨(R u72 Z334 72),(R Z4274 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1499 u85 85),Z4999,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2398,Z5866,Z2398,Z2398⟩,⟨Z3301,(R Z7094 u82 82),Z3301,Z3301⟩⟩,⟨⟨Z630,Z4412,Z630,Z630⟩,⟨(R u80 Z1635 80),Z5195,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6527,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,⟨Z3572,(R (R Z7326 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4552,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 Z1933 101),Z5360,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2932 121),(R (R Z6813 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3820,Z7721,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4152 u36 36),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z1372 27),(R Z4712 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2258 108),(R Z5618 u112 112),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3199,(R Z6986 u6 6),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z441 65),Z4306,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1531,Z5061,Z1531,Z1531⟩,⟨Z2438,(R (R Z6048 u6 6) u82 82),Z2438,Z2438⟩,⟨Z3339,Z7132,Z3339,Z3339⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z4452,(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R Z1737 u38 38),Z5244,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6704,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3619,(R Z7512 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u91 Z970 91),(R Z4584 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1972 37),(R (R Z5399 u56 56) u112 112),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2951 57),Z6857,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3868,Z7770,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4186,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1393 91),Z4909,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z5699,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3234,(R Z7011 u6 6),Z3234,Z3234⟩⟩,⟨⟨Z506,(R (R Z4344 u22 22) u112 112),Z506,Z506⟩,⟨Z1547,(R Z5089 u22 22),Z1547,Z1547⟩,⟨(R u52 Z2544 52),Z6136,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3433,(R (R (R Z7202 u21 21) u82 82) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z714,(R Z4486 u112 112),Z714,Z714⟩,⟨Z1817,(R Z5296 u112 112),Z1817,Z1817⟩,⟨Z2806,Z6738,Z2806,Z2806⟩,⟨Z3689,(R Z7558 u82 82),Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u88 88) u116 116),Z4616,(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5436 u22 22) u112 112),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6893 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4052⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4236,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1425 91),Z4940,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R (R Z5779 u36 36) u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3268,Z7043,Z3268,Z3268⟩⟩,⟨⟨Z579,Z4378,Z579,Z579⟩,⟨(R u27 Z1572 27),Z5125,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2597 52),(R Z6380 u82 82),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3489,Z7239,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z758 80),Z4520,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 Z1889 101),(R Z5333 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2887,Z6771,Z2887,Z2887⟩,⟨Z3750,(R (R Z7599 u21 21) u85 85),Z3750,Z3750⟩⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z4648,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2135,(R (R Z5495 u22 22) u56 56),Z2135,Z2135⟩,⟨(R u57 Z3112 57),(R Z6916 u6 6),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4130 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1328,Z4684,Z1328,Z1328⟩,⟨(R Z2195 u44 44),Z5572,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3181,(R (R Z6958 u6 6) u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4282,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1504,Z5027,Z1504,Z1504⟩,⟨Z2406,Z5958,Z2406,Z2406⟩,⟨(R Z3311 u112 112),(R (R Z7099 u21 21) u85 85),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z660,Z4424,Z660,Z660⟩,⟨(R u80 Z1651 80),Z5203,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2700,Z6538,Z2700,Z2700⟩,⟨Z3578,Z7371,Z3578,Z3578⟩⟩,⟨⟨(R Z905 u22 22),(R Z4560 u36 36),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1938 101),(R Z5369 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2938 121),Z6829,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3830,Z7738,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4162 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1380 91),(R Z4720 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),(R Z5639 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3203,(R Z6995 u6 6),Z3203,Z3203⟩⟩,⟨⟨Z471,(R Z4314 u22 22),Z471,Z471⟩,⟨Z1535,Z5070,Z1535,Z1535⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6062 u6 6),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3353,Z7139,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z700 80),Z4460,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1761,(R Z5251 u112 112),Z1761,Z1761⟩,⟨Z2790,(R (R (R Z6718 u6 6) u21 21) u85 85),Z2790,Z2790⟩,⟨Z3635,(R Z7525 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u91 Z982 91),Z4592,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1986 101),Z5403,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2955 57),Z6872,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨Z3876,Z7803,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4194 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1397 27),Z4919,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R Z5716 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3246,(R Z7022 u6 6),Z3246,Z3246⟩⟩,⟨⟨Z510,(R Z4352 u22 22),Z510,Z510⟩,⟨Z1551,(R (R Z5098 u22 22) u56 56),Z1551,Z1551⟩,⟨Z2558,Z6166,Z2558,Z2558⟩,⟨Z3441,(R Z7209 u82 82),Z3441,Z3441⟩⟩,⟨⟨Z722,Z4496,Z722,Z722⟩,⟨(R u108 Z1849 108),Z5305,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2830 u56 56),Z6747,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3694,(R (R Z7580 u21 21) u85 85),Z3694,Z3694⟩⟩,⟨⟨Z1141,(R Z4624 u112 112),Z1141,Z1141⟩,⟨(R u72 Z2053 72),(R (R Z5447 u22 22) u112 112),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6899 u6 6),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4060⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4248,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1429 91),Z4949,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2376 u112 112),(R Z5787 u36 36),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3276,Z7052,Z3276,Z3276⟩⟩,⟨⟨(R Z589 u44 44),Z4386,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1586 91),Z5135,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2606,(R Z6394 u82 82),Z2606,Z2606⟩,⟨Z3496,Z7256,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4528 u112 112),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1893 101),Z5337,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6797 u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3762,(R (R Z7606 u21 21) u85 85),Z3762,Z3762⟩⟩,⟨⟨(R Z1200 u85 85),(R Z4656 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2143 u44 44),(R Z5506 u22 22),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z3132 121),(R Z6923 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26314 ok26314)
