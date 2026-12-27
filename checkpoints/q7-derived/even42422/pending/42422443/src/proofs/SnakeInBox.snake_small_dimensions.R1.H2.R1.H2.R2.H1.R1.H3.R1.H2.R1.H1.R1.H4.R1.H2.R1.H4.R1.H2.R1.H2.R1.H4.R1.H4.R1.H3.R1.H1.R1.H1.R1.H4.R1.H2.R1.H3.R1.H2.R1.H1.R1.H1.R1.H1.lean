import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 57349) (lf 57349)) (node (lf 125905424130211) (lf 1080981571400237142) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217785703672605851654) (lf 1135012667535654956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792429613) (lf 103363220307976) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9740205152083657170950) (lf 3490135) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384938639) (lf 1008911879311720512) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1117018059967332424) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 8117450174931155845132) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371454885892) (lf 107214464483380) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 9371702679952213475356) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520916) (lf 1062947927746248716) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68726792364093) (lf 129752305074196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025429) (lf 107214866432044) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905971869) (lf 8412724190796216795166) (lf 139100905971869) (lf 139100905971869)) (node (lf 125909316706469) (lf 846775147242684452) (lf 125909316706469) (lf 125909316706469)) (node (lf 116061638510497148122693696) (lf 122060555403356) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 11342766215) (lf 1117019164512288870) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 1035951066443415596) (lf 1925339) (lf 1925339)) (node (lf 69826438324271) (lf 8117450172732132589576) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 221195) (lf 3309929) (lf 221195) (lf 221195)) (node (lf 1369155863667114024) (lf 1135039057157390448) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 16711868569) (lf 9150666047623862812768) (lf 16711868569) (lf 16711868569)) (node (lf 7852433461) (lf 81373390077966) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957683957892) (lf 878307490654584856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622825) (lf 9297969746852769595420) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 806234503185203220) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224653501) (lf 8781641052375011262484) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730843) (lf 1008913530995081268) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341855) (lf 8412580081105698816040) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846534) (lf 999906881429028932) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304224555201) (lf 8707745998485074772004) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 92919873962120) (lf 810733704497758236) (lf 92919873962120) (lf 92919873962120)) (node (lf 14430150867) (lf 9298023803242437673012) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 78074720927756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81605370723245044522893318) (lf 3359091) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103916265447589) (lf 9298023787849274884120) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087579) (lf 135802302988339) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 7231862345302922264590) (lf 2040055) (lf 2040055))) (node (node (lf 13745439023113) (lf 963877533110681628) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 1035913683047874588) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922204) (lf 12013830180) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304358985951) (lf 8781496940485470027802) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 87421577519247) (lf 954870336271843392) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705601592) (lf 8486511172588747358248) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584129097) (lf 1153057310265835630) (lf 7584129097) (lf 7584129097)) (node (lf 3514795) (lf 8117459212916736180292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723173) (lf 1134999474738790440) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509879316) (lf 9150666030031676768320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248952559) (lf 107761535320076) (lf 17248952559) (lf 17248952559))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 1564857) (lf 9297870667660967264284) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 891787497708085256) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 8707854072781503954958) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957989897477251082) (lf 92363473387560) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570810925) (lf 9150620974244193681436) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369789603) (lf 14898937907) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808609) (lf 120958896275516) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1351843) (lf 136352529055816) (lf 1351843) (lf 1351843)) (node (lf 1859779) (lf 9298275998224501112872) (lf 1859779) (lf 1859779)) (node (lf 8255283307) (lf 5682263782215928414216) (lf 8255283307) (lf 8255283307)) (node (lf 3260687) (lf 9445804943405474496604) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 1026943873429831776) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457193447558) (lf 131948912115756) (lf 126457193447558) (lf 126457193447558)) (node (lf 13429788191944845590572) (lf 122054918258696) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 92919001325703) (lf 3277149) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362461229) (lf 1116998270368809024) (lf 4362461229) (lf 4362461229)) (node (lf 12618104422856248573974) (lf 1144040757645852744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1859763) (lf 9445615748240659480588) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 116561319952468) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543129) (lf 1008892084880769052) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471708) (lf 9529876494) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852565098911132447113276) (lf 7231862348601457147924) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569883) (lf 126456924258348) (lf 51131384569883) (lf 51131384569883)) (node (lf 1135012671898730652) (lf 810740295393443880) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 134705543946405) (lf 990882084149420068) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304359002305) (lf 129757271130206) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 873787397950718084) (lf 3408183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419399) (lf 1117024662070427760) (lf 11745419399) (lf 11745419399)) (node (lf 5302181903) (lf 1117018059967332396) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332567834670) (lf 9445615746041636225032) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1206988891270258698) (lf 3244397) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 417827) (lf 1144052853481914492) (lf 417827) (lf 417827)) (node (lf 16711950489) (lf 9372081019704308629600) (lf 16711950489) (lf 16711950489)) (node (lf 16712114357) (lf 9445399576558056931342) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 1026927927625547800) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751533025091634) (lf 864776895194464284) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862815) (lf 1112496870032703508) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664395965) (lf 90170288537626) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730829) (lf 1116999922052169780) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 1153029268759904324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 9445624768634053771300) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 10000375941) (lf 10000375941)) (node (lf 12483674274) (lf 1008892088102420508) (lf 12483674274) (lf 12483674274)) (node (lf 14430134419) (lf 1144016568389795898) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 6936642381429482881036) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938911367) (lf 3539315) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 1143997876692123672) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853147) (lf 666607515064238088) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 9445471634152094990350) (lf 2039929) (lf 2039929))) (node (node (lf 1261038683667218440) (lf 1116999920441557020) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723839311931) (lf 1144000075715379228) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490653) (lf 16577429564) (lf 141302345490653) (lf 141302345490653)) (node (lf 140203773386943) (lf 8191345245313766752282) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218043535) (lf 1035935129564659776) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151800) (lf 8486529186987256873000) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778593321) (lf 6051162634893771505672) (lf 6778593321) (lf 6778593321)) (node (lf 3211529) (lf 9445624786226239815748) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 9664266284) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 9372062987713613070400) (lf 14295916693) (lf 14295916693)) (node (lf 958547) (lf 129751768203276) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 1564851) (lf 6641584557038233780252) (lf 1564851) (lf 1564851)) (node (lf 12839366271999406669852) (lf 1153019920025387016) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816731) (lf 6051225691885624573972) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 107213658587176) (lf 102815008792731) (lf 102815008792731)) (node (lf 95509714830349899919622172) (lf 9372062967922403770396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1876069) (lf 15839158380) (lf 1876069) (lf 1876069)) (node (lf 70927023611969) (lf 140750105870396) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1351717) (lf 139651063988296) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 837768490630152236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726115) (lf 7231790284410349322248) (lf 15906726115) (lf 15906726115)) (lf 3227925)))) (node (node (node (node (lf 286739) (lf 3440943) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1135030264486920288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528713) (lf 963886874261880876) (lf 4899528713) (lf 4899528713)) (node (lf 139104127639781) (lf 6936714436824497684488) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 6198790635083801870468) (lf 3211615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583834159) (lf 139647641436232) (lf 7583834159) (lf 7583834159)) (node (lf 14967038103) (lf 1135043453861691464) (lf 14967038103) (lf 14967038103)) (node (lf 8389599349) (lf 8191345237617185357836) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516071190661) (lf 126456924602470) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 1144000075715149852) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 738668407637180430) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768189) (lf 8781496937186935144468) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 51131384569869) (lf 107214061240366) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592303) (lf 954855485616783400) (lf 4362592303) (lf 4362592303)) (node (lf 1099004218327990436) (lf 1112511164757819428) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141304358904033) (lf 140753327095916) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 1144050657881211000) (lf 2751766537) (lf 2751766537)) (node (lf 16175079569) (lf 1135043453861691436) (lf 16175079569) (lf 16175079569)) (node (lf 132507192090855) (lf 8781541966586139164680) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9664831620) (lf 3162479) (lf 9664831620) (lf 9664831620)) (node (lf 1466531) (lf 9150368770466037219352) (lf 1466531) (lf 1466531)) (node (lf 136353804877976) (lf 9150666050922397696102) (lf 136353804877976) (lf 136353804877976)) (node (lf 16443547861) (lf 103363622961166) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 1135014318682636312) (lf 14429659287) (lf 14429659287)) (node (lf 12819341499) (lf 8486367050803601473564) (lf 12819341499) (lf 12819341499)) (node (lf 140202699579551) (lf 12013748250) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345000124) (lf 120956614574106) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282651873420) (lf 107214866546746) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 1035920280117641256) (lf 12819226783) (lf 12819226783)) (node (lf 6913040425) (lf 1062958375723958342) (lf 6913040425) (lf 6913040425)) (node (lf 9482770504547611443392) (lf 8781713118765142343716) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 128655344124066) (lf 1134992877669023772) (lf 128655344124066) (lf 128655344124066)) (node (lf 51132995625029) (lf 1116998268757803072) (lf 51132995625029) (lf 51132995625029)) (node (lf 925807) (lf 8781316788803793485836) (lf 925807) (lf 925807))) (node (node (lf 95668115996815) (lf 3424633) (lf 95668115996815) (lf 95668115996815)) (node (lf 9002857885867424759972) (lf 9150666008041444212760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569883) (lf 12013600776) (lf 14698569883) (lf 14698569883)) (node (lf 17249018041) (lf 8117450176030667472910) (lf 17249018041) (lf 17249018041))) (node (node (lf 101715094446217) (lf 107212987498526) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064438813) (lf 8412724189696705167388) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843421) (lf 16577495108) (lf 1843421) (lf 1843421)) (node (lf 9445881518900173848766) (lf 108862657576996) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999903581552459926) (lf 1144021520621748288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441906360) (lf 9371972902526925963304) (lf 140750441906360) (lf 140750441906360)) (node (lf 8120770601) (lf 8117197971152999383048) (lf 8120770601) (lf 8120770601)) (node (lf 3195149) (lf 8781650085962545086532) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 13355901063) (lf 13355901063)) (node (lf 7449600047) (lf 125353990062124) (lf 7449600047) (lf 7449600047)) (node (lf 14832804037) (lf 1135023662652096584) (lf 14832804037) (lf 14832804037)) (node (lf 2056437) (lf 7231862344203410636812) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 7822176177757792567324) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 16577036300) (lf 123709890978005) (lf 123709890978005)) (node (lf 9372081034554964132026) (lf 8707556838504631844884) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 120409073901723) (lf 1026927928699289640) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187741) (lf 954849988058644510) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 15973376110) (lf 7852630117) (lf 7852630117)) (node (lf 70926889525345) (lf 129755526299716) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 55528894341157) (lf 1035944475614822484) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561454579844) (lf 864793387331960876) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846282987) (lf 8707529810309797806088) (lf 16846282987) (lf 16846282987)) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 1117018065000661092) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 1144030862041055276) (lf 876635) (lf 876635)) (node (lf 138554573168874) (lf 8707601867903835865096) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 756688309946753158) (lf 3490145) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7583834153) (lf 1135030261064368224) (lf 7583834153) (lf 7583834153)) (node (lf 16711868629) (lf 8855464092651374805076) (lf 16711868629) (lf 16711868629)) (node (lf 8389566565) (lf 8781713105571002810380) (lf 8389566565) (lf 8389566565))) (node (node (lf 6641530511650192507012) (lf 139651064135806) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526441) (lf 9150368772665060474908) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424664186958) (lf 9932529684) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719085) (lf 8781532965983954173972) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186389) (lf 1116999921649516590) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228341791) (lf 1144006672784916520) (lf 4228341791) (lf 4228341791)) (node (lf 7449927751) (lf 990895278289027123) (lf 7449927751) (lf 7449927751)) (node (lf 141304224751841) (lf 8117414159328276348964) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 83572547977240) (lf 92919941079177) (lf 92919941079177)) (node (lf 16107962512) (lf 7084387492795500675124) (lf 16107962512) (lf 16107962512)) (node (lf 132507192058031) (lf 8781641045777941495816) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 25840603750407) (lf 3285391) (lf 25840603750407) (lf 25840603750407)) (node (lf 33538661720085) (lf 810731500642664472) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376104027) (lf 9372081028500401651824) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 122055320911886) (lf 991351) (lf 991351))) (node (node (lf 14429708439) (lf 878304192388087836) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 9371810766343270563868) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144037465621446814) (lf 846761396367941658) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023726687) (lf 140747824168986) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52231030431771) (lf 1080971125435793466) (lf 52231030431771) (lf 52231030431771)) (node (lf 1581121) (lf 1144006672785145896) (lf 1581121) (lf 1581121)) (node (lf 8121016393) (lf 1112518865097424988) (lf 8121016393) (lf 8121016393)) (node (lf 3227907) (lf 8707746011679214305340) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 4094009357) (lf 954855489643642920) (lf 4094009357) (lf 4094009357)) (node (lf 51132995510293) (lf 9150593972437638709312) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657969261) (lf 8117261023746805940236) (lf 8657969261) (lf 8657969261))) (node (node (lf 9731956873) (lf 3187075) (lf 9731956873) (lf 9731956873)) (node (lf 466967) (lf 6198817663272125448220) (lf 466967) (lf 466967)) (node (lf 68725987057755) (lf 806234502379896840) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 8117459183229922230286) (lf 8389615723) (lf 8389615723))) (node (node (lf 828746454143238280) (lf 1026927928028200990) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738221977629) (lf 8855464061865049227292) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040483) (lf 14764703795) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841393) (lf 130852890460196) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 2617548835) (lf 123158389325896) (lf 2617548835) (lf 2617548835)) (node (lf 811075) (lf 9371981909726180720680) (lf 811075) (lf 811075)) (node (lf 13282196226605524254760) (lf 9445363544462503018504) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3326221) (lf 8781713137456840015942) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452263) (lf 138548129792044) (lf 16040452263) (lf 16040452263)) (node (lf 14295802005) (lf 1135030259721961544) (lf 14295802005) (lf 14295802005)) (node (lf 2056439) (lf 7231970430594467725324) (lf 2056439) (lf 2056439))) (node (node (lf 46731190542357) (lf 107212853870620) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023575) (lf 8486258964412544385052) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 891811141905858572) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492573) (lf 107762072190996) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 981886983818403986) (lf 1135014319756378152) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021021) (lf 1144001175226777630) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 17181335680) (lf 6778560549) (lf 6778560549)) (node (lf 70926621089857) (lf 122059079008326) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 88255274414891845003001860) (lf 1144030866671910996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1135009369000722476) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7305604282303086018568) (lf 1941613) (lf 1941613)) (lf 3244315))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 1117010368419266646) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1144019866924613676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 107761266884616) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740205152083657170948) (lf 3539287) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458745999) (lf 1026926277821235264) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641470535) (lf 1144039658134208584) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 8191237151226128269324) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840616371656237060) (lf 107214867136570) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 837755296490553372) (lf 3825639449) (lf 3825639449)) (node (lf 1008927827197329564) (lf 1153019920293822476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419772) (lf 130851816718356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237069845) (lf 107215269134380) (lf 51129237069845) (lf 51129237069845)) (node (lf 864795044787683484) (lf 8855464062964560855070) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 134706081079493) (lf 882803944261713956) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002361) (lf 129757136912476) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 1135033563021803622) (lf 15503532199) (lf 15503532199)) (node (lf 15705260226) (lf 1080987063388209196) (lf 15705260226) (lf 15705260226)) (node (lf 69826438291503) (lf 8191237149027105013768) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1144046256412147824) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 9298240000213807661152) (lf 16711950549) (lf 16711950549)) (node (lf 16980582645) (lf 8117234003248553295886) (lf 16980582645) (lf 16980582645))) (node (node (lf 7822230220957885309060) (lf 107212584845336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622809) (lf 7084387479601361141788) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 1112479277846396948) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224522429) (lf 8781650059574266019860) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386137229) (lf 1026927929504596020) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575611) (lf 8855301938875533361192) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846502) (lf 1062957276212330564) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141303956250849) (lf 8781532974780047196196) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 10000343173) (lf 10000343173)) (node (lf 101166412513416) (lf 864776900026302492) (lf 101166412513416) (lf 101166412513416)) (node (lf 14698586323) (lf 1144013269854912564) (lf 14698586323) (lf 14698586323)) (node (lf 1144046262788374702) (lf 8117206980551277395980) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 87420906365063) (lf 3391859) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447573) (lf 9371810764144247308312) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967087323) (lf 135804450734131) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 8117306060842591354894) (lf 2089207) (lf 2089207))) (node (node (lf 31337759285257) (lf 1008913529384468508) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026805) (lf 1080949679992668188) (lf 35738222026805) (lf 35738222026805)) (node (lf 193522637217884) (lf 16577232932) (lf 193522637217884) (lf 193522637217884)) (node (lf 141304358887647) (lf 8117450182627737239578) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105014032031887) (lf 963877535526600768) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744829) (lf 9150593959243499175976) (lf 141300197744829) (lf 141300197744829)) (node (lf 7584129065) (lf 5460866824533992112136) (lf 7584129065) (lf 7584129065)) (node (lf 3547567) (lf 8191246189211708604484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 1144006673993547816) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509764628) (lf 9298239982621621616704) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17248952557) (lf 108861046964236) (lf 17248952557) (lf 17248952557))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 1515687) (lf 9371657643955939688476) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 990866690986631176) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 8781641049076476379150) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957988797898440714) (lf 107213658357800) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810909) (lf 9150666010240467468316) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772475619) (lf 14899634270) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808577) (lf 122058407919676) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15235063971) (lf 138551552344136) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9372062974519473537064) (lf 1613893) (lf 1613893)) (node (lf 8255299691) (lf 81372987424776) (lf 8255299691) (lf 8255299691)) (node (lf 3293455) (lf 9445804952201567518828) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 286727) (lf 286727)) (node (lf 810740302977712260) (lf 1035951072684589152) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1035945575395639430) (lf 136347495497772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314358828) (lf 129751499767816) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 84122371432581) (lf 3293533) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583686701) (lf 1135012668878323776) (lf 7583686701) (lf 7583686701)) (node (lf 14967038163) (lf 1117024657037197384) (lf 14967038163) (lf 14967038163)) (node (lf 1728691) (lf 8117459182130410602508) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 117660831580246) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705081) (lf 1080949679992438812) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 12013649934) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 8707601874500905631764) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 131954482479148) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429913244) (lf 837761893560320040) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1099008066820260036) (lf 990890335318802468) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304358969585) (lf 130856782774366) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 1135039060579942512) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 1117024657037197356) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 8117459179931387346952) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887652997285959254020) (lf 3260781) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 417811) (lf 6198808653873847435288) (lf 417811) (lf 417811)) (node (lf 136354475983060) (lf 8855473108646722584676) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980549861) (lf 84671925010446) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 1035935126880305176) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 7822284264148849655836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 1062947928283119636) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104127525053) (lf 103364428267546) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 846763051944411276) (lf 1135014320561684532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819325103) (lf 954855485617012776) (lf 12819325103) (lf 12819325103)) (node (lf 7584145509) (lf 1153057307447263300) (lf 7584145509) (lf 7584145509)) (node (lf 9482770506747171700960) (lf 8191345250811324891172) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 15704899746) (lf 1026906486611935260) (lf 15704899746) (lf 15704899746)) (node (lf 14698569875) (lf 9298185936127558189114) (lf 14698569875) (lf 14698569875)) (node (lf 70926084202605) (lf 7231790286609372577804) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 783713206245908614) (lf 3252619) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702859460757) (lf 8855392002071987912728) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070931) (lf 806225706286743560) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 7305757407988951777294) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84122774184073) (lf 1135014318951071772) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064504365) (lf 8412670146501176623132) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 13153894451) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106334) (lf 8781713113267584204826) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122608365592719) (lf 1080971125838446656) (lf 122608365592719) (lf 122608365592719)) (node (lf 1153027620231151800) (lf 8855464068462118993960) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121098313) (lf 6936606350433440595976) (lf 8121098313) (lf 8121098313)) (node (lf 3227913) (lf 8191345268403510935620) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3260747) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 116557896908844) (lf 3154436111) (lf 3154436111)) (node (lf 121510330785989) (lf 9372081002112122585152) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007699) (lf 130851279847436) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 1466535) (lf 6862945485923151052828) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 1153057303420731400) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816699) (lf 6936669407425293664276) (lf 17114816699) (lf 17114816699))) (node (node (lf 120407194837147) (lf 954870334661230632) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714816837451367415836) (lf 756691601769955358) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315693667) (lf 15838666860) (lf 7315693667) (lf 7315693667)) (node (lf 70926889590897) (lf 108864805060676) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 29140078370853) (lf 963886881576763476) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940559313576148996) (lf 864790088797028396) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 7305577260705321746440) (lf 16846266603) (lf 16846266603)) (lf 3277077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 1144037463741677664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899512329) (lf 1008922871206674476) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091621) (lf 7231862342004387381256) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 684626317392527492) (lf 3277151) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4362444841) (lf 1008922874427998292) (lf 4362444841) (lf 4362444841)) (node (lf 14430036119) (lf 1144050653250650184) (lf 14430036119) (lf 14430036119)) (node (lf 8121131109) (lf 8707854071681992327180) (lf 8121131109) (lf 8121131109))) (node (node (lf 117110136316053) (lf 131954482741360) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 7084333436405832597532) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938719) (lf 846754799298174990) (lf 52232909938719) (lf 52232909938719)) (node (lf 139105067180253) (lf 7305793440084505690132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10478164998020038606868) (lf 954870335063883822) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 1026913080728453160) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 1062947929356861476) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358904001) (lf 140753461313646) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 335909) (lf 1144052852273938499) (lf 335909) (lf 335909)) (node (lf 1966304) (lf 1144050653250650156) (lf 1966304) (lf 1966304)) (node (lf 140203907735787) (lf 9445624753240890982408) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10470162573) (lf 3211631) (lf 10470162573) (lf 10470162573)) (node (lf 1466515) (lf 9297942723055982067736) (lf 1466515) (lf 1466515)) (node (lf 136354475983000) (lf 9372026979807314968678) (lf 136354475983000) (lf 136354475983000)) (node (lf 16443547829) (lf 107761669537806) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 1144021517937393688) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 8855301932278463594524) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621479638) (lf 10335739930) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872513899808129212) (lf 122056126218266) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651824268) (lf 954870335869190202) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325167) (lf 1080956277062434856) (lf 17114325167) (lf 17114325167)) (node (lf 8121098343) (lf 1153057307581481030) (lf 8121098343) (lf 8121098343)) (node (lf 9482761497348356702400) (lf 9445795905419894161444) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 4094009381) (lf 1144000076923781148) (lf 4094009381) (lf 4094009381)) (node (lf 51132995624981) (lf 1135012667535720512) (lf 51132995624981) (lf 51132995624981)) (node (lf 8657969263) (lf 84671790792716) (lf 8657969263) (lf 8657969263))) (node (node (lf 95668115988614) (lf 3449251) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424759956) (lf 9298239960631389061144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846119067) (lf 9127780360) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 8707745986390446866446) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268876937) (lf 954870333990141982) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860077) (lf 9150593952646429409308) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821469) (lf 13288128563) (lf 17248821469) (lf 17248821469)) (node (lf 9408965512754617893054) (lf 120957285662756) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552459918) (lf 116561319460936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 8855473075661373751336) (lf 565315) (lf 565315)) (node (lf 13282196226605658701864) (lf 8190984947447971807240) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3244301) (lf 9445795923012080205892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 126453501706284) (lf 7449468943) (lf 7449468943)) (node (lf 16443482325) (lf 1144030862041055304) (lf 16443482325) (lf 16443482325)) (node (lf 2007267) (lf 7305649320498383061004) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 3178881) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023615) (lf 7895963154052764991516) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 806234502648332300) (lf 139103053766869) (lf 139103053766869)) (node (lf 2072701) (lf 8781343814799604269076) (lf 2072701) (lf 2072701))) (node (node (lf 837756402579759250) (lf 1035935127954047016) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472891) (lf 963857187447603230) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 15972884590) (lf 7315693637) (lf 7315693637)) (node (lf 70926889525313) (lf 130855037943876) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88253503491431971867082756) (lf 1080980471888609364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125357547602052) (lf 954865381221548076) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958123) (lf 9445399573259522048008) (lf 1958123) (lf 1958123)) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 1135032463510175844) (lf 6912598055) (lf 6912598055)) (node (lf 12175328519692063621130) (lf 1008923970718318636) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 138554371817700) (lf 8781388844198808289288) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 756688309946753156) (lf 3514795) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1369155862459154472) (lf 1144037460319125600) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14430150809) (lf 9298185950421209350228) (lf 14430150809) (lf 14430150809)) (node (lf 8389566549) (lf 9445795892225754628108) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822122132367603810436) (lf 878287699444989976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 6862999529118679597084) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 12013699092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719069) (lf 8117459186528457113620) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 878304193998700596) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341883) (lf 9297996775047603634216) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 1112510066856788028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304224751809) (lf 8707709969688055742500) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483200005) (lf 3195197) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 756690508969213980) (lf 101716168319113) (lf 101716168319113)) (node (lf 16107962512) (lf 9297996781644673400884) (lf 16107962512) (lf 16107962512)) (node (lf 140203907735727) (lf 8707863076682223829000) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93091568025198314593337380) (lf 7822284261949826400280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869907) (lf 9372081032898448162936) (lf 6241869907) (lf 6241869907)) (node (lf 1040503) (lf 129751902421006) (lf 1040503) (lf 1040503))) (node (node (lf 14429642887) (lf 878307490923020316) (lf 14429642887) (lf 14429642887)) (node (lf 12819325083) (lf 954848888547246108) (lf 12819325083) (lf 12819325083)) (node (lf 1144036915530088606) (lf 882803943590625306) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711704186634747998) (lf 7231862351899992031258) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52228882882575) (lf 1116999922454822970) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592317) (lf 8412670153098246389800) (lf 4362592317) (lf 4362592317)) (node (lf 8121016361) (lf 1153057309057876060) (lf 8121016361) (lf 8121016361)) (node (lf 3252619) (lf 8781532987974186729532) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 7315365933) (lf 1026913083681701928) (lf 7315365933) (lf 7315365933)) (node (lf 64327672045589) (lf 9298167925027583557696) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056881) (lf 8191048000041778364428) (lf 1056881) (lf 1056881))) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (node (lf 516119) (lf 7084261378811794538524) (lf 516119) (lf 516119)) (node (lf 68725718605909) (lf 846751500763291656) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 8191246159524894654478) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1080971123556745246) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 9150611967044938924060) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181475939) (lf 14765416540) (lf 7181475939) (lf 7181475939)) (node (lf 70927023841377) (lf 140748495257636) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6644080675) (lf 125357412614216) (lf 6644080675) (lf 6644080675)) (node (lf 1614019) (lf 9150666016837537234984) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 78074452492296) (lf 1925227) (lf 1925227)) (node (lf 3162383) (lf 9445795924111591833670) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740061028098481635332) (lf 3359063) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819226767) (lf 139647641436204) (lf 12819226767) (lf 12819226767)) (node (lf 16443416725) (lf 1144037459110920264) (lf 16443416725) (lf 16443416725)) (node (lf 2023651) (lf 7305757406889440149516) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 107212988088350) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 8855193845887406506012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 1112497969007476748) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492541) (lf 108861583835156) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 981886983952621714) (lf 1144021519011135528) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557138589) (lf 9298023791147809767454) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930162274341) (lf 17180917879) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926620958785) (lf 129755660517446) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274414894044026257412) (lf 1008923977362178134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 1144016568389681196) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792478821) (lf 8707556831907562078216) (lf 68726792478821) (lf 68726792478821)) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3457315) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 1135024766928781398) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200121538) (lf 117653516124204) (lf 126458200121538) (lf 126458200121538)) (node (lf 13429734148749317144620) (lf 108860778528776) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 84122371432583) (lf 3178845) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664227982) (lf 1035933477075992640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 1080990361923141704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056371) (lf 8707745985290935238668) (lf 2056371) (lf 2056371))) (node (node (lf 86321931657363) (lf 107215269789760) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639541) (lf 85766739165212) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 1153057303689166860) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 140747421515796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025421) (lf 13086818348) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135012671898730676) (lf 9298185920734395400222) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 134706081079461) (lf 1112496871106445348) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002353) (lf 130856648556636) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 1144040757645852683) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 1135030259721961516) (lf 6375989319) (lf 6375989319)) (node (lf 69826438094895) (lf 8707745983091911983112) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1206980094170578948) (lf 3178861) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 434227) (lf 1135043455203901560) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 9298276029010826690656) (lf 15101239449) (lf 15101239449)) (node (lf 16712114405) (lf 8191020979543525720078) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 954870333587488792) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405299277976) (lf 8855274910680699322396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025195679) (lf 846758097833058324) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664527069) (lf 8781713109969049321492) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 1035935128759353396) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 9150449844055423057960) (lf 12953575599) (lf 12953575599)) (node (lf 1108012517094375590) (lf 1112518863486812228) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141303956250817) (lf 8117459195324550135844) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 101166412497032) (lf 85771571232796) (lf 101166412497032) (lf 101166412497032)) (node (lf 14295916691) (lf 8855392017465150701620) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 5682263784414951669772) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96216999387271) (lf 3424627) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 1008889885857742872) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853203) (lf 806221308240166920) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 8191093037137563779086) (lf 2023655) (lf 2023655))) (node (node (lf 1261038683667218452) (lf 1026927927893983260) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738222026797) (lf 1116978477548503068) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101321437) (lf 12616958003) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887615) (lf 8707745992987516633114) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606218076303) (lf 1008913531800387648) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197728441) (lf 9298167911833444024360) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121000009) (lf 5682227753418909384712) (lf 8121000009) (lf 8121000009)) (node (lf 3383707) (lf 8707755023276515573828) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 102264245534764) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804051) (lf 9372026958916594040896) (lf 14832804051) (lf 14832804051)) (node (lf 140753663541484) (lf 120955675049996) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 1515671) (lf 756690502258327580) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 990866692798906376) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 9445795893325266255886) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957989897410068490) (lf 878300894658461736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570745373) (lf 9298239962830412316700) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 16577708126) (lf 15504007331) (lf 15504007331)) (node (lf 70927023743073) (lf 129754989428796) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1368227) (lf 139646433034251) (lf 1368227) (lf 1368227)) (node (lf 55531042054213) (lf 9372080988917983051816) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355992209000642732130) (lf 6051198663690790535176) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3326223)))) (node (node (node (node (lf 548871) (lf 3326245) (lf 548871) (lf 548871)) (node (lf 1026919682362613922) (lf 1080987068958376032) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4899528773) (lf 138546787188780) (lf 4899528773) (lf 4899528773)) (node (lf 132507057873125) (lf 130851011411976) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 92919001325701) (lf 3342685) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362461225) (lf 1144019868133081152) (lf 4362461225) (lf 4362461225)) (node (lf 14430134471) (lf 1135039055815114824) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056518695862450) (lf 8707754992490189996044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339658901) (lf 123158389719136) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639529) (lf 1116978477548273692) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 9530433550) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768237) (lf 7231970434992514236436) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51129237020685) (lf 136352529055788) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898681500) (lf 864783491727196200) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1099008066820260004) (lf 1112510065246175268) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358969569) (lf 140752387571806) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 872488965) (lf 3473719) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 1144046259834699888) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 1135039055815114796) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567638062) (lf 8191246156226359771144) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85771571798148) (lf 3309933) (lf 85771571798148) (lf 85771571798148)) (node (lf 1482931) (lf 7084252369413516525592) (lf 1482931) (lf 1482931)) (node (lf 123159665344664) (lf 9150621013826612281444) (lf 123159665344664) (lf 123159665344664)) (node (lf 16980549845) (lf 8117261024846317568014) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 1080971123154092056) (lf 10671562903) (lf 10671562903)) (node (lf 11585104750433446281242) (lf 8265006121918684200988) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 122610245099679) (lf 1112518860265586708) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131228) (lf 107762474844186) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990878240020267148) (lf 1144021519816441908) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325087) (lf 1008898681950765096) (lf 12819325087) (lf 12819325087)) (node (lf 8121016421) (lf 990900775847247923) (lf 8121016421) (lf 8121016421)) (node (lf 9482770506747171569856) (lf 8707854084876131860516) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 15704998062) (lf 1035913685866692636) (lf 15704998062) (lf 15704998062)) (node (lf 8043744303020015894674) (lf 1008911876090298432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584211053) (lf 7305577262904345001996) (lf 7584211053) (lf 7584211053))) (node (node (lf 86871083442310) (lf 3375481) (lf 86871083442310) (lf 86871083442310)) (node (lf 134702322458773) (lf 9298167903037351002136) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846151899) (lf 693629112828510216) (lf 16846151899) (lf 16846151899)) (node (lf 17249018101) (lf 8117414147233648443406) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 1144021518205829148) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 8265105201110486532124) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821471) (lf 13154803780) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106302) (lf 103365099356196) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 855771350710796430) (lf 1116999922857476160) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922748) (lf 9150611973642008690728) (lf 140750441922748) (lf 140750441922748)) (node (lf 8121098281) (lf 7231754255613330292744) (lf 8121098281) (lf 8121098281)) (node (lf 3326217) (lf 8707854102468317904964) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (node (lf 7449468967) (lf 117657408553004) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785941) (lf 1035944469373550664) (lf 121510330785941) (lf 121510330785941)) (node (lf 111830139851395718072385586) (lf 140746884644876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 7084306414808068325404) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 806225706555179020) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846250171) (lf 7231817312605183361044) (lf 16846250171) (lf 16846250171))) (node (node (lf 120409073885339) (lf 963877533915988008) (lf 120409073885339) (lf 120409073885339)) (node (lf 95509714830349899516968988) (lf 8412471989217083588638) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6778806341) (lf 16577822828) (lf 6778806341) (lf 6778806341)) (node (lf 70926889590881) (lf 120959433146436) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528357437477) (lf 1008922877850550356) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940565910645915652) (lf 1026919677798285356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941739) (lf 8117233999950018412552) (lf 1941739) (lf 1941739)) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 1106053) (lf 1106053)) (node (lf 1026919682362613892) (lf 1035953271707844708) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1477220814650114056) (lf 1117009263874179116) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1135039063399416036) (lf 8117306057544056471560) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 756683911430455428) (lf 3318163) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583670313) (lf 1135023663994601556) (lf 7583670313) (lf 7583670313)) (node (lf 9076798001593970114710) (lf 1144052852273938504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 8781641047976964751372) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136348821) (lf 136352529252472) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 783712101901647900) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 882783596854009870) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180221) (lf 8117450179329202356244) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478164998020038557708) (lf 1026927929101942830) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523358271) (lf 1080956277062205480) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820014244) (lf 882808893070671932) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141304358772929) (lf 7231970443788607258660) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 1144052856904466556) (lf 2751766537) (lf 2751766537)) (node (lf 1835152) (lf 1144052852273938476) (lf 1835152) (lf 1835152)) (node (lf 132507192090799) (lf 8191345235418162102280) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10470137988) (lf 3244399) (lf 10470137988) (lf 10470137988)) (node (lf 1482805) (lf 9371729699350954491928) (lf 1482805) (lf 1482805)) (node (lf 136354475966616) (lf 9298276037806919712880) (lf 136354475966616) (lf 136354475966616)) (node (lf 16443416757) (lf 108861181181966) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 878294296783290396) (lf 14429642899) (lf 14429642899)) (node (lf 12685107355) (lf 9150449837458353291292) (lf 12685107355) (lf 12685107355)) (node (lf 1008928926708973726) (lf 16577151002) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445872510601273245884) (lf 129752707727386) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1302559) (lf 1008913531397734458) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1116985074618269736) (lf 17114325151) (lf 17114325151)) (node (lf 7584145481) (lf 1112511168515915868) (lf 7584145481) (lf 7584145481)) (node (lf 3162371) (lf 7305793462074738245692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3020201997) (lf 92368640770088) (lf 3020201997) (lf 3020201997)) (node (lf 46734814781461) (lf 1144019866924679232) (lf 46734814781461) (lf 46734814781461)) (node (lf 8657969261) (lf 6936669403027247153164) (lf 8657969261) (lf 8657969261))) (node (node (lf 79724190736521) (lf 3506553) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 9372026936926361485336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 16577003528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 8781532962685419290638) (lf 2056315) (lf 2056315))) (node (node (lf 12416393365) (lf 963877533244899358) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 9298167905236374257692) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821469) (lf 13289021510) (lf 17248821469) (lf 17248821469)) (node (lf 2105473) (lf 122056797306916) (lf 2105473) (lf 2105473))) (node (node (lf 999903581552427150) (lf 117660831105096) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 581699) (lf 9150620980841263448104) (lf 581699) (lf 581699)) (node (lf 13282160192310947151912) (lf 8707493781512778776584) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3260685) (lf 8191345269503022563398) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 131951059927084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832803989) (lf 1144031961552699464) (lf 14832803989) (lf 14832803989)) (node (lf 2007251) (lf 8117306059743079727116) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 3211649) (lf 1220629) (lf 1220629)) (node (lf 1368215) (lf 8264898035527627112476) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 882803942651101196) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889607277) (lf 90169885884436) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 981871590655615122) (lf 1080971124227833896) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399665309) (lf 1008893184392396830) (lf 103916399665309) (lf 103916399665309)) (node (lf 7315693605) (lf 16577839214) (lf 7315693605) (lf 7315693605)) (node (lf 70926889394241) (lf 140750642741316) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88255274414894044227608610) (lf 1117009268907638868) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026937276495052932) (lf 1080966172666970156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925347) (lf 84671522357256) (lf 1925347) (lf 1925347)) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 1144039662764933220) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 1117010363385823276) (lf 1794243) (lf 1794243)) (node (lf 138554573168868) (lf 9445471630853560107016) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 106507) (lf 3359079) (lf 106507) (lf 106507)) (node (lf 1369155863667130412) (lf 1135032460087623780) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 16711950551) (lf 9150666041026793046100) (lf 16711950551) (lf 16711950551)) (node (lf 8389566517) (lf 9445804899425009385484) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957885309074) (lf 878294296514854936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711688377) (lf 7084360458003596869660) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 9933086740) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719037) (lf 8707754996888236507156) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386186381) (lf 878307492533633076) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228243487) (lf 864783492264230952) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 891820490371940420) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224686305) (lf 8117450188125295378468) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (node (lf 828755251310133384) (lf 85771571003420) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5839167571) (lf 7822284277342989189172) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 9445795890026731372552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337364) (lf 8265006119719660945432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869851) (lf 135798813253640) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 130851414065166) (lf 974951) (lf 974951))) (node (node (lf 7895918115861830975622) (lf 107212853280796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845856923) (lf 1008892084880998428) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 1112510064575086618) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 7231970438291049119770) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10551960982613777399830) (lf 1144021520219095098) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575929) (lf 8855392010868080934952) (lf 4362575929) (lf 4362575929)) (node (lf 6912811049) (lf 1071986465699643500) (lf 6912811049) (lf 6912811049)) (node (lf 3318163) (lf 9445615774628938547260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 1080956279210246184) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 9371954901322555981888) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 90169349013516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724123619464) (lf 3375485) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123072213014) (lf 7895918118056491204636) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 51133398294557) (lf 846775145363636232) (lf 51133398294557) (lf 51133398294557)) (node (lf 8523833403) (lf 8707754993589701623822) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 1116999920575774750) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221912093) (lf 9298185919634883772444) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504023779) (lf 14764925020) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841345) (lf 107764756545596) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10699552943005363372067) (lf 126456924258376) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1630403) (lf 9298239969427482083368) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 8117206978352254140424) (lf 7449976939) (lf 7449976939)) (node (lf 3211535) (lf 9445804931310846591046) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143286557491204) (lf 3408215) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040583343) (lf 1035930178541109306) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206597) (lf 1035953265466703944) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023635) (lf 8117414146134136815628) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 107213659177000) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 9150341751067296202780) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 990890333708189708) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889361469) (lf 120956211920916) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1286173) (lf 107214061027372) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 1080950779504295966) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681093) (lf 17181892736) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926084087873) (lf 130855172161606) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 88255274414894044227608580) (lf 1026938375871692886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848834) (lf 1080969471201902636) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129722662957) (lf 9445426594857286320136) (lf 62129722662957) (lf 62129722662957)) (lf 3326235))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 125905424130181) (lf 1144031966183538774) (lf 125905424130181) (lf 125905424130181)) (node (lf 117661100425350) (lf 125351037042732) (lf 117661100425350) (lf 117661100425350)) (node (lf 13429788193594314407980) (lf 120955406614536) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 92918464454791) (lf 3195229) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154485289) (lf 1080969473349779520) (lf 3154485289) (lf 3154485289)) (node (lf 12618104419007622332438) (lf 1117019159478976584) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 8781532961585907662860) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190675) (lf 13087408200) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543145) (lf 954848888547016732) (lf 4362543145) (lf 4362543145)) (node (lf 1135028616763703452) (lf 693632411363393550) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672121417788) (lf 6936714443421567451156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069837) (lf 125357412614188) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808194401697948) (lf 9371972897029367824414) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497435301) (lf 891802890870874148) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002337) (lf 140752253354076) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 1144040762276560998) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 1144037459110920236) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567834702) (lf 8781532959386884407304) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1206988890263601156) (lf 3195245) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 483379) (lf 1144050654458658936) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 9372063005305799114848) (lf 16711852185) (lf 16711852185)) (node (lf 16712114389) (lf 8707529813608332689422) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 1008913529116033048) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 882803943187972116) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527037) (lf 9445804903823055896596) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730837) (lf 1080971125033140276) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575583) (lf 9298023796645367906344) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720617126) (lf 1071964475467087940) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141303956119745) (lf 8707755005684329529380) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 13221568645) (lf 13221568645)) (node (lf 15772115119) (lf 954848892573876252) (lf 15772115119) (lf 15772115119)) (node (lf 14698602707) (lf 9298023806540972556346) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 96217938927759) (lf 3473779) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996881045) (lf 1080947480969412632) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846135515) (lf 1112466082901360648) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 8707601871202370748430) (lf 2023639) (lf 2023639))) (node (node (lf 10330428896601853558792) (lf 1080971123422527516) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026781) (lf 1134992876326420508) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321437) (lf 12617932860) (lf 15101321437) (lf 15101321437)) (node (lf 140204578824415) (lf 8707755000186771390490) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592731) (lf 1026927930309902400) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115624304824) (lf 9371954888128416448552) (lf 106115624304824) (lf 106115624304824)) (node (lf 8120999977) (lf 76974940848136) (lf 8120999977) (lf 8120999977)) (node (lf 3178761) (lf 8781541999571487998020) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 105562780467244) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14295916741) (lf 9298276011418640646208) (lf 14295916741) (lf 14295916741)) (node (lf 1007733) (lf 122055186694156) (lf 1007733) (lf 1007733))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 2023609) (lf 6420223628153316507676) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 1062947927477813256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816747) (lf 84672327663636) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421711769747) (lf 878307491728326696) (lf 87421711769747) (lf 87421711769747)) (node (lf 95507501207548606221221916) (lf 9298275991627431346204) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8634112179769926238370) (lf 15838576691) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743041) (lf 130854501072956) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1859747) (lf 139646433034307) (lf 1859747) (lf 1859747)) (node (lf 11953940565910847266882) (lf 95662343831596) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040960235) (lf 6936642379230459625480) (lf 16040960235) (lf 16040960235)) (lf 3195157)))) (node (node (node (node (lf 286731) (lf 3375405) (lf 286731) (lf 286731)) (node (lf 1026913085091496068) (lf 1117015865977405536) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 40136939708425) (lf 139646433034284) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 140746616209416) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 92919001391241) (lf 3162463) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583686697) (lf 138548129792072) (lf 7583686697) (lf 7583686697)) (node (lf 14967038151) (lf 1144046255204073544) (lf 14967038151) (lf 14967038151)) (node (lf 2007157) (lf 8781541968785162420236) (lf 2007157) (lf 2007157))) (node (node (lf 117108525703317) (lf 125357412974692) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639513) (lf 1134992876326191132) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 16577052686) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768221) (lf 8117414150532183326740) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51131384569877) (lf 138551552344108) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592315) (lf 92363808931880) (lf 4362592315) (lf 4362592315)) (node (lf 1062975421309026468) (lf 999897534573559844) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304358969537) (lf 130857722298476) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 7449731087) (lf 1144046255204073516) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332299202606) (lf 8707754990291166740488) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85771571798148) (lf 3342701) (lf 85771571798148) (lf 85771571798148)) (node (lf 1532083) (lf 702645109585575960) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227672) (lf 9150666049822886068324) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549813) (lf 90169483231246) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 1116999920173121560) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957909018) (lf 8412580074508629049372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612319) (lf 10335182874) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345131196) (lf 108861986488346) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282651873428) (lf 878307492936286266) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325179) (lf 1026913080728682536) (lf 17114325179) (lf 17114325179)) (node (lf 6913040457) (lf 1112510067527876678) (lf 6913040457) (lf 6913040457)) (node (lf 9482770506746634698944) (lf 9445723847825856102436) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 15704998050) (lf 1116978479159509020) (lf 15704998050) (lf 15704998050)) (node (lf 1744981) (lf 1080969471201968192) (lf 1744981) (lf 1744981)) (node (lf 8657969263) (lf 8117234002149041668108) (lf 8657969263) (lf 8657969263))) (node (node (lf 95667176464518) (lf 3408249) (lf 95667176464518) (lf 95667176464518)) (node (lf 6936804533563976614036) (lf 9371954879332323426328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967070875) (lf 9127223304) (lf 14967070875) (lf 14967070875)) (node (lf 16712114361) (lf 7305793436785970806798) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893321) (lf 878300893987373086) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 9371909845535072895004) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821471) (lf 13154312260) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099733975230) (lf 107763145932836) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999886538786652302) (lf 1135014321366990912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922744) (lf 9298185926231953539112) (lf 140750441922744) (lf 140750441922744)) (node (lf 7583899689) (lf 7305541231908302716936) (lf 7583899689) (lf 7583899689)) (node (lf 3178765) (lf 8781641078763290329156) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 4228243471) (lf 123154966773804) (lf 4228243471) (lf 4228243471)) (node (lf 117112149942421) (lf 1080980466318344264) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023669) (lf 6936714439023520940044) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1564839) (lf 756690504137375772) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 12013633548) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846119099) (lf 8117261028144852451348) (lf 16846119099) (lf 16846119099))) (node (node (lf 102815008776339) (lf 1008913530189774888) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557187765) (lf 864777994169057310) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162520101) (lf 15972810803) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889590849) (lf 122058944790596) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894308389) (lf 1026937276360065108) (lf 55528894308389) (lf 55528894308389)) (node (lf 125358554259650) (lf 1135006070465789996) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943843) (lf 8191020976244990836744) (lf 16040943843) (lf 16040943843)) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1080989267981631588) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 1135023662652096556) (lf 876623) (lf 876623)) (node (lf 131957302051044) (lf 8191093033839028895752) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 756688309476966532) (lf 3342687) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7583834157) (lf 1117015862554853472) (lf 7583834157) (lf 7583834157)) (node (lf 15101255893) (lf 8412724220483030745172) (lf 15101255893) (lf 15101255893)) (node (lf 8121131061) (lf 9445723834631716569100) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136283269) (lf 138551552508028) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 8855220867485170778140) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 1062947927880466446) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 8707745989688981749780) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 1080971124630487086) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 1134999473395957800) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 891816085010481203) (lf 1892455) (lf 1892455)) (node (lf 141304224751857) (lf 7305757420083579682852) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 2483134469) (lf 2483134469)) (node (lf 335881) (lf 83572547747864) (lf 335881) (lf 335881)) (node (lf 1966224) (lf 1144009971320029230) (lf 1966224) (lf 1966224)) (node (lf 140203907735783) (lf 8707854069482969071624) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171471) (lf 3260783) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 7084360455804573614104) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 9372063014101892137072) (lf 1794139) (lf 1794139)) (node (lf 9298276040562678857908) (lf 120955809267726) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546503) (lf 878300893853155356) (lf 10671546503) (lf 10671546503)) (node (lf 16845873339) (lf 9298023790048298139676) (lf 16845873339) (lf 16845873339)) (node (lf 1144037465621479582) (lf 738675004706947098) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 2089087) (lf 130852219371546) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915343) (lf 1026927929907249210) (lf 52228882915343) (lf 52228882915343)) (node (lf 9371810785588751483038) (lf 1134999473396187176) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7584145449) (lf 1062970470351863900) (lf 7584145449) (lf 7584145449)) (node (lf 3195139) (lf 8117450201319434911804) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 864783497096069160) (lf 7315234853) (lf 7315234853)) (node (lf 64327672045637) (lf 8855446067257749012544) (lf 64327672045637) (lf 64327672045637)) (node (lf 925805) (lf 7231817308207136849932) (lf 925805) (lf 925805))) (node (node (lf 9731956877) (lf 3539321) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 9372080980121890029592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 738665109102297096) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 9445615749340171108366) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416393353) (lf 1008913529518686238) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 9371954881531346681884) (lf 35738221977645) (lf 35738221977645)) (node (lf 2105569) (lf 16577511494) (lf 2105569) (lf 2105569)) (node (lf 70927023841401) (lf 129753378816036) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1335331) (lf 123151745351747) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 9298194933431208296488) (lf 680003) (lf 680003)) (node (lf 13282196226605658472488) (lf 8781280757807751200776) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3293453) (lf 8707863110767084290118) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 11745419407) (lf 136349106503724) (lf 11745419407) (lf 11745419407)) (node (lf 16443416773) (lf 1117015860944044104) (lf 16443416773) (lf 16443416773)) (node (lf 2007219) (lf 8707601870102859120652) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 107212585435160) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023591) (lf 8412471988117571960860) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 1112496869495832588) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019293) (lf 103364025614356) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 981886983952629915) (lf 1116999921246863400) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100906021045) (lf 1116979577059901470) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852564549) (lf 17180917811) (lf 7852564549) (lf 7852564549)) (node (lf 70926621089889) (lf 120959567364166) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 88255274378863047984037892) (lf 1135023667417153620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 1116994970222805036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056427) (lf 7231817306008113594376) (lf 2056427) (lf 2056427)) (lf 3195163)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 1080990367493259366) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 1144031961552699436) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 7305757404690416893960) (lf 1957999) (lf 1957999))) (node (node (lf 122891) (lf 3457383) (lf 122891) (lf 122891)) (node (lf 1369155863667130408) (lf 1080990364070707302) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 15101255833) (lf 9298185957018279116896) (lf 15101255833) (lf 15101255833)) (node (lf 7852564533) (lf 5682263785514463297550) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230218758660702340) (lf 878300893584719896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416524441) (lf 810733699665920028) (lf 12416524441) (lf 12416524441)) (node (lf 105785658223678075989245982) (lf 16577101844) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224653533) (lf 9445624759837960749076) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572230797) (lf 107214463893556) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341871) (lf 8265006128515753967656) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 990899682174271556) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686273) (lf 8191237164420267802660) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630814725) (lf 3309885) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513444) (lf 783712106733486108) (lf 101166412513444) (lf 101166412513444)) (node (lf 102157552558725185994768402) (lf 8412580087702768582708) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1144046262788374758) (lf 9445804897225986129928) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9961593105864873598986) (lf 3482023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93091568007182266614972436) (lf 8855301930079440338968) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255168603) (lf 2023475) (lf 8255168603) (lf 8255168603)) (node (lf 974935) (lf 140747018862606) (lf 974935) (lf 974935))) (node (node (lf 1253401) (lf 954870333855924252) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 1026906483658915868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 11006271524) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711704186634616894) (lf 8117414153830718210074) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10551960982613777367054) (lf 107215269199936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8657575997) (lf 8412724196293774934056) (lf 8657575997) (lf 8657575997)) (node (lf 8121098341) (lf 1153051255569743923) (lf 8121098341) (lf 8121098341)) (node (lf 3326211) (lf 8117459208518689669180) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 1116985076229275688) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544308438262509879364) (lf 8855464081656258527296) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194349) (lf 103363488743436) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 1515699) (lf 8264852999531353325596) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 882803942382665736) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114833147) (lf 9445624756539425865742) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590831888008332066826) (lf 1144021518340046878) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311917) (lf 8855473069064303984668) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772459235) (lf 16577691740) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808625) (lf 108864268189756) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 11208532131) (lf 131954482479176) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 9372026945722454507560) (lf 1728707) (lf 1728707)) (node (lf 7315742819) (lf 9445372551661757775880) (lf 7315742819) (lf 7315742819)) (node (lf 3244303) (lf 8781650099156684619868) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040452239) (lf 105562780532800) (lf 16040452239) (lf 16040452239)) (node (lf 9003002017000365523092) (lf 1080989262411497544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023603) (lf 7305793435686459179020) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 13087408172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543157) (lf 9297915703657241051164) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 1112510063635562508) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329366109) (lf 122055723565076) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15944730714125) (lf 107214463729708) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472861) (lf 1144001175227007006) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 846766893926080548) (lf 130307497681061) (lf 130307497681061)) (node (lf 116061638510497148659695712) (lf 140750776959046) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 99517145063587) (lf 1035945575126450262) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 1116998268757737516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930605) (lf 90169080578056) (lf 68727060930605) (lf 68727060930605)) (lf 3391773))))))
set_option maxRecDepth 524288 in
private def p36308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20604180010101460e02c913aa3030f6c280847d08d645d28bfc1010fd3232c3f447f58fea2364427487f91a621fa8bec3e10bea108a8bcc5f722f145ee03180d9019945e62fa868ca2ef007c124513f84fe44fa8bac42322e717c42f7868ca2e3094400f80d2a2df0c9c128516d87b6011c1f9501384d206d40694549898615248588536914f404c453516b804a108a8b4c13f0235459e193824ea2cb133c0bb516383ce09428b0c6610e86190a8afc04b016945761f0868ca2b7130c89c515983c2092241dc81711b620ea8abc53f09d5455615a81fca2a70b1408f5151802e05e28a7c44f09d94536025914b83c2082a8a4c0d720b5451e03180d9019d45164558369107b22e441e4e8d84b6096474647d990821f628a1c01f019d45062f9824c910f236c443513f8be6190a89ec4750a0544ee11b807ea27317cc211454989861d0c2a48536a26f09fc89ac5f320dd1cd60748734a2670c9c898c5f304a144be07484cf02e944b601680a6a2571b1c361853aa2531b1c3618532a24f072c1d980d2a24b07840144fb18ae615e47d8512385d61a242d1508d8d861b448465121806615e411a88a191420faa88fc02d00fd447619a81768ff722e43fd511b83c20942388c7110e3a1a3288cc233209d445e36884b2a22b0784107511384ba444688480a6a21f1c0413281910c0e3ffc054510d915a222a885c2b3056200a2884cfff0c0d441e11b8bb2a20b1bcc1dc87aca09b00b411b904ca2071ecc31d87aca20309fc0674819912a206286fc03921bd43fe01a80ab1ffe1812456c895115943f621085348c6718cc21150898d860ebc844474f8d861d3a87dc04707e943e61908242a1ef0ab4086831505a543d633084388fb71f6c46c87c690df21bc20d50f38fa601fc3e5c8cb0f9543c63ee90ef91b6229a876c3a90f260f3a195c2a702ba0caa875c2a7065523a617282e10399239e47488e68da71b0419086d2a1d313040db815ea1cf0bc41e750e5a1ba029a428c8db10a1438e0af90e1a0061f3a86fc0a507d243763ec884110b1436e42f88cb0fbd212e425884d11c943660a980929043234c41050d781f60af2419c8e9106543560c38eeca1a70c4c12150d184461692168c6ab06320ab41be820505a1433e36086d2a1071b0484150cd891e14d2865c4650d19432635586130e59431e1d383cea18b1b041909082a1871a0c39850c18766190285cc31907520f2272cc1130a0521ee85c887a904b063c72c47c38f86209215ec2a5057942fe36186df0e9521d64708874a17b060c79650bb855a0df418886af05a5422e362908aa17323a446650b7908e234646988d0a16b1aac39850b38f82235216bc2ad05ad42c636f872ea15f207c46750ad876a07320e9c4750241073e0e782f103a542ae73190a9881a3982853cf2d081a3cba852c1831ca5428e35586130b163c3e340872c9dd73bac0c38f0ea1431abc398509f8f86212a84ec5510a05426e2a88500a13315742c547f191a61fc284bc0f50289227e45f889ea12b1b04352908b05c61b4a849c6c10d520c5c36948c18fda05123e2c7c5118219b2848d0750fd9423e40f87eea11b0b8c170874d0d02168a845c55d0b49207e470881ea1131bac3a748278f8a209c16e489d91d22272843c0791bd210346f55085845618e42d350838d461b4a840c6df0d1941fe35982d48fe7061c77e47c18f821fca83ec2af0d861bac346507b855a0b4216ac2ad05a941e60a98096872f0e5c83bc6db06530a9c194507591d221ea839c6df0e9941c62f6906f83c2092a3f5c8b90fd51cd62648174859f0ab416747338e6a19c439945958d0216322c7c6c5044e15942d143d18b1e19cc2ca43cd87a20b841e6506d98c232d43ae8cb6a0d703a40ba5069809a02ba833c6b10b1541963ca83a90e9d418e18f8242a0c30124057505f891e101a82ed0450ae6228642b85d50f7b1ef4450505b809602c282cc8a910a7232c42944898d7e122282bc049034a02ba82ac04d07e510261ee8408a0a701340584813917e204a122c2230b4d090612082e304894146115855d0b45413e01b8255209b029c825c29b20931f4446d88169fe703340678095012604e41d8831f1fe540862089020a087195c821504782fa141a822c3d30ae600cc1f547bb814e1f4c3dd885307d5410e2b98604a08313ac81fc7d5207b22e4444503b87a615ec01f83eaa073110c34650378d561a3281ac031046a01fa819c5ed084540c62f38422a05f079c346502d90ae202e44a880aa057197c2f38616a05309cc05e50278b1a197c2d15025899e108a7fec0371ffa029e04e80a6a04700fc118840f2043017c03f501f803202c205ec09f0179407601f82330af207da80dc09501260c7c11f501986360f3a80bc8e11185216e46c885aa02b201c809c8db0f9140463268604a01f0b7440e88e9104d4036013801907e5402e03080bca013197c21b4ff5876a1b7c7fa50078f9e401646c87daa00723643fa50018fee236c3ee4fff915a22543eb4ffd83ee3fee3e988099196202216dc2d905b60f027fcc4df0d361c1244cc89b11313fde21e84849feb1b0c29487870e9d3fce362822305f53fc61d786eb067d3fbe100820700513fb611585a89fd716ac2d78c8a987f0c141858c3e9fd3088c2d14fe7892a04c425a4fe585fe0a940f883570575) (ReplayFast.packedGroup 6 0x4952931c6f30c2949863e780aaa4bf0ebc3758752a243109c890525d8ca2413244fc55d0b4520a644f8828a4b709a414d5201885e480292cc237082601fc8f383e8a4af130443787fd02bd495623384770d19494e25e8162a4a32164927c7d9014949262bc840d2491493642d884ea49715e420983eaa4930fac2cc884f10b61002923c26920e149161d591a0a05f05b426884d3205e093a921c04708f149063e880a4a47f1ab4398523d90b61f1a901c03d240548ee22280f2a473038c0c1815ea46f1bbc19f523585f604de0998137005148ce80280baa463038c0af522f85de08fa916c6b108fd48ae37c86590c1548a62fd84eca44f00740495225909e12f4415518f856a463a911c1d72261488632b860488f311e48e1521f8ad20fca90ed1c324371ac42c65219807607f408092178ad2113c1fa521580d200a2909c6f90cb2181a908c48f0809483e8ca906f04d20c9c05e900102c545be0eb916ea41b15a40fb520b846207da811d0232413479c1f55207809602b2902d1d90121480e30290590905480602c9028a3ff17042e1807ea3fb191429c85970902100a8fdc4b910dd47e625e8160a3ef063401a80aaa3eb16042c4868c890711641f640e588a6120c072843ea3e71a942ae858ca3e322ec31551ef80d202528f6c80511d947ae25e918581c6058a890c599080143fe45d8860a1d300b405250e3898222c286fc0590175417612e912ca04f016405e4ff780de034a7f9c27320153fae0db8895001202ea7f3c5dd04e618b2470c06f0199237e02c87cf200a02f246dc06907ba449246cc87708bd219e193917083bb077443348d389864332236c2af08d922861e988a09197018c7f948c9813a437a463c4132241231604e90fe8f7700e43dd48c38aba409a45fc6c71fcd22c601a90e291470f4c8c2489b8826417244ac0a121d11fce0bf87f28b371af42cd43e987a60fa21f6c3d307d90f9e1e983e687d70f4c1f5432f854e0cba242c6bf090921a635f8ff68d971ae436544878d7e121a39fc6bb0e7d1cee35d873a8e7b1aec39e440387aa100a196c2a706590596050816482c702840b14161814205821fec3d507f910061ea8400909b16b47f5415f8142057a05fc09f017d0aee15282ba857f0a9415f40c1813e030205dc09f01750ffe1ea83fe814b027405240a9813a02a2055c09d015520e642688389083234c434480591a620123dfc8410f7d2036420880c8ffb21043fe47e590821f92417c8db105d004e46d8012900f236c40348819136220243bc89b10ed200644d880083bb22fc0ee488f91c2230a438c8e111bd20d647088348fff23843ff483f912a20fa3dcc8cb0f71217e465885e9057236441547b591b21ed2436c8d9116121ae46c888e8cdb23243364869918a19b2433c8c70cd9179645185e4887f21c421f441b90d6106a432c869083520be433841a905b21b420d482b90ca106a16ec82f05b920a641682dc900b20ac16e47b790520b720eec80503b9004e3db80128f7f1efc00947b98f72004a3dac7b50025448e1e984130ae600cc8eb500b8852027c80550fb87b643ea868c6c521a141ce3619072a10b1b1484250b98f2642e2832c6c320c941463629050848b1b14122504588264112202c3dd08091d2e361874a8ea71b0c3a9474d8d861d32226c3df08991d46361875081e70acc07942d3855a0b4a2d2c6c50b493fb63628fec8b531b142d445a18d8a16827f2c69f1fc93fa63628fe88b471b142d145a78d8a169a205c3dd0815101e1ee84068acf0f842b343ef87b60fba1fac3db07e90fce1ed83f2892b1b1c24a43f787b60fda33fc67f224547a63cb90c4a0ab0f6c82a48b9889e140a45bc62d0a3a224e45b88b91125438e04e817f01c6438c05551e790a21f221fbc05308fa16241fb51c5898e47128f2c22f0ad2083a892c0452249478e2b080289177225445d51e18e7218b28efc04707e30f6c23883f0a3bb013c10751db8dca093a8ecc06500ce0bea8ebc3eb23ab416430251d3808202ba3e6c8410f9947462ed809b84d2092a04cc099002a026a8e7c6ab0e5d47361ed847100a60fc28e5c70109d5405e02f911e842b0b7433690171051083610a801904190a060368281019d472622184d4a38f070417d51c5898a1a32418c2dd109a20c23fbc8db0fed458e2fa9162a3870f6c1f851c19cbe3d840c38f2aa37f08dc04051bd8f921f4646d87d0a377152c21951b987b6014c1f94fbd9f6e1be47de51b7805a46427f8c2af1fe146d64e289d10ec22732444c889117221527a4c3bf235d3a4600e80cc9cb73d2474881891cb53d260c281911e9146ce374874ea3631c0430351af805a08dc0539049054146b65f08bc50ec22f928d5d049053946a613d82faa34f018c021809088db141428186e50d5a11b219fc2af075a0cfa8d2c27f01a525f64be81910312394a4bece65030a3cc24b1c96313060a344be51a3951a2a043b08a88a3430abc19f519f84fe46762f9824aa3371bec3808f86a33310d421b854f0cc9465e2fb868ca32b0784127481b9082206a89ec5452279464e11d81510121464611b90209187230c336518f8092065c8c6c0e90241462e00e817aa313007c107517184fe17cc8b8446d88da461e8be868ca30b00e42b987ba8e8f1d1c346512f989e10c453f47e7838a44ba041c8db0fcd)) (q (ReplayFast.packedGroup 6 0x108432e8614a8231f0c4724b5f8b762d7aa07c83311b950362e685b7190d502e2da85cb0b9e2f52a04c03921ca0fa2a03c421280b1b14361863ea807016403f5401884202d49ffc019049d4ff60c280a8a7f701c420453f9809e046292cc03324b11eee1e987baa7ef15cc2ba8d82a7eb038c9f853f3853a4d4480553f1a57e4fbe80088949a2f345c8058db0a687013c08e811b055a4d0a9f6d3ed27de173c2e08bcca7df4fb45ed85c9195d4fb62e585d10b8a2f2a9f5d3eb27da31fc2e38c8aa7db170c2e68c80a7d72ecc5da85bf175d417e1ee932320be01bc06e53e98cc210ca9f3c059246748cc3e753e584ba4f8e3268606a7c306d429a53df80de417a9eec18d277e4f6e81f84e8a7b3214493353d78932101a9eac06108014f4e210817104a14f460498095043e053a9e7c7390a3922f63ec88bca213442405543ff80c20ffa9e6d0cf096548e625e9238a79717b412753c9877e2dea9e3c88909d94f163fe888ca7870fa444484e8858705441618118a783008c12753bf806a063405253bd830e4eee01c80a4a4530f4c01c8459031a02943e787d30faa20ac429903d24520fb29dcc015276f067c05a53b581d24ece19a8178a763424c10553af8c724eb611585a28cd3087c11f4485824e0c0c0a287ed0fde41d440f84850cd20af29d5c0292216089417d53a9824a0522370c6e10dc6108a23cc05108f11cf61cf873ca74f005400f8212a6af00dc2ba9356a74b1b7c3c3872ca1d71b7487553a3874646829d0c69b09ca1c129cfc37b07954e7603780cea7371b5c39e53998d360c241ad90d6a72f3db49cac6f91ee14e4e0348407093e024a9c8c785076618ec83950b38d2a051485986caa71f1abc37291a105c20eac838907aa71b1d749c5c39507814e261c983c0a70f18cc3a65385870243da9c1c125270303ec0a2537f82d20cfa9bed37d176a2ec42d68baea6fb4df42e385bb18f94df664385b119014dee1c990b78ede0c2c36590b707814de62f38618a6ef1b7c3a751578972455a9bac4c308454dce8e287130a014dc601b936f84c6029a993c5751ff921861ea93268bab16642ea87bd10c14db62818509096e1bcc9b5c82b114a181a9b4d0fd0a660ed43a65319a63241aa9b3c4210c2d4d962648502a6c709a480553618842140a9afc049034a02d29aed2330f8d4d6e81e84e6a557187430b86e125554d663dc87d2901b20344575327a242177499353578c0a4d567ff80a6a4af038c92b5353806a029a9a8d00510294d3e1ee9174a3af0f4c2b9865723ad4d368029328a697007404b5349899e07529a3c4690d194d162f3864280fb213c03e52998be64a629a1c0e705f54d060aa811a905b47c4416533f87d6215c42c880b0f9a07dc99ec00b00fd4cee32b9122a6731b948d0532f84ae4cba80ad01503ed4cbe2ee932f26094cde81681f6a66b1f3403f5333803a047a985c4cd26154cc626684cb26214cbe456882ca65b00fc2bd83eca65723ac39e532980c210a405d532790be21928b4c493080d01f601983e900fa113c8b4513d8986069489e532584e602fa465c0690812232c203532380d24c861ee905ea05310bc814531f84e6402c3ef885f22414c762b1840aa637141428186ad0dc21a323dfc7bf10b20faa1d7c6eb075e1d3298cc3ad02f1499e01e9266a62f17dc92a531580e6168c202531389a61344988c57d0b061a32987c7c7261b216c890530b8bee108a984c62b260f22ec3f153058af64042981c5450a014c0612a80a50fae202c80e50118bba40420a7c157029e0bea932c5ed24c94bfe2619032a5fb10ac41552fb862a0b4a97cc4c30a8a140a8d4c27723514bde25b8422a5eb1f243e890e8a5e7080c01452f1907219b2977c2e103a14bb6260815ea5d7154c280515382aa454a8e3c06b00da0bea0e1c1c3238d4ba6956842290eb10f4242846110ea21f2973d17320494b960aa814d05f54b8e027907aa5c30f748185079808641e296fc07305f54b76074804308ea054c08d52db8916113296cc0bb200e029296bc23520414b5602c807ca5a74ac405252d18be64092967c24b049e087c966c3ab05094b2e29f84e6a593437424152c78fd61f52962c255014d4b0e0f38566916306dc45852afa55e402a960c319047d4afe21681b7017d4af60748119257707fc01452b982321ad408d52b788ea047295ac0e911b54ace01c82550af2029c958d0dd07d54abe3ee87d1014d4ab62f592ab8bd21a32954c6b305ad4a9e071817f11294a960f38590a547082c107858505a54a8620082690b2e19022ecc7bd0bb1455622783e522aa047294fc5eb0bd2495294ed1c50d1a17ac211529b8b8a2bf294cc27f04a122464178890a52f0f6c2115249884e492294ac44f25271234226529189a60cf40bc5027885a409a947d2010fb601ea93ac42d24e94a36075844ca517161c8dc51dda3ba0b4a944d2472015436e2008123a1b6402a08ec123002e0472943c4c709924682942c231225a4a0e8de911ea50300b411a924b23ce447a93fc611084549f6268868ca4f709fc8385279a4f246da918c17f246149e68de912ca4ef063422c88c8a4eb06dc05d526587b60fcc8e19265084549ce190823ea4e3116407f526f889e120425645e590821792936c40d24d149ae803900aa4d315e41f5526788b20fa2932c4cd0afa) (q (ReplayFast.packedGroup 6 0x4c0e2619302aafb13240d08506aaf717b4198824ca7a303649e8488d911a1f649df5579881a4b4aabbc547087155d629e8434a63f018498f5573836628f2ab8d0dd23ed55be0a78096aadb1664450556b81b6474aab4c1070051559e2f6861688db03a40bc855108d955963e288dd0e09558e209955eaac3108c8aec3df22b9557e12e88a2aab7104caad555d8826460aaadc237266a4112aacc19f01ae02ca55cc0fd1571555e95087c6aaab465413e86ef02da46828bac3db08d613c48ba55538ad246e2aa8c56920214c5e1ed842322fa4c5aaa7c4970809553601691b7237a5212aa5c5290e9d21862088860aa9315a41f75547897213b2aa2c6e10e61550e2f6824aaa83011c8e1523782e248da99bd33707d554fe9338144aa7b01341f8553b885a02ea99ad33510b14bf625c92fca96b104489053d180c645ec9e894b4a9e3038ca78553981d205caa9bc63d0845212e36b884b271954be36d87048d3f1a7c15e51c18d3254ba4bec97d238154d6287946caa6703f42708c3ca5f71ad408992faaa630d840f882baaa5f180436d83530e0554b6187935caa5711d4280552990662072425c84b0e05549e34b82baaa4b1abc83d5523821a06aaa35c69728d554861d98750aa3f1d749f3c6d70e7d43a69f390e8aa3b03ec9ee551b872a207c42283c0aa331b2c382951790e2233aa5fc42f297d4dbe01c936f21ba4cb2a8acffb03f542de34890b6a94f12f4a5390e10151544e3918504aa231b7439f52f5805a016497a807eaa1f0c4c359820505a954360718100aa170c5c1695509862e1aa483d52a188524a82a83c0ab06d620f43ea55058e421862a81c7cb00f554063958618a9ff243401453d187624f42a7ec29d209202aaa7dc0db292553e623a84aca1b3010c86c54f784560a12a7ac6a50da5224e31788930a3153ce3f28896a9e306dc44a9001018153be05f9351a6a20a723c0c3bf0dfa1e02a76c045058208ec1054fb99f72096474254eb8352457aa74c0372589539e394868ca9cb037421a511d8992068488e54e385f646a41988248a9c308c412a82a0a9bf0cd40b953b583324ed2a2bc05b28ad5376249859f05f5536e0cb9060a9b309a489a54d7a40209cca6954d58862316a86fc42d21bd456e1ee915aa9a74d4414d54d1809202d2a67c41f0c8952c61df94b0a99b087c12154cb85ea08f2167c315059d53262f98644a98f155c21a54bfa97e02f2a62c48f28c1530e0309120a983107c01453df87ba4f7a628c76918a1462600a9188a97f1f8c45d862ca97b007c2c78408a5af00c496b54bb8b42169c340916322fa0bbc26791a0a97301a420454b78aba1682a5ac063019d4c3e02f8411261e4082a59d04b015152c637e8368a95f067c8e954ad858e082aa55c1990fcd52a611c81df0415529e0c3815ea94b40fc05454a38bda5232a50c5850afe1a3245bc0cd019e06d413488b6a93f1c042ee9108a93b01bc2ce8408a9370cd4126516b89a60ce48b543ff88520ffaa4cc285292f0eac12752a180c2401442d92a1017952562a58434a727010406d939328f1524e02080b0a7c300e41f443ff90b6401403083ff017612049f054918aa210caa47c41300b24a02a46c1e129170cd4127548980be1002a43c5470869521612e80a6917305f445c54838632090aa40c3e91112139aa3fc857115a180aa3ec557087551ee339847ea8f3036c21a524f89d6493c44654778d0e19cc2ae83f308fd51d6078844ca8e7153c3318432a8e31c8430e546fa7b602a29c0c303270151b6094886888c7137c34d84628e771b5c39d546b860a1b2a96fc07125bd4b8e08e80e90d520c5c971811aa6cb067c9b2546985ea090aa33c08f063e0562a32c3bf1ec9518e7f587cea8c3130c299545f830a3faaa2ec04d07e9516e0a984b4a8b322fc255545780ba209a8dfc413237d51560118019023d51460f08212a88f123c2554c3d887a118255dc3a728a11566a23855901f203dc61e45598ab22ab255bc3dd0845156655b80fd157508562ac8214a8a701bc2034b2b96522cac1f28b2ea8a30c6c1e5544f8a8a3e22a26c43127d545ae8b58178a89742bc15f524b807e492aa24c42907fd511e5568b1d01f62caa86fc1b721bd511612c80a6a887097c0555441948a291c1f28a4aa87f154421a54218e561ca42c5540d834e04729aec6950d953b1e27c86ad0e593b062948c0b876a1d42603cc071d8215cc7634c078af215d47694bf9835202d25dad40d176a16cc5d84bf180b24d7403f4bef9812301c2df8c0a83a70ab415981d297d7038c01a942102c52fa65f48c0117de0d0c5fc4be997d22fc41a78bea97d30d241ad8be890eb143c43a48499fe2190a409c81310915076089941ca87b04bc0958028a87700e405354398c721022a1bc27904fa0beaa1ac7230a1150ce1198bca9f3709747cd5125883a44927f5d003200a10b47f554318cba4de2a17d02d03f950b615c823303f912be36386c1095d50ae02c80611b9d50a682291e7a3ce4082969c03925a5509e09a8028a84b07840228210a847167420548c787a6231aa10c7fb0faa02aaa0fc6c50d861912a0ec6b505a93e6e12c82551f35506e1298e76a8330ec41d69130a82f11cc8e254158f8619b29f6c50d10d1121628684848183018421480c0a7d74fb49f54e6f84ba095c12d8e6ea827) (ReplayFast.packedGroup 6 0x49141255533842654c66cc861aa3cb17b48f25527804605caa8fc5ed0c35541e15382a5007209640c89506aa37013c1639450aa23123434654a98036009c10554a781d205ea83dc6b320f5527e33886810b215266363813905f5511e1c28169071950b63909376a847185c2c886ab0c31438669790e11ab150762f6824f19864a928f0c42b23c1502e2cc864f0e7232ca8d3c14b234d4ff6163820ca66f00fc99b484b8eba212a9eac75b2a354e7e132949ea71f00eca16502f884240ba9c2c6a12a654e0e0c394a6916313044584beb82fe2faa859c30f21654dee1819382a6af1a449bd52db84c64d5a924c03f249103961ea80e49fcf19347f3510f813a443a461c6c511854b1634c9530a587152ca23527784ca4ff25dad40b17690b0e02182c2a4db0c449cf51eb807e49b28eac3d324ed10fe1eb843e890700f424151d1860a549a89dc045295143ae1ca951e9b7f10a49ea4dad873654426ccc377271d36261cd90ea9aa7132c96d4ce1830647aa66bd1d507d5330e2f69194997b01348e147bf8bea4b0a39ac315283907ee357938480271cd4009803907a60a8c2f687bf19861cac30d86190ad234dc0fd8ce107ba197c6b790331b7e13142638cbd2942335a0fdc3d300c207ec32f8d6e99870f4c04f82ab055244ec67147bf8e6a17b405b82a319861cac30c861b0f7e197c6a9804520e2465446d85850afe0cdc198828505ee52a4a5091c506ea11142834d5399861cd42f6872b0c3615a469b8d3e8f7f354c66185ed0e6a1cac30d856900720f4c04f82ab055201843df4ccd881a0faa661c7350bda004c05b82a3198633346d680691afe3624022907103c2465446d94ed06623664a7b94b89b3317b48ca833703c241c4a1b813501de508ca50868d0592084a6bfc5791a6d358680081649a6f00e48e84ccd802600e41e9809f05560aa403084290f6a34dc3e78269258a3662664caa7151a1dbc554473599921cd4ac78d7f1ac200e41e9809f05560aa467083dd04b2029c3e787b500b23334944c4c9206533861e9809f05560aa4670913b80b2104c89d4cc9ab1e358405b8cc92b22078483885ed054632fc69784c925124b8411c9498ab231cd46a94cc98e6a3324ac751dda3ba083239ac7352b1f004c6ac535989922ada6c3c40d224134de04f82ab05521ee43ef80bc999335846c38cc91afd1cd66bf8d6100720f4c04f82ab0552018421487b50f724d643e787df02fa062c053900b0176346412f8269036a1cd48388d36a51301142f688db03c24654078820f067a5282664c5791991361e69b8d8709921372664c03904be33240534d99a0e236226bfc0131b32358469c84c92b1e00e41e9809f05560aa4030840d0f724acc3ef92891afd563e26e8d96a5bb066c96e558b825a07526b0d58707a6027c6b095911aa535861ee80131ab24eec3e78feb1ac1561e0c28d44ab0b1fec3ea93ba9ac34bfc6b053c1874a0a129dec311079d4af62f692b58e56186a940c64d0c554746962825519931f5c405958490cb12e428d44dd87ba40ca009ccc909724a0426e804321c2004c6b7803907a6219469780e903f64ad41ee958a83f7027c15582a903f521960098d6f085e00e41e9809f05560aa400f80570f721f7c43291d1017933266b084dd2646004c6b7842f00720f4c04f82ab05524ad43dc87df017606d466452b580c2354a664d28121c20f4c04f935902fa06446645281a2fe34628f2c335278205ca6dfc09f05560aa46df44dd802635bc01c83d3013e0aac15484dd1b7f01643dc87df2401332669795871a89137626e8ce100c200e41e9809f05560aa43dc87df002640a46b7477f8a7e4f3a26ec3dd002652f426e80a3016e191606e843689bb45fc66490e1199a03a40098d6f00720f4c04f82ab0552191c139911919ae013c014805703f71ee43ef902880fb061cac9401380264eec3eb880b013e0f4c9ac805900c243848bf807d03f6333c69f8d191a5e4ad46a941fb80720aa4152857904be07ea03ec013013e0f4c9ac805900c245fc68c90e100fa34bc0cc8d44802745fc0be8191002610342098d1900fb438403e8ccf008634bc6a28d5301d20b0c1ee94b902a641e42cf92bc80fb4ef46674013a2fe004c03e8d1888031acc2c5401380720f4c04f82ab05520184214958f0f6a1ee4009884f11e61f7c42e83e907d6402c20084e109ca137413485970b5616b443285db0c82191432f86610e6e1dfc6df407d82fa438401c83d3013e0aac15495952b32565c6668059250201f43da8d3700461f1c427807f23ca0faaaccc03907a6027c15582a9009e566402c913b8f6a1f1c89d559781d205f401c959700fa56669598cd680fb0f4c04f82ab055201643da87c700f9565e074819102fa00e41e9809f05560aa4acb93e1109e1ed402c8cceab2f113c09082c71a8956566a98d2f01d24acc46d8d3ea77b01a46a952bda57a08fa870c187277a4384ac9c2ab054e494aac8c06126b30aac154803926b24eea860d0c10c7d563e1ea82ab055200e42b987bf881a1efaac6c04307ba03a4ac5d4bd005156262ae8fe8ab0f03a4a6f517f80720aac15293bf08b245faa56c04f29594b2601c92c9277d561615482a5006e07ea8bfc18d22fe1f4a45cd3e111724eea464c3d31191560e3318618ab03013405a557f83361cd2982c2572609)))) (q (q (ReplayFast.packedGroup 6 0xfa42b4844f2b7d59de23a9434a13b11d484e5675856a07e2b39c069080d59c60788178acdf122c87e566d9aa61a32b35c1871fd559a603480970da612d2b33d1db248958ce2a39632accb06447584d7f807206446bf96638dfa455ab30d5090969597e2108506acbb152c866565b83ca0942a44cf83030e3cd291ed23d29114f3e21784c1036e4f3ab2cc3a90c85178e15985e2a0d706648355657838a0332b2ac54f1f01594e1f08563084557e615695f8aca3239c39f564f8b2e484254bc73723461d8c3b48a96ac9b104c2068e32ac970abc158825099af17742b9864919ad537637d94dca1bb47dc86e84828f5f1ebc3055649885a20aab23c6f929b959168498210a6ab4d54305441b8836590e81e84ecac831a0c396563f86ee093a912d22524cd58f607195d4ac7717743258602ac7317743248602ac6f1bec30555d3858e574ab1ac02300320482ae9d5d3295958ce26183fea07715ecadb903aa9bb192c30347b18d821b0c3d847b38cf6162a3d7c03926a91d163d987af0da21d1496f840729ba1022b18d2df264158be2ee8649224558b6ac8817aa73f06449cf415582aa11ec25a50cb8a022b1e23990ca958b15549f44a39958e28e42188ac4ac571aec35e8626ac5313240d08504ac4f351403783dd0086442c9e85571858e55c2a95c5512a5536be6a28daea32f09448b19196ac4b3fc48b856238b6243ac3145621834e1422b0fc1851ec950d60d39434ac3b00e4666c5731999586e2ee904283bb0aa40ee5619831a1be4884561789822faab0ac40f202d454e0279152ac2708dc987561186b642dab07c1c31fed583612e85732c1710343dd560987c2078c01445e3855a047a25fc5e3097e20aab03c22b0b4d5816264817aac071aac2c9560188821252825d04b290957fe0a98475096957f612a8fa6abf717dc12555f986220beaafbc17f1e0132fe2158cbeabeb214c9254831828220c28f3c033208a08dc8f342cd88f60b3408f55f18bba20b29e2d5f1278a48e2886d10d0c1557ce93388892be157a681d857b04c257a2af8c4bd08b2060c27455ef858a0472af6c6c70d8614e2af5c25b0e02182aaf4c7012b6d579e379844f0a115796380818909d5578e89386e90e9957863c49072abbf4bec16986af0a1157761d283c8abb71b0425955d98bba4bf2aebc6f30a1157561938162aba7008c9fc55d18bba109c415533d8bba109c4175337806640ec2bd82570462216499b87cd2679219e0da8866ab9f096c380936aab9b0ea43a855c988d25722ae5c7bf0d1957260758d52aa5b54b42eb55bdab7a1f22ae3c1e30acd57162cb8408ab871c6c28055b3809656ca8a2c3bf2289181e2ee8606ab83012c88a55bf8242008c10955bd90a2492aaddc1e10582084aadcc6c30d8a532613f94c8a3e3109c8f851338046037c89951f18b3215cc32685dd07d6335c4508857050e47c2adbc857115a182a92bc0a124ad03b60768028ab6b15cc3055269807e49a2ad9c1a3015956c617781d0ab5f0b1c07393f8a34f08ec11c82faa32706640bc41c9818e07248c991a6ab5b04b417d55ab83c252b2ad4c02901ce46a20a5c14b01ce04f20b7c13302dd56960d38502a34f469c0e841c9808a018c0e480c72b49464e0228063018e464c0e145318a621eb2acbc0450476565aad3c2c7281956968c982faab470a0c7fb51b184b646c2748c1c51d2205ea899d13302c94dae2ee864d26d5451612d86590df645143035223864e488aac3d5870c1556860d2915eab3f0044080532f87a64cbaacec019226156660f09598ab3700fc2bd9305101a07daaccc3350491565e162820aab2b22b43045587ab0e0a828a8c335033a50048a880b4ab0f43bc40b47b7906a1edaab8c0e903324fe265fc0a1197d529e26794a6aa0f15ec12b8604a9634c6c21154178b161acc105416f875a05bc0e853018c5621b445252f3a2fe140c39491c4a2ff1414a0b8508a1c3018c022910a8fe71fcc870818d1e6143863f98ee6a07f08249794d978366529c0d84d7fa07e02aa6a2c6c50d8e34fe037840a9a7334e40c8818d1ded34e67b0818b1df934deab8926699831b142054cbf898220aa470c2b3055e05e2465cf53030e3ca230ec5ed0c290a8e82f88e08027004c1518d0888db13249da436b83c249121b3c03926010a8e15182a7054a00e46bf861d119615a469b846d014a4b4c3eb87d3107e214c69f83ed0b0a15fc2278cc104b20d9c1b58cbf077e1bcc8e292eb1aed33061518cc10bda4714206842307ba365a236c17d2b0e32fc6a28d2f031613242368d18919718746bf82a7054a00e4ab38663119602943eb883f1a7209641b383bf1aed34e601c80a50f9e400c15582a3054e33042f6861b0e261c948ae8423096e13240b18d38919735fc30e95670cc60f34ac38d2f1a8a35dc2648259077e260c819461d9afe0a9c01c8d5922fe438405287d7107e18742b492d31a6e34fc4658259296235dc692c66319b7155c21948cb854634940278413081a336c4658d968c3b00e405287d7107e0a9c6a282592a0e52c43798d770cc61872870c1911a8935fe8708d7f0ad234dc69f857f0b0a0a8c65f91c5198640cc19b83df2941563e39581a10aa21412870d2bd1aff43846bf958e91970364465559381d2066402782c702415646269927cab1f528c69f5245849e) (ReplayFast.packedGroup 6 0x183c3929560a003179c94b4b1f90660e6a55cd2a72002437a557c4cf2199219691c87fd10c903e655780f915712abe55780fb163d48a604e84b9085a48a2a17c263285d5d462f6836a829f026404a8067029d56f614180d2a8c75b140c39462a93356f4a0145358a6a14e426697108e17087ca4c47078e0e199c385506d855a0c4c17d4c39873241da60fc53f1ec1306e1b0835318712dd619e919696e72dcc60d8b750a2e309a5b9cc1f16e614345bc4c1f8a1e144460f4c3b868a0d7c1ab8c3a98cb5bfc83696fd18c95d3e17182f508f20562ba6ce6f1ec95d2e0238069012d5bfe39b96feadf31d8cb7c56a7869e5a9ab69c30927114c36206930ca8470f6ca1141558d9e0552166c04f0599039625c80e49fcf10bc7f35319863a5b4a36ec0e926310afe35082be87370e6c36e567b89a259eaba4d4432d21448601c9120829701940a548b7885622da8aac03f22a9224e2158892a637108498d51ffa3fe0faaba3c6e708455d1620991d4a9f31544a7c574380b24962ba0c0e303064fc2b9fc0d7273a5b0cb8e8436aa0708c401694e91ffa1f4c0059502a1b71bbc346474380c21d0c321863f04d2165c86d573d8bba10ac94055d187aa5742b9dc3db227157d6afa87d2a02b00c480a9402ae73599c30d41f784ae07dab9bd01121e23fcab9ac63f218246cab99c40f2aad5cc624b9452aaa322b4aa891b8a7cb17749f2572fa2da011c2b491c30c12113cb56572d8ca209cc88c526b84e649aa97bc3dd25ed5cae3308cdaae5346e4b93d1c32e4b160492a572388ce470ab90c44f07dd44c688085f304fe007c010842301a248dc898405180a2470a992c42f26495c7e03087df10be361ab8ec63920a15c6e06d94aeae33154426484710a020fbc35591cd29224a5c30996e287cf15cc2ee83d321de214441783e72c7157f612e95fca44f005c91353db897211640c693db23ed41060c6904123ed3f4e32b865b1fa55c5e0c88896a98700dc05350ffa98643fcb8ac6490b321774213862aae270dc412757118c765c3e1d9874cae1b1aac7878592ae17005c00e8094ae13095412e8facae0f09747b84d37881a34dab82d6fd20da5c06b7e9700adff5c1483696fd2dfd5c163af87670eb2319ab81c3b105095c063b98cbaadfb1de43b196fcadff1d7c3ab8c62adfb1dbc65c56fb8ece41b2a4cc3b129315be63ab876118b5577618c95dc97ff1d7c3b38bfe985b2ff4616875d185d50be01c942f0155494601c925107d95bde7b882571ce15bd673b96f39ee215d47384e778ae615e473b54d3a9a602f2b78c3dd033e13242a8967b08464ee498d85630811066e23a85510992066c28156ef81b250fa19cc4d306715bb6023916d23861ac4b714d979b2e4592b75c4cf156d5ba68029028ab4b151cad256e7802a01cc44f83f2adcb17b4b71c5f50b195b860d480b2a0c3068c83056df8bba19348d856dd838a14dab6dc72128615b662a793e8a87350e421b56d7a2da486caa056d5805a02aaad4c19d22bd159611385650b4920060f095a883270af40c9880110455b4e3d290ce857f0c0c07d82beada3096412a8f94ad9f161c8b64e55809e0b1c109412f825a04bc0664e499cfa39240c18e54ad9b1d5c545523b952e2a6a2b3c5e90acd04260998167021248eab65c40d263d5b2606783b101991b7636e8328ad8f161c029820e81db01141078313234e476407656c5830e029209ac449026a03caa89c5532a2554ee02c953aad8701bc20456c18fee057ab5dc26904e65aeab5ac2eb05be0ac415696b4ad7f0ae45c456bd84d2446294cc2b1055e4a62b5dc2b1055e44c46de56b9919e1b2ab5bc16b03615ad6121820aad67021c12156b1833a4d22b57c2eb05d20ac41578249049e17cc14253cb85620abc9e556ad883213b2b02c2af056658129a4c2e905da0abc1598173269223829a6d34d0f9d2fb62fc86890cee0ab40f482b904c215ec2c98becad5709a4898521585620acc1ee9214ad4b067cb5256a988ea178a748c4cf1d21510e031944296472cdc1a78b228bc7010c0a985e2ad4f1a74a9756a5899223828c9c03901561f5c456961a867303a419c9192ad47158c2d156a18d661a32b3dc48d2cf54c3666b961b00024c34452569f848a52dc2c7820ead3b03a40d8567b81e259eaaefc3152bbd4da62a2848b26d150bea1787d289df1bcc27754b580be52d28a1c33522860922b4dd17701a5529e0e294a6ad3303a48c9486180be109c4305697806208d4987524d80be361c9269044ac771be4b1d569580be4922b49c6af05ad510e1ed80472215225e01b94428ffb1ff444b5691808e4f42b43c97f03de261aa8ac5752d0d448601b80351e11136e0c582b92a2a02aa1f3c4db07cd22d645988b510a2217c1f5800122414f0e22c84b92785508e1f0841f284555b62bc956ca85f214c1f64a738b3229ca861d2690af250ba79fc17f1e7d3bbe33a90c29dd73bac0c281911ddd5a3e6b48d6d05f55a3683f8384ad1704b40e856898e5658a2b43c2630bba192446254e78e4658a238bc71729cd5a16797817f1df55a0e2bc90dcaccb599475b55bf858e56fa5d9cbb5191632142dd8bb2ab7f013cadf568180d241e2b0fd61f1e6959fe267965d2642071c96f567da69205e245cd6330a8e1f3c42788b8acf7119422656799eca06447c155bf87d6)) (q (ReplayFast.packedGroup 6 0x2341568b0521260f0c8d34c259b72097467f4c1386f60df45234825992e20925a8cb5103ca08a41244b07847a08845a84a9d960e304c54e8c24982713942718c12982f5c2474982571ce92f56b4c833924f92d460f294c1049d2a762708c16952b10740144a8f952a2a741f28a8e969b15445a64b4faec20f3a5a6c08d06f60df4284873506f60df41b78505084246520efc23903bd2d2e022808925752c960db93c4961704d4079844509552c16022918901292bd6046837d2a3d2b661e783a52af52a4e56c8af4909b01b44264a479526291a426c2ef05ee213256fc41f0c3521369d580ce820706349df92c702051ea63d483ce904b2d745a584df16a1023618a808d05de0f1a1aac41f2e050cae1cc832a86a314441d093e6859f0d54a97408d95be4bec18a8cb126fa2d341d38825169e0b3ca91808d0d52424c25090fb05a61e9c3cd8153149214241218b0506a2173c5928b0a811b2d3c167952317aa2094046884c960b2bbc58a82871609023618a823f20c60234044820503fe2d7c5b085c5129200a25b0c94500512d7e49e8028909b2d3c1679523104a2cfc18a86b320f608244268b4f059e548c41292fb23862d0484c889f28620f32426d2fb26fa20945a782cf2a461abc18a9525217631f45b0884d022207fc8318089195e16fa426d2fb26fa2d341798825169e2f5416795230d5e31f46588adf055a2d7c8b1884c96c304441028b5f211615742d18b612386426263ec79f0799032e03180ca95b32c042888ad8964b2d941a98b2494770a1c51d4b9b8d2a1a6c5b342cf98fa43dc0868b9b0d660b3c0228c9e98fb31f49af9164990b0c349ae484d8b4a21342d14c7da52604445a78c7d01692d065a08c84967f2cfc5adcb5b0b924a6a5adcb5b0ba22bda949cb4f18fa45968af82ce98fb04340d74b4f969a0e9c56f92fb18fa10840bb817b03f643dc0868017079a1acc16792eb169e327e64f95c0993729a453b85c514e131f69be8adf1936043463e4c9fa8ce02c2640c4c90a012cfe6408b3e99374df456f8b4d074e54e463ed11b059d20965a683a726fa2b7c0be88252a7205dc1678421223516fe2df8c7c904b20941e687a102fa4df456f92fb17aa326c64f841f016a005400c9292993f2b7c9be824c993705f4655897c904b05f45a683a726fa2b7c97d8315104a54e48b2897d0a124d84a364c97992e13842718c9a992f325c2728c9e9f733d747dc8f6ca2cb05f4412811101693ee60c48f2c904b0f345a683a719622b7c85d831505a61aa43d582cf02b20114339867525f612ac41288bf0cc2168ca5c482582fa577c8b280b510492a4e0be8a931f7151b688d9524a6fb0c541d283c6a5270c54ab48029059e3cfe02281589dd70e9c0e84bd5862a041c5ea4b9b862a2e6a724c1851e59077e0ef820e904b20947248eeb031a3cfa724c8251c9143ee3d290929f7b06347864cabacbe09325e9c51728d92ed65da8fbd1ec92ed637e86fb1f992ece6558bb3176a16e42e88bd296c3167c2f38cb10c852d7e5b08b5f15f216cc57d4b5f8b9a2d7a5b0cafd16c616dc5b04c87874e321a524c53914923d8a5a0cb410b72174457c4b4195de16ec5a04e5b87b63916309858a99631b0c1d495f8995f041cb04956907ba1692656c3a50d8a08acafc4cab97662ed465885bd17b5321eb3e81cc990b2d1457e85bd16c12e6e0868158909b190c210929322e516fe4269787190e16fc6424b73a1f605625a7c10d0365170e2b48b4f0b8520965b988251c8a06247274825830220925b9c18b1dd52bae3ab8bc686a30d445758aff06a62b921a8c5391cb62dcc1b283511735320657785c716892f265e4937c97ab0b4c33a80f2979b062c78a4bc9979216bc2e485c517a92f265e485b90b7a2f325e4cbc90ba232b263ecc7d190232ac2e58cac990316e42da8cae98fb320463e85b318fd5e1e2e085c5196159f6b3e8172969f171c2df89748b8725dc51485c314312d3618a83c695c7139427189ec952713942718a9295bf0c541d183c695bb33c46af81911a9129265248add169a145c5ab4add8a22143c5a74a4995be2b742868ae2948f3ee452484df148d3ee65288a9509c22a62584cfb904b6097473c4b0796122c3c26f8b06aeff102424a5569822255a2b81c2212efd532e10f80c72e0543f618f9467011e532a31ec4210a7643f431e83b30a9e1d32bc2c6f922ad4d8e9b1906ea87301bca1c939caf07198c7b25781a08a3d9245cc4c311715df62f68cc303c2185c30c85850afe599c372915d0d1a5de62688422a56300cc958912c81ab010406a80b085a3293c1688a4b0d261b2a168ca4f2ef2293cbbe977b062619a416886caaeff087401442d1947e1a4452882d114860a2451e577d840a5dee51d8a4f0ba22912bbcd46b14815dde373874aa85f15eca17577588b24f72a30c53f27b9433610f8284a15b078482a95fb23e907f62a284c3091e4c84866946100e242b20fac5ed0499001e0fe800703e95dce02480b5049e065cbb8c6ef24895dbe11982371c2916563388594aedb1a1c34084d4aed7590c455576987c65d9ebb28f570af23dc2bb2c5730aea3d3abb1c1a329a15d8617782e104795d7e06b80b0aebb152cbadc65f08655d6602c955b8066556a974c3db26624ba2babc19722bd5d5606d9494aea7068cac055618e26) (q (ReplayFast.packedGroup 6 0xdbc8ca4af59c8e11647324a3f807243941f6414f829e0b3c6784a3b947e28ec51e4ad987be0f6c282847e953b250c81f4a6d89a647d2272c315011a13943db40cb81960f3a451c60d2dc520e6b72824c8f6f0c54044815320fd0e6617783ce85170c5404485570516081491783ce85170c54046855706560a2c1b781f4859f34d40bf8d1e85170b3c1458557011a0dec1b783150f6e20e40ac956b073120e6088808d062a12942ab832b058e0224359836f11451ede18a855706561294046837b06de0df465542cf862a02342ab82cf011241fc272c36f06564562167c08d058e044425280890d660b3c2ae84e5062a155c56c808c8d731d5c5314399873202b2272d1c30b250e66863817308625c2a167c82517650a2e18a8557065602341bd828b15ce2c54046837b104a174458c428b859e2094046837b2ef610c4145828715f50b3e2ab84a5104a02341bd836f06fa0d0418a82cf15ca2c0c5878b0d079e0ea45888757163e233457a432b874a0f3a167c825011a0df41678b971862174460642cf960a20943db82cf18560cac24f8c1c8657209404683150aae0dbc5fb86db21da0d048638c3316ee0cac41b887f17a50b3e3db8b05011a0dbc18a82cf17ea2e2c1cc90ed17f50e6604684a506fa0d043ab86d7160d0b3e3db869b09ca2c14046836f06820c5436d82cf172a43b45cc875714da4e8446e883311ce2a72167c6db054e1ae434d84e5011a0d041868b4b07320cac41b883911ca0b3c3ab85d1181e32c424f8217100a04a46024b4b8aae1294046837d06820c545ac8b4b16992d662ab831507520f3a5a6d0c716f12d2e36d8757160f2d2c9d047b78aae1294412808d06de0df41a08315172230545f9830d0db61edc60c8757160e0cac8638b70960f2c1c41b47b7894a02341b78bf3054e209460a86b90aae0d0418a8cb1093e431c10b8c1116e20e6419581290f6d2d2e4718b0791a22bd2582c4a5104a2c1418a808d06820dbc41284a50aae2d2c583869b218e2d343b585cd14db2e2c5368b6a969b1a6c412808d06de0d045fb86db16ee0cac41c88e5059e19543844b4b904a02341be8b970b9a30c2583c4e5160b2e442e68c1495eb0c3436586950d2217446384a9d9b1236b40ad850b1dd52a3e343858a94d7470c2c848a3a386458c2c9484d816a03723c7c3a90f1e0f3a412c08909521acc98c84328f5301846c34735a1323982056c7f3160e3992045ce571d02060c7254089815a129c0568113062a05643d4808d06f602b439a808b02261ad45a6837d094a2c14044844522da11fa044c08903fe01145a594ff11f2138c48b41df808a077a3d4c08d06f602b439a808b240e2d3457a836f062a0ab43d48825184a32ba412c0ad0e6a044c18a8f3e8f53326c045c0ad02261cd418a946702b2022c88a45ffa17a3be2056ca6b015a1ea42ff808d058e0dec1be8c97109a2094254944c909b17fc088808d058e0fd44518af52de62bd4451808d0bfe0b1c73b40ad8bfe0444046837b015a0fd416388a315ea5bd42ff8111011a0dec05687a9020e228c57a836f06fa0c5415688250a96155c7348cf11cda213437c8eeb1ca62e145ae815d18951ea62ff8111011a228c5a6837b0f5202b4732484daa725a6464381c3083a21323d4c5ff02a61ea404685ff058e228c5a68af5151e035c64b8e751ba2305c1188b92951f0374535c08d0bfe04441bd80b48f5317fc08883f5011a0b1c4518b4d15ea0dec05a87a8948f3f342ba8f9c8f533a4c740857b1ce917fe046837b148e0c540ac91d3169a228c7328a47011a0dec1be8a6b062a291c0ac808d06f6474c5b98a9d11460df460985ff151e39822ffc6010bfe1be461487a9193213945ac4c29878639b2583d0a51c8d2a7652388a315ea02341bd831502b2474c7344a47862a05640459467011a0dbc88a82d50d52291c6568bc8948f09248a0858f17912916a8b952e91472d3457a808d06f60c545238a45160e30a4a338b73153a2cfc45190999eda063477c4a9d86f60df49f58431153a3e0a614ca45148e2d3457a808d06f60dbc08382c7192e30a459f90992911325e0478240985302341be837b148e2914583811107ea325c5a68f6d1147228c2b98c290ba22e4a64bd44d15392c1e5228a47011a0dec1b78315192e42ec0888107058e2cfc0478b06a177291c5228c97011a0dec85d4103806a040a85dd467167d325e64b8af522ca2d3457a808d06f60dbc08382c721764266a9c9699190e1084063824c948b2d3457a808d06f60dbc1be8315213229ac52281590222041c16383f521ee42eca9c83a704ba2d44b474a45811a0df41bd909914d6291c57a815322ca291452585c5149d45960c6825d1e0143de5288a4b288218047b850bb9196098ca444a6b94f228f42728a6a81970e9c1d280caa133291c64d8c9784ba325a657d19522b244542f983a5043e46a41424c97969a2bd47c14a6d8db60caca0782ce948f0c5464b8159011a0df41bd84a9195e291c2508b4d15ea0dbc07a8111058e0fd484c8a6914da29c453c8a6514d629bc35f843d0d320a9c36d83e508c63e747e688730ade1f1284cc08d058e028c5a68af5182d32be0468c970952028c1b780dd195e0e9c1d2969a995f0c541e78c9f8f4a10ca64bc6a9062a054c16a8045192e023c88a4c97862a1aa40a982d50d82) (ReplayFast.packedGroup 6 0x166c0a088289777014c2c085892236470c3779038971f00dc79a8657044e394c2ee8b8f1bea417496d87d72aa23ca25c7c0371e6a17742cf86571a6a34c4b48916d29723aac2b4859704e610bc98090108b3f089c72980371e6a34d46988f2f2a9a37d4b48916d1d5615a42cf97371e6d167e1138e53006e3cd4797954d1bea5cec2cf8f31171e5cac79c4b8f808e470c221844f044e394c6988d3522da15a401b8f3517e648ac79988af099a1f648fa94c31e51167e1138e53006e3cd4797954d181900de69a80372e924a2c120859f0cbe37d411b822708f23054a4880ad035a2bea2cfc2271ca634d401b97491bea08dc79b865116163cbc5dd8409080e4a2c120859f27be124c5ad889f20a20bbc0e88ff696b711e41f7847127ae02b40d68b5a8b3f34d401b97491bea4a2c1208237171d00de755859f1e6e00dc9458f28806f10bc1398651044e394c119803729ae534c14d8df50016205c8b688072419167e755865f0bce167c6fa916d008e5b3c2be91c32eb63ca460c8c291e5e125cb394c29a00a34d4698842900c202f4134973b0c861ba492a4c19844e394c3e794e88b3f089c03b8644844f0134113975f1d55089e1138f2f29f637d402f8411185230643239055197a1ac4214859f104a534c79c8f3704d254f432f8f311e6a44d437c82410b2a1cb45db4c29846e3096a7d8df498330f0c60c4c1d85c20a1260cc2271e5e37d4208805f1812195c3288f351e6e4a2c80485e71e52035c81a95571d55304e1208b8e8b3f016411b86470cc2209479b43f180e6167c2044227a72637d482a973f1d5601348e186b1089e119c60a83f11e62089c0398c12982b191c32d84330aae3ce2609c059046e15a469a8d31104a3cdc8b9934f2e563ce460991bb242213348fa88c29827135c79984d5085a2fcc37494d31e6a09a4608c65f0c85089e23c9055009a470c35883db0812101ca3b8497026a10cc01493af044e163c89a88c2981b477c6fa4c05a0163fcc13491351e6d2fee8a48eaa97ef5ccca014bf580b2500c3ed902897e712e491586f90a7e4d6c4554bed8c9a535a5ddc05700de209475544f589f613d427f91809737098c8964b9188fa45d22ecc5d910ad2e2e8b6855d2dad2e1632492da96f314f42a8854b1e624f0c7994b77ad2e3cba5b9c09f2c912006027880096e30a941c9900f0cd50d8e1b180fd161d2d761d187a106e60f2a5acc6912a3121ee34a8bd310f61b2a5a6c31d219d2d2e377816d27452d161d8923491df143487588ef09112d0e1d895ac8cd71a741ad82ba8ccf0afc8479380828b0e543b481450e7e239c3f644618cce19ac2304b4187024282477c88111dd2c66354950a862f1aa418b82d4827704eca134147824e10f407d84872122051a58ac37926712c3e34d82bd10461f0c43b88e508c219ac3824b078236047c16381b0960b187c3aa864f0e7242fc6478cb30b7216f465b86d317bd21be2ee842f10dd1a2e803953a8d1316cc48943c381b610da158d6ff2e0a31aa083d3cb020e0f0c17582df05620abc12e82550d12364a083c2eb05be0ac41578b0727962c3c0838cf30d135abc1278b05083e438412141078786096c344867705d60b7c34594fb04862c140838d810b1a5abc06b80b320a641840d48d8327ee11fc6908d8b08b22eea587c2eb05be364c6808b05161b53ec1214b07a7960bac17482df05da5a3c12b83c2960b1a2433b82b1055a082c10680530b15237e46f912c89b31364ae843c3a7960f0c5838d01029e36f4b5786470d120bac58285a91b6216645858ce701b2451c488826921c244646c94b0b805a584a582d6af029e2c12583d6af029e2c141e18cef2d5e053c6b88d552a9a4c3466894431a992c1633f96c287875abc06b82e905da0f0c8a880b1002a0334a4a81d087870bacb5780d505be035c82d823d0d1219dc15882af0162414c12780490b26176c5828b07078636046ca857b17252c1e17582df047a2c1434486770b26191c5838cd92246360a583cb070462332c5f68cde960f0ab45c98b890af60ae46934b05855a339c6c98f651a5608c4b5f4a9d8eae27423dbc02d0f6e029a49ad12d10733ffc808482584e610bca6947b7a37a58521e1cd81046233721cec91905171d8c48a4203ad5644620a7d2992d5d04462dc8a18820f08dc1198cd882071f5c51f88ad089e575c305408d873a049441340898b064ba2042c315011a0224412828b010a05640888113020e0b1c1e186b306de2d44afc83a5107102161458825011202341bd836f06fa139458287b7010a040c10282c70eaa1acc1a08025083a544c56c8179015a2a7449f8949129624e449a8b9b190a137c5224103810a02343db82c7011208241018b05051620941be813f056a00a40a7867d01e60f0c227962919e2357c0818d1e87871b1c255414f8f6e02241018209010a00a404684e506de0dec044882505161edc16380850412080c10286b3055a053c0bbc55f049d053e58580f1012a0f0c34684d302ee2c1c0a781d528e614cc2c5849b23852c1e34684d302ee031c8ac4afd960e2bf45a285cf16c52c1e5838aef0b962bea583c5d10b9a2d0a0a7c0f10d1a134c3a081d502ed021618a808d0f6e0b1c0448209040a2c1427283c3104a0dec1b782ad003a021403191d92cfa1b140a78b40960b02341bd956a9607))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c39083730c2e4e448f4824305fa0b4421888291487290459a8b390ec22cb2520ca4116d21da45a94a418ec61dec5ab48299c1e3dd47c397451e090b465258a43149e29045298fe50ec6207c46782d08e27087ca41838c8b3f095412c808101da528c66185ed2a6103b62f68f4d0c3635242f681e12cce03b47ae8f610b3e084c02780451dee5d14700459f8bda185c66186e50cc64282076c5ed20de330c1d581e127960f6c02996c704260c4c10f80ed048502062f693cb0c364ad438987251e9a35248ae81e12512599a01bc037010237d44148f3504ba167a414c0811bea20a4794804503c200dc69a8d310402330c83883ab15e2394c12c8f2b29da2bdc5ad90a695ef20a479480811bea011469a8d3115ee4f447554af7806e20a479485ed04023cb45788e5304b23cac57b87dd03c202046fa94ed198641c41d58269008a34d4698900b1e5e2d6e1ee94b92ce608ac09d82fa95ef00e43e8885127760fac0be85692b7e4ad43f94af181023092414c0811bea00dc12a859e844b08941424081806e020477388291e5209541298e532ec63caa414c0811dce20a47968413046e00dc5788f3504ba556c5dd8e5295e301dc01b8d351a622bc47298259171e3caa578c5ed03c200ccbb1905b2ee62bc2040c8291e5a00cc2098237006e2ebc72980811e56096c1298f351e5217b4661905b03c249143778af181ae2adc5ad8eaa81032ebc72988291e5a00cc2098237006e2f9c79482570af23cd42f68b79016a0064aa1826901025404395864724d2215c42c881910161f3414f807f0772002cb3a838c810300dc5f38f2904ae3cd45d78e5316f202d400d85ed10523cb42bc8077048203d40198413046e3cc4933845910ae216492c880b0f9a002c0fc808101ee2bdc57884230d62110c23f4b79975e394c4148f2d0066104c0be81a91e62116492c805916f23aac5fdc0d708692f9e5d78e5310523cb4a758f3108b249645ddc05917f52ebe4148f2d082600dc69a8d312abe095412c91d51e6a3ca47958f310bda330c95a872b066e15a42c2857f29424b4c8e28465208d2e3e661833703c241c4a8d94ad058e15a4a50821f25a603ac831817d27f120a601b8d351a6220a479a825d04ae096c7298f291e562ddc5c54b5b96b63cba5c5d0552e4a32f25bbc5f7066e4652414c0371a6a34c42f682011e5209541298e531e5601341f98829066e4c4465e8443252d20a601b85ed04023ca412a8e53009a0fcc4148619049e197c79b94bd16ed20a62be803704023ca412a8e5304a63cac69a8d310e2a495465e42018bda330c0f0858700a654ca01bc0371e5a20a485384131bea4e4c72980392ce6124ca5c85972646080479a85730cae2e2c75594850fae22b440c880b0f7a182c5c78f290466446400385d3054209bcb084b8f971e080479a80371e5a15cc32b8829214e104c6fa93931ca600e4a4287d7115a18142ed906e971f080479a80371e5a20a485384131bea4e4c72980392ce6124ca4287d7115a586c79b881900d2195c69a8d3104d250dc14d911902ae08bc7948045012d2e2e8a3917b04f60742414c0371e5a080479a857310523aac5c58df52562394c06b905b266e3ca25c5c8291d56080479a80371e5a451c13f8f3719ae4c3401e8f2f2c4e3b9a414c2011e6a00dc79685730f76394c4148033184920a601b8f2d04023cd42b987bb1ca60fac42c87cd29f6460c6fa4201840220a48158f36905320a47558b8f1e5e2e2c98f4b938ca208dca6b4b8f90523aac60a8b8f264646ec6fa865f046e535c79b4b8f9a4a2e2c4148eab171e3cdc1398be71e723ccc79b8739171654846074b8f840240aa5c5c8291d56080401b8f2d0826429c6fa83dd297259cc9c99323182a123469285971ca63ccc79c8039014e1f5c45d8a3b1e6e197c2f3861529221b8426a92e0947710b413987390c5d20a601b8f2d1052104c85394531bea01bc8bd80d92646124cb6481d0905308044148e530bda080430b861b0c8e197c79b8a3b20e2330c0f082691b32084c82680451be928ee01b8f2d0072080479482330af222845c985970b322e2c12048298bda035c80f861b0166093c58a83312ccd080601b8f2d04023ca44148e5314764aca5c5d4b91e5d28ee01b8f2d1052394c10083d11e5200fc119949f0ad234d46988413214e37d4a5c9673264630542468d250b2e15743468f390d5628ec06c80a7209e3ff475587d704d2075c13988190f7a3cdc15085d30be6094432f90892df928ee03494b9201250fc86c90512b1206b43f98a3a905300dc79688290826429c9c98df490530804794823329f6304a100c569006e3cb41008f2f214e20a46fa823700664ac47298bfb16b7500c3ed8c04905300dc79687bb0b3f53ec72942018b3e08046fa459f8ad200dc7968413046e00cc9588e532e7e3aac9049402840300dc79694b92ce653ec7298039014e1f5c40c8c1504025a04113c13511b508062ae822f1fd2080414d8269233900de01b859f044e52e4b398b8b11b6490c09a42278b3e089c01b8f351bea08dc41491b907e63ca412080150aea2d6c5d74829844e394c01b8f3520ba1f5c3de880b115a195c82691af072209a411b8b8f1e6e167c1fc8d351a5e34cc69885690c0a182c2ed85df2e762eec7948ffd000e540c0ec835b05fe42dc23c85d31dce) (ReplayFast.packedGroup 6 0x38c8a48ebb050a10bc9f883b31f1214ec09a802900ae40a43ee87e30fee22ec670839b0ca218b20a5cb0d2b8103b60c180e3056a0c9c1ba8ce12b021fe47b887e908b200f4080406584aa097412c80651ada3d947ab8d6903c22ddc09580ed008a077ca768213059245740a58037291a0cd4acc85f5168a1a34078962c8297546cafb804503c2084ca7681df1e02052c8b68f708297038c6b48b771ada0b248ae82b5006a07849dd87cf0fa6400c3f48101089e11647c1814b168a05348ca832706ea0ddc8c285090982513a0a6c3d31ad235b42ed85f30bea3e3c3468cbf1f121544b37414ba2b241bc1ba83772cbd03b6032825d04b23d9412a8f570256382c0a58f7b029a17cc076414daa363c048ca948d20de0c9c01b95f7029a3dc402995bb299a44520a6c0e327761f3c80192f702c503b6705951b16ee35a46b684210bea053400b801500a63dc420980ed0d1a0b241068fe9081103b60769295119105362fa8b7703c256ec88a821304863fa4164835504421a34224840a8257097403282591eca09547ab8b771ad235b40958f7100a65c9a0a5c02d2c2646dc7c787c7226e17cc80293631d7504ae16880390ad2097403282591eca09547ab8b7703c235a46b6814d02fa04ac22786b107da457434688590abe1f348ca948d20de0cc401b94892bee013cad582c7045e052cacb83191c160e34b0a84f3156e3dea0a5c21f1ad235b45a2968f048604ec0a5412b84ba019412c8f6504aa3d5c168814d16ee35a46b6812b006e5234ac985f522ca1a347c186ab2af904ae0a6817d07a607846b48d6d013a056cafb9489009e0b1cad392f9024204fc7c484c102ee039c0958e0b0f8e46fa0bbc33104920e941c1412bab560c7c0958b772d1e087c465906e829b00e41e9856916ee028c04e93bb0f9e1f4c801885307da113c0bb8f01009e56acac9803710523e0c25e88cb232a41bc1938331043e058c06f9153160e0534b4748cb9ad235b42ed85f30bea20ac7c7868d084e10ac3528f7b25863e22414d593006e0b1cad5804f200635a46b681a72b4e4be4090831f1f12007401280df1fd64bb475d81b51002034a0bbc56900724eec3e9885307da113c3e790031ad235b49648f830aa205dc2819361096e13248ca963d006d05de0f081a1006e038c0bb8501084212dcaea919482ef1c5c1bc817685a30f8c0328675151d03b60be95f7006e0cd4b3840e7ab56039c8d340819a1e35146ab4065a79617b4040825904aa0194076906f1986161c2c2857f04d20c9c7ae8d51291a0cdc01b94a122ba0b3c7b78423238a112c2238f6d05a23acc93d8f7320a2167c701802d2c2634fc7b5459f80c64492168c187257e06dc3ee87f723f10b3e265842281db4f2c6a18f4d1e9e15f42c180ed1d5e0b3cb9d865f26f212dc99891c50de61c543908f551ea64c447ad84d10a7e00dc46584eb1fd62212167c0ed1d5e17b47ac82cf20a20b447a88409297a01cc127846f86620a12168c2731616402c6ff87dd23be11e43e88f53277e3bd2167c3db1a864f2c2f6954303ea006419b93110846110c8e140eda796350c2f697491bfe4a5c016933101da3d64b098f512d86163c828954281db197c13f9379227e55eca164065a79617b4040825904aa03b41688cc30b0a0194a46833d1a9252848ae977880cb17b42bf858503c215a49698037030e05fc16780650e42560a167d3cb0bda3d846a496671dee4714a9540658ad24b4c01b8187198617b483783ab0afe16140f0817d07c64f2c19b82cf009e56ac163821f08de50846af8b8f294245748d394ed01d62d14a1e813b00ca04f2237c38d07eb0c6419542cfa7961fcc16791c522ba40ca168c0810ad2095412c80ed25a605f42f68f4d05a21aac35986b12b060e341c583a3066a0f3c01b831b02fe047477a42d18ad200e41f5884f200a4b4c1f185ed283a164419a855d1196540432f8f5905a237fc90096131d5e5b0c7a842d1a9723d4498f96ef1d5d03b61f180ed05a20fd42068f5087eb17b4a5c855d0b221aac30c971d0cbe0bf6a5e954285a3104c6ff40ed81460b44206841301d90b462f6906f19860eac2c281e1279649ec32f900926f25014bbe80dd0e2a53b402294a122ba4764a1b80ef005103b62bf8cc30bda41bc9e593ad01da38047028cd5066e2adc20282a3888e5282076c57f0bda41bc9d68cc3075616140f093cb008a52e47af8d57066e53b4a50915d23b200a42258422810317b430d825504b202041688f5301da4f2c2f686f30e2a1c9c3908f5b0546550ca4d8037119612f417e846f1de90a8e168825504b2020407687211eb61c9c38a86f31ea6350c9e585ed0146167c77a8713006e232c25e846f049e0c9c1d583f52d8a493c3e7853f1052400c7aa868d02c240ac2b381b50c2e421415194f687eb12f4002802b0072494c7a7900307ea292e442914e88df350c00c81e70d1a20a492780391e9e11bc1fa48298a7e57247aa4713866a093c0f38bd48b3f1c847ad93cb0e2a350c39386f30bda00d40c682fd006e0cd4127802303ce0794b1683b1014a1f5481e91571eaa0714815828485fb063401a8d43097a5b1492787cf0faa14fc801903d1eaa33842768327089e093c01181e72cd90b4612a8259010203b42f680a320de0784a8d8cc329461fcc10081ad0b3e0834109821f008a)) (q (ReplayFast.packedGroup 6 0x40142ee882b001a40a25d7c2332ad908b62d39085045a033a5c7c17f006d2e168bf92f308ca1c5a5bcd31107dd2da62f6950096a311ac8e294b096831b1c362840496731cac3918664961b09545c94b07a90a401c8144b0384aa540a57bcca719521dbc62e4a8f81fa0af20c9c0fd09c2064a4c5c31f064212ca3ddd33120010d4e0d1915e82570f6c7598b0d131615a45b4812b06a6107c013801b2e2602d2095ceb100361eec72080b1131604ac1ed8af707a11eee0958ebb04b6262c2b48b0d07b61eec759498b82563aec4c58eaf16062ce24c5c98b0036009c1a98b07151e0f1a583c31106320842547c353083e009c5474b0387b63acc09585731d752a3e1d183a504a1262e1a9841f004e006c58182128257107c09586170256107c1f0802707be343c68586190d562c1a095c12b1c820f7475a83e10cbe3af42d080650b322622095c01b016a343c685812b17f22d5cbb1819d1d6e15a47508a8f006d04ae1a98d0f1a1604ac1b283cc82572d04095435387b63acc1ee8eb506a63abc01f8b0d13162d4472094fb2046376a5a8c98b161a0f6c75983531d5e00fc5a84b3984ae261a4c5c3db1d660d4c2bc8eae86a70d4c5868b390ad20f6c759898b16d3390401c8b5187d621643ec8065014d262e00d80b113162bde75d83db1d660f7475a83e10b16419c20686b3295208bc57b8ddb006650a257bc01b004a023c4cf892313a6047c07d8ea09317006c05a8b411d7e0efc75894eb15ee3ada4b1c22f05260a644b1898d13165c742dd89889683107c6878d0b06ca560a59cc35316a20d4c5a08b391d752d065a08e41004e006c05a821316a23aec20f802704b63ac45adc375049d2d065a08b519a16343c5ab8eb116a20efc75f4b5795e22b7a5a8cd0f1a160d9456f4b4187b63acc1ee8eb52c1a3aea59cc3db1d6615cc4c3435396720d4c75d83db1d660f842b989c720ce0f444e08b411c8253ac8af8eb7034611647504b4180ca260a59cceb106a63aec12d898286a7107c20e80270036343c685898300ca390405a8b391d620d4c12983651d5e5df412786132ac21b945a082129673260c0328e4107b63acc00d83df1a1e342c578976317f22b7c7508eb708b248b44e04b07a3b61a3254ec40d25650d96386871922b90d4e09583531d5e3ac4129898286a70f7475a801b28625a7c75e8599139104ae7588ebf077e0f3458386fd1d6e1bec75d8adf130604ac1b2836106a6390449d899d135e067c9af8b191fe22a744e64b0d87b63acc1ee840d1d692c1e75f8eb1079a0efc4e74af7883e343c6859763033a3a8401b8af10c3615a45474af18e2a1c9c8ae4a8f87b63acc20f802722ce05da529c855207a215c456818f0e0213b420c8602919712e437c92ca919300cc99f482983ca09dcaa1480f8d5e0b4a100c5ed291a08023fcc2ef05c2090a3fac1312efd18f61c890b68c5b1a6436c855b0cd9157e25c8b728a771be4886978489e7113caa4439b8bba2e121c1c25d2022229445790050fb240a4000948486ab095c1188bec85a3599c30c42c1832e5342133c1b721be13046b04221a7de437a0a5c21f183a090a062c0651cd203147b282531eae052c02594fb20b602d470580d71d76099c780802f04423dc411b94030f8e40149008f8f0be644d4aaa973a8443052c1104267829611e47b88221a9f6382c019905b01ae3aec0f0804b046e500c3e487c710a240141f592010ad23e3cae08213226a09e4869414ba9f6382c0a584131ee1053686f81b70982038cb6087dc8297012c05a8d691ada46e465e85892a7a11e40d780eda05e4c5a062c0651cd203140a58f71029a382c20980651cd203147ab80ed1d76052c7b8814d1c1608c401f94030f922144bb483ea829b0194a7d8e688297454401b80ed2ea63c04ac081a91f06415465e86b11d7653ec705814b0d623d5c6b48d6d0b1a5b9496b855d01de3dec13492112e823e220a5c0590f921f1c3fb900519c240a41938f8f0be616342b0824e81db4544076803681df092c12681e7066e4952076c0d7016202cc8309053002a06a47808f71019a3e0c0da9575278903161a080651cd207a4133880f106653ac7c18b7703c2012c8a8803701da03bc17095bb29da0b04705914b046e0c6418f8321018a0c9c0a58f01034656cc8a4884c829715a46b48d6d005e33840bb87f91ee21f2c2c091f520423dec24692550961031607681e10096454412780b104920e0c20f85f32d46068c7c782851e02031401780292c2604d42058f7a81db2ddc0f0804b22a200dc17a82ef01da093c1248b5104d209dc10f80df016a3aec0e695ab02fa4fc409a863d1f1103b6a758f8303c2012c8a880370296546c10980ed1e01052e19394eb1f06012c8a880370ad2052c7b883db2b025d4c1ba8f01229644ec670822f0442088cb818e0b0ff204d401787cb081640847bd414ba9d63e0c0259151006e45240bb8f01034656acad98239109903bea758f830096454401b814b0ad2053419380ef07b63dc405a817703463c02077c3312d1e0c9c2b494eb1f0607840259151006e35a46b6943d01de3dc40bb8f01034656ba0bbcce10fea120a077cb7703c2012c829958123ea0dd4077914b2d6600a20a6d4eb1f0607840259151006e0d046b48d6d049e09242ed841f084217cc1348b45016a3e3c0be81a31e02) (q (ReplayFast.packedGroup 6 0x12c2c382090dc6373467a8411054639fa371c0450096104c2068cc50546373a104c0f910ea01142bf86110c260824209840d27960a8c71686ab182a16847198b051c61082607c8875008a15fc2c386110d56184c3718c150b4208242088e291c462c14713420984123f0a371cac90a7a21dc01585870c221bcc1518ab71b3e12dc44842098d5630542d08fc9160a3f1a07cc6e313ca4f2c00d8ac90dc218442118613040e21a443b88750412013c025857f0546528460a85a109a206b407c49e590ea013c022804b0056161c30886130ad2392c6e18ced07d60a8c4278e4d182a216ca5a8e508dc72b2429e8877009e00ac2c386f30dc627946d08d27162a367a4f2c613040e21a4564853d10ee21d4104804f0096006c015857f0b0e184437982a3182a16845d984a30952108c3709099096e528492784d11e2a06b44f246e395920824103802b0c2615a41f592d32796213c0be885b0dc62eac5bf80f99766128c25480f915752eae43b8875009e011430886131bda0a8c78d94b5182a3c825bfcb7f20e11b8e2b492c900560fac427885b0c2618449e5887517561b8c60acc85211618fa5d5c04f008a1aac3098c37175637cc6f782a3296e2c125d5c2070c2630545d54c37809e3c0a60ac64f220d2eae0278f27054652d478f4b7f8afe4eb411586e321150a8e00a861105462ada58ac4b91123063492748698d8a2242371c6110c262adca03861110d22adc37194a0911b22342764b0fa78e120a564c61308652aee6368bab0b6e31ba548c6c50036184421186e109965282151c2a3080d279e26694a093cb2e3c07c8b3a89571b0425548918d822eca441c2591ed121de308801b0e56006421184c92ccd21d69e586df0d86006c2c386110d56184ca5082cf10ea4224a0e48758d861c84bbe4869802a101c22392e085471b1c37182a2904f0f848f147ff8e92190a3f7ccbd20aa113c2b4910d09d91e0e13f8ca28e13193412e882504e600048254697863e3052316c6df0d461e0c3974487863243b2231c1e129d90e5e69c83971c8e063c73244618d4a162a1cbcd391cbd0d3e26796dc862b0e9c1d280d085a704941c98826856f1a443b686ca822f045c5a687a50f4e10ca0cac79b169904a60939380822f1aa462186a718e61a8c64a86cd0d9e045c0948c55062a0d041a78c4907460f2a094c6a91886045c56483030d4e31cc07d86cd054a1a9464186a3192a0b4c1ad9399103a208c3e1907510ee121c24e8c7b09be1dd458741178d9a1aa462186a718e61a8c64a84a9094231ec63a846116fe54d4441909f0252315417f839306b6045c1e041298d4e31cc3548c4308c22dfc3518c950d9a12a463d84df094231d4347812910ea03f45a4953510fa20d440f850f0a721a946418195186e0adc9628c0e856f0adc1cb8f6288c31b343678461218e3152230c6a718e6118409686a3192a1aa462186a519060bfc1ad866b0d3e07bc07a8bb928ce2a42230c12d094231d421e86a3192a12a463d84df0d9e1a9464186a918861a3c33b86c1103a208c3e1883310ee23949c2845f1692118c2308c37190e305464485b11771118e36686a918861a8c64a83a7075a315462481172d4d118636686a519061aa462186a3192a118462a835b022e15cc383446195760d041cbc371072d0c563548c43054a1a946418c950d362b2407d8303057a207441187c320ea1f0443b88e5062a121c24e8c7b09be118c23085730e11121e564869b089e27944f38c75095a1afc21e812710d2121c61e853d0c5a109425c88910a390c56354937b18850b4e094831518e61a9c36982d2862b424c62183030d424e043f7881f195a435a094c12502522b242508c74832b0e940a4c31d079d045e19184a9210631ec3ba8c948217303c08b8c930292310c08588d7213e233c43887ff119a20cc62a8c7b0ef60c2c34b8315192a1eb47b4819516920dd4624838f20ed06562718707052609743008bb9032a32ac64143158d2e0c54156938907822dfc1c8838f052630dc6248bb9182a0ddc6a4469786be0d7464a81fb1691045e62a811705a72ee41498c0e822f31ec62a8ac919260524621810b11ae427c46a87c1055a1dec1858313181e045c1e096d307222dfc61b870b0965045e185834106be2c5464a8b7f0d5e049484b82d28217315463d877b061627a49ae8c730d961a4c64186971772543c18982050216045cb81823e8d2f0c2c3658693190617342dd8c8f19125c741468c368293324c63d8c550ef651ac6498c5518f605245648cad0d2e1dec18588cf11ae207c84f82bb057a03d49c48b7f152204b4a338bb903d6303a0a4ccad0d2e1dec185946b119e235446b881f0f82427c15d82db03d2052403b823104822ee2656c357181d2c561af8b15192932ae07a950e962b0d141ae8c49169205a60b483ad16290e5e1cb8c4899531a9498c440ba5be102a440c6a716990b7635f82dd11021222653d747270d328e8e380d299433be45c78e60993701dc1204c9791a251aa643c6c504560bea642c63f0456190a638d30b230d31762b285a507c200a262bc6630c2d312e9008273085e4c22618c7db280530a606d943e91df049c4774c258d8e576a0fed3df03f930660a59070982b087c5a145d98bb20fb2609c039290930365bb94a0980b3284651876f18ad2f9e2ce94b89777) (ReplayFast.packedGroup 6 0xf841ed802700360f442c582c904150826094841f07b6009c7e98d61041232b4195824a995b0f841ee82e30632169465642098252199421882089ac3424c18e908307160e8c1e742098256107c013824b049e0cac31d8373063a354a045c2090115354e6a98d6114261d5c5084d618ec21db451a4d53945e28c43ad8a0e9a7f0f841ee86391fd934e60ae8f3c83db5a1c0f581ed134534d66998a350ed22842699c7750eba284a698c7750ef628ba367c6cf145e1dec5084d2f8efa1da44ba939112f5347e518875d145d342e1df8f5c87930f24681c373049d170e65885c312f132c64ba83191395321ea7a8cb08f831db44e246cf8ede1dd450745c38ed625da094c3e107ba1b3c2e181290f82340c64385c70b8a34164ee90d112d1340e1f083dd144226342d090d10c7225dc143899899d318dc2d04b2387c20f7459189c8990f184c083812b07c20f7450a86c50b42169431b8af105c60bbc50e83c90ec6271a3e0c1290b861b3c1f083dd190e1f046744ced8b92174450c4ce9944217444ee4c878252170c367812b190e28846218a2312e61d5c18c90ed144d321e1f083dd190e1682655c3e107ba28548688970990f0f841ee90d10c6e25dc4bc875712f504a62e183e107ba04a43e0c65f0b4104a684986c10b86041c36783db004e006c4d281290c2643143518af1041e26244b9819503d633a44e441298d9e288c2e1841f02522724654861a8253424c4d2869d02560bfc3ba835b141612a4251892b13e2435c41187c1025212744ff45c38256196c36783e107ba287c86885a505c60bbc64385c31a060f3c4e546cf8256196c67686cf195628a42dc89de9957321c685831d139616dc4b346cf99da341436090931906321c68586cf195534166768d030b5a16ac5144d038256340c6824d0b8642321a682c65b1451340e1dc812b07be1b243bc877b0ec62d3c50b8a0d145a1b0c36f942329420ba42a5874e9a031b0c36f915c99eb27342d689c68cd70bfc3354cf3abba42e4a674caf943616bc4f14111995e04444ed4caf8b5e32ba676c65f07b60f747b585991ee533ae4e985af13dd33a61ab8f948b7716ec2de89e0857754a415d4c7398e6261266bd6d11cf2094c7384ccb93c2278c3ab89e8983330641204cbf989225e25bfcb7f11f932de1ed83dd1cfe16647434cb387b60f747da85991f7532c61f083db004e006c9d886a50b2132be2d689e090d3009c00d8868995b28a450f85bb12e932ae1f083db07be52a42c892aa990f107c84190cf0d4a1852641c2df0cee433a63ac9e10b9a25a2621cc43144531ce4c685b9131131b64f085bb13b931264b3876f12ed310e510876f139130f651185bd12f130464df89e10ede278a606cbab145a28a43b189ca969f2d3c5158a290ede272a5fbc9a10ed226b25d5cbab0ece1de45184bab93a21d7c4e64b4f969e273c3b589cc969f1de43b98a2e964f1de45074ac9830e3cf2095c3db1eea30440958ac91bb200cc5d58e9b1a0a340c5a7841f07be0f74b098e9d0cbe40ac60a861928461b7ca504ac987ba3044b268bab164e2fdc5648f9097ef220c4c24ac99822041c5d58b4f07be2fdc56f8ac915e22c2c32f8dc097ef4acc01c856907d621643e6919119d6303470e4b27982200e41ee964d169e107c59386170c3215a41f588590fb21f34a1d9191110633ac6748af0964f30441ee964d17562d3c71e8b27046e2c2c5fb8fe3226e3b925d5cb4f182204ac1ed8bab1d12479c6ec4bab982204ac1ed825d11fe037461e8e291756417261ecc1107ba5934aaf4c1187ba3dfc60883db187a3dd420f8027049609a401c8065255e3afa61ec41f004e093c157801b1afa4f4261bc551219530460958e6c97570f6c1ee8fc902563a243e987cb236e38a46d58da900364f425bfc5bb12292d3e1ee8f7e964743444b345a9844616a21bdc5c7139904ae5bf841f00360f74a7d8bab025630440f980d7079a02d41bf86190cbe59341bd8b4f07ba25a411b8b2298630de4127412b803602c406b94fb16fe0f747bf8e0f025600cc2078c3705120a4c618900a986f103c4c24c11a9f62dfc1ee964d137d0dee1e6915f06f652a418c87f9079d2d3e18c8b4e97ef00cc1ee8fdb083e2fdc5fa8fe297573e44a7d8b7f07ba3dfc8f38e0e964f0f6c1e8824117562c9c4b84bab846e08cc70e4b278ae62c9a5bfc3db1ee92d5e2d889dc868b0d144c1834b13390d161a2834312fd21de20f887683e7006c0584011802207ca593c5791f652c8e7198ddf263e38fa58ac23717e92c168039200959333ac5ab8e3c95771aac2c54a918072096491980a693cb08d42099498912f0b94873489196460d0c1ad8b2688fb062c44b446b89860f6c23e846b18e121de013824e90eb179c6084869a9ea4ec2371d33320f103c615980f12941184622c97428a4308dc97a42a3897214fca404209971e435478a40f990ee013c103804b003600543088613159203e410482a305be0bac8418bb32116108c290840685470a8c38a8613040e2b2407c8869002e52845488bb30946354a151c6130096081c02788771592082400d86ab2a8908263908799041103e63098207159203e43cc8bb327962dfa104c1b3072e2bf207cc04f008a03e410486e30826103466582a31bd51b8e02780450b0e37a4693841105463c4a104c0f9008a)))) (q (q (ReplayFast.packedGroup 6 0x1aac5a7856f1a3e5c44837456f82520f6c095820f03e613f41f0858b0d562d3c1a286cf0ede252a27ec56f041e07b41a285fd103a07cc09583e1004e006c1ee821121a218b43b78d890ef60f841ee90d109fa16b44b3462d87c20f740f6801b0ade009c10890d1041e0444510440187c20f6c200456f8ade34c40f6456f82520f6c095820f103a17f41a2862d1ee207b4102898f0ede2864300898c88c30f841ed846089f723643be87671425083e107834510d204aa107c4fb03da04a41f083db004e006c230820e89f721e42b741ed8bfa20740f684fb2a12069c18b44fb83da0d142fe881d03e604a4095841f004e13ec3b787630c5a2d3c5b08a348c5b04ac27e838112d913ee0f683450bfa2074094812b0c5a13ec27e896d8d5e42c422f462d883e009c5ad44fb825607cc5a783450d9e0dee218891483db0d142fe881d03e604ac1f083df06f615a40f6862d169e1b3c27d86b7137a28bc4d48d1f20fa10c458f83db12da31240f78f4e92db107c013896c937b07b4316812b068a1dbc4c7496d9b7a0942316c1ed068a17f440e812b09fa18b44b28b27141925963be877b145118b6095834503da20742fe84fd08be1b0c1f083db07be041c38b8d0a8b5b16b4505445f88be284c3b18a0e88bf1dec3b48a3083db0d142fe881d025204ac22f84fd0d4607b443c862d0da625bc3b4897a91b328b43b48a0c90f31b042fe83e107be21ce641871683db117c40e85fd09fa0dec2b48345025204ac1ed882303da360a411c6a30d820f841ed83df0e2e457431686e517ee07bc7ca8343136a1da44de445f86f615a422f8d610adf33d42fe445f86f60d142fe881d0256117c2b788231a6616c42e48ce913b9208e4118431120d208e2e4837a8adf1a643ba877309ae269c506849d03de13ec500866b13e610f446c882288bf0dec34c834502561dd42fe84d7103a04a41ed8f710dea33d44b2896f054a13ec24e896b12da1afc21e845f10e621e43e287c30ade19aa67ac41d1b610dee1a285fd103a04a4095837b07c20f6c27e85932c06259e504877b1431164e1f083df0d82164c504877d0ed2285c6ca8a1c86f70d14095837b14361dcc3ba8a17141210c4487437b82520f6c1e8434582520f6c6cc83d103e60f841ee89c71b5236ac4e7834512ce43448f48cf513910d160f989c71b56273c09483db1b523dc40838d990bfa20741f083df068a36b438b81ed1b090d160f9837b07b636640f98dab139e20742fe84fd138a37044ce81ef1f2a04a4351872f0dca0d144d74dc183e604a409586af2a121cbc4e686df0ec227426d5c12907b63dc40f98daa9b7b0ecc31d90cc9b5352442fe4d99903a009c6cc801b1b5207cc4e3812907b63dc46d682129b631b4c353909a9b5b0e046d589ce9b5307cc6cc89c702520f6c6d489cf1ee236ae30089829b43271c1f0802700360f7410890d11b4136a66cc85fd103a07cc094812b09fa27146d489cb0eca1ddc4e8862d139936a60f989c7004e006c6d489cd218a59126d4c1f302561d844e88ce91b4316b44e44d998bfa04a41f083db157604a41ed841d07c2419c84d45fd903a17f420f81f31b4236644e74da183e604a409583db1b420f444e39395148d36866d0812b0de607cc5a789cd0eae274467489c90b7226fa6d0c3db02520f8423081f3004e006c4e3820f045e2c8c2d789be8bfb17f46cfc12b02520f6c9cb45fd883e17f440e8d9982521ccc618c027186117f62fe898e9b13286c2d68c429a6304a41f083db004e006c5dad417041d2d86125841f004e5c44375824e963f008406680cf0c763b024c7c12b1a6228440f98b4f129710c448b486987b6342a2c9c3e107b6164a2fec027003617f44349093042517f640e812907c20f6c4a585fd0b271a942c9494b883e009c5ad95088bfb24f450d898f0252107c1ed8027135607c47d085fd1456092c69f8947995e288a49ec129083e009c35191db0e5920760f98129025624ec6c4893d129220743ba87691296253435186df0e59207640e8937127a25244a184a9004a006c251811b16321b0415686a922ba2ddc18b481d928624f44a48d8903e624ec09483db00360f7c01282b505fe251c48d811916c2252c39986a3068211fc39693a5127e1b944a686a121ae24e458f881c96c30ad449e89491b1207cc49d812902560f841ed83df0de61d745da894d070e3dc483e86f90d4e3c5407d893e928f24f42548948927b36240f9893b0256009c00d8021004a1dbc3b18779129625344a386df21922d842e2893c9b1307cc49d812b083a0f841ed83df004a36246cc89490ef61d8c3bc8943129a251c3618ff50dbe041c0ba871722ba3fc43578939126e0d0c7ae4d9983e624ec6c4812902560f841ef86c10aa2250c3be8769128e25346cac1070e2e18b26c4c12b083a14144a585070ede128c4a44d81945228b43ab8a2a9a4f10743538ad8874b349c38b4209883e0e94b2c41f3879a107c013971302520f6c6c08d8904120f340f9812b083e23fc6c59195291a0dbc1b983db0036009448a891711f21d5c650891902320c6c8764d938a5242226c4cb4d0d4a424c10481f302520f6c013801b042636246c5d7072ded362610488fe99d30f841ee8ce896ff2dfc4884d81841204a41ed8fd3122508261e6841f004e5c4c1044d6192f2278c2e48a1a995b) (ReplayFast.packedGroup 6 0x421a15fc12b0eb60c1c15f8393087a22044f6443d89460f841ee85c912d643442d789f08727276425189d2857f1b5c095875b0d7604a41f282bf13b10d16360841f083a006c01284a90d52457437883a306de49b408d8b18857f04a41f286990952424c24e8923133e275421e82a50af215b4a0a82be860f1cdc0f98129025613ec25189c105bb321c4e383e5137d07ce094812b077207cc39b875d09f621e42518c8713c608564fb83e5143507ce0f98215145e04ac1dc8c1105ba174465f42dd945e04ac60883e107ba434410cc5b91885085664381f3041f278c50d812907ca27dc35386d31ac107ce0958775068a07cc10a8d35041e5c4433886d30b2508560f983450252128c64385071a7e15bc24e83b30c765c4476087510ce21b54375850b09521b4c10a848507260b744b589f1124a27ac10c89b285bb0f944b88a15125227f44db8219860e086409383fb054e0b7210ac96913a6276c49189d51362277418382190d36049c35f843d054e0e3c10a4507990e04ac3b9812902ea277a0f9c3450252141c2ac84a303e61cbc643856e8e5f04ac3b981291d82321c39789df12d2276c31b8b568e5f05d431b85fd8bfa0f94333c9710c5b16f450a45fd99d627c20f9c12929ea15bc0f986710da515be4f48a1d07ca27e22acc12b0eea04a42ac812b041e164c69a4507868a04ac3ba85071a6a083c2b785938b26321c504459392de33a42d88a0a8adf04ac3ba81290ab353d43698a090d4e27b41f289d88a0f0d141dc812907c20f742ac850706be321c56f84a30ade424c86884a90b2618047b283850bfa0f944fc854b211117f64c8895113ba267c49186bd04360bfc0f8812516e1164e4f7899512b228544d1892907221af410d82a505fe4e64092900e8adf15642838345190e2b7c1af83b9025212a484984a30ade18047b283850b260f944fc8431292a42222c9c9e912d233a45ab456f93de25644948971134604940f586668ab30d140958773132e128c4f98559142e53d414689748ab304ac3b9812907ca277a283c43111fd13f64ca83e5132512164ac83e512a50dee1f083dd1a090d16095876f02561b3c1dc837b169d07ce1da954a83db0f945044175942e0f944f9415d87b60f7c35a847e825304ac1ed812903e607b40be815d02ea0d1427e84850bfa13ec7b88507146a1be478a84a30b59141e0ae812b090a141c1ed81ed02fa13f42fe834503e61d744d583590ab224c407b8f0d070e0cd4316455982ba04ac0ba848503e612a427d450783da05f40ae848509fa17f41a281f3025204ac1ed89cf133a3dc437c8f1501ee03f449084a7138113ee69a89d1139e1d6c4e24485868a05d40ae86c103da05f40f981290256107c20e802700361a8c28385590a0615bc25384990e5e457437284fb23d211841088251090a164c4118d2e890b27444d7899d1242270c1a680f7090913ee27d89d10eca272a397c10709f620722acc50702ba1b041f083df10e6141c27c815d095213f41a281ed02fa07cc09583db1df2342c2ac456f8a0e13f41a2817502ba1b040f6817d03e604ac20e83e107b60f7c28189c51342129c27d8359124e041c07b856e8a0f24f40ae44fd868a05740f6817d0036009409084a7023105d60ba815d074b1a8c6418d0082eb05740f6817d025210741ed83a5094e141c27e81ed02fa006c1a2802502ba0e942538121083a141c1ed89ab13ee03f478a84e1142205d431643a5874a07b40be815d0bfa367a27ec4fd1ee117f620e85050946141a27ec12b0df20f6c7b643a583da05f41a2801b004a04641ed8931135603dc77c4345a1260572107c20f14561df4508420f8ee61dd4506415d90ee07b40be81f3025204ac1ed801b004a17f45d5845f041e21e437284fd1d8e04840ae89f5135228a407e8359068a0e94786420f825607cc2fe845f175607b40be812907b6006c01289cd139627443ab89cf0dca13f4763899d0242270439780fd219236844e3820f1305117e22f91b48bfb07cc09583e107be41f42fe88d90d9e27343e089ce91b307b40be8129083a0f6c00d802509fa1ab40908503016a1cd22fec3df07c241f437581ed02fa04a41ed801b004a05d47f888d906ee3b1c39481210bf9236620f86eb03e604a409583db169e33a4b888c4320de0f440884175883a00940bc8d9302e921e668f876f0ec628d2434c6c30dbe041c8ae472f825604a40f981ed103a0f6c39789d10ec2271427c89c101fa3be240ec3db020e368c32c89ca8e5f1b7c361817d083a0f841ed83df004a1c5c8ae86ad1382140c07e8ff51e1a05d41a68ff1135d057609583e107b60f7c3bd87630ef20574356847f09f2117c50686c30dbe041c563415d82ba07b40be83db003617f4094873303da05f420e8025276518b61ed817d003617f605a808a82bb07b40be841d07b6140c0ae8ef902fa10741ed80250b5a3fd40ba8ff10bfa18b44cd80fd136518b61a38d388bfb253c07e895282bb10740be850307c20f6c1ef80250e520e942d686c31fea41f438b8175020e34ec4ad815d137116b64fc80fd13590e961f083db07be34a41d2456f8e2e3c3227ec6af0dca0ddc397434593ea04a40f6817d07b6009c00d80250e5a43243578a191352048407e8213131a083e0f88f0883db083c0f6834503e604a4095841f07c20f6c27e858b0ce2)) (q (ReplayFast.packedGroup 6 0x7c60c981f1025624f448b88ff00ca33c472f83650413096c06241f18d9202bc48b845f12a634043bb877b1295064e48b86a303262454486812b015e1dec482419382f2064c48b86af1201064e48b871d03661a8c48a80f5122e1d54355868f015e51ac4838305119e207c15e8193130e0d5c4e3419383e223fa0bcc91707b6006c012819304121d540bc868f0d5a1c7435586a30d5e4ae438c8397123624fc4a28949126e03ec77c8f010af6241a0bcc209127a245c20e8d01121a23e448c8179079244a46b2417987c20f7c38881790d190826486812b0326245c00d802512b21dec4ad811b052a1da40578209127a245c4348d0112ca25344fc85ad09c1259620f83e107be0ab458c8d010d1a45ac056894c92b704ac48b86ad11c12566057890489c3138477e4953815e271448b845f141e34043bc81071419252e08389ca90d302bc48b896510d2117a104c6c10d86117a0c9c193041224f608384388413009c012801b004253fc10488e10256245c20e83e107be1c44680912912320f246b248e1815e241448b877d0ed2244c1bfc869123108260578905122e1c74351812b0ef624520c9c0af122e1074013801b00420094104815b11c24a4448288f929fe0dfc48082ff06b20f1c34786ad032624221e3c027004a006c01094ff122e10741f083df1a021a3448c912907923d8a1bfc027004a006c01094ff122e10741f083df25f61abc4848d010d1a138448c9129079236d2104c97d11f102be48b820912121ab41bf88f9003602bc20f80271a060f841ef83cd02f20f1c34682df12a50f1e17382f3078d05e620e80250dca1c3c0bc897c8f431a8c680437f927a245c1bf83cd0f422432499c10f126524f648b837f18fa14f421c49338d5a23f2490c6ad1a0123f61ed83df09fe11fa34dc31b168516a61f083dd1266168214ac6a31229082648b88fd0b521a6c104822f089e0a5448982dd0c6e2dfa14ac209052a23fa47ec5a90256245c48c892112261d7c47e4921922e0f841ed89210d563912490c44f0b52083a16ec129190e0b7247ec195122916a610489170f3e1e6c48985cd12290f264a5893c8413113c48b88fd04121a6c2d4891912220f2448989590f3624824acc91702561d7c86289148793245c3cf8959041d082647e8917083e0f8401383dd041243443cf8d0319e5082647e893304120c6448b841f004e1e241e449598c2619924a9c2e9078d253e285850d11b227fa4a5c50b0a1a2364485493d8a2223ea499c41f0036008401283dd190a317431f4931a3a242bc9ae492d87c20f7c15696a0924f3d947cd941a924316cc48a45a987c20f742d44917922e531c0a3490f85ca51a2483c305289651aa46cc3df07ba04e424a430f861e1b2a469c30f06122732440c69d0d2226a243cc21f019d21ce1d58cc28e7b044465589dd0b8a288236dc6230e7915364e689bb06531b6c1c78349065114c60f983df07ba04e424a854d0a6107ce0f98147139d07ae0a381eb1469208e20f83e107b61a9430c858a903b143c50347c19cca1c0472f4559898a156226dc03b09b51a863508a8e859f0f7c16747b186be306a25fc767097d1e3e26195a48e8b00e41f543518eb60d423a1c31d0f1d1cbe2a288d2832b1a8c0ca437186e22d2a34dc3a92bc1051e37981468b9f1ec43a245c388521d0a2c9c3b92df51566341936889b7097c26d4507807e430a27dc0352c3112fe3239700890f10ac25f443d87aa4cf21c9c2572b350c06129938e84330f841ee90d0828f051c10c81eb03e604ac1808393075210f44f08a29079e0c642e785c2887b0c04095876b13be04ac3b5821903d6051c1c983a903e60f3c2e88cb0872728c43b58a2c8603051c10c81eb02560f841ee8301090e43445188ccb0b72289a180c147060233a41c9897712d20f2e2dc8972872733a46368ce9068b17442de8a208603051c0f5812b1462332c2e8897a841f0b740944147841e128c10c81eb02520f741c98345022e15bc4fc89ad29ea425424e84a912f6289c50389330602051a1c9c219041e2d34338854b20c90b76487890707ca24220f6c1ed13d9083e10c831d025607ac16e878f041d0b7610c81eb169a321c18e81290d4e43b42b7421983d607cc09589d104320b744e287711396321c67489c7139216bc0f989be85bb08640f984a313820b74094421983e6273409581eb13a22d3c10c8c1086df06dc01b42bf87ba3dda10ccce90431083e5168771142507ae0f9812b041e0afc3ab89cd06de04ac3ab8877074626a4013801b004a0f341e7837106320c6c4c6894912ee082c497811903d603dc77a436f841e07cc09582bf0eae273420f802706220cac128830786220e8c1b783ca857f083c0958737057e36044a58d52857f1d7c3ac8a2e841f1cdc0958307041e0afc2518393068a10f44d5812907ba12742548a0513c624c41f28303143653d484a8979028e288a1a2c4a3055a0d1221ec12b0eb2083c15f84a3072604a41ee89a7093a12a450089df125a05d418194f5212a25d450f814780f20fec0a3439393ee1d644f942bf857e1d643ad8a0c857f28ac3b28a10841f321c1078c87020e0c1c39b812b0eb60afc50484a3068a12a464389a30946006c012811f094627bc49480fb0606276c094849d13fa0e4c65583fb0826051a1c9c3db003600841ee822f012e) (q (ReplayFast.packedGroup 6 0xc2c34886cb119a235c419909f06520afc3758342868f00941bf869506161b2c46688cf11ae20cc438909f06523fe415f86d506870dd49bf938909090afe4d983e5136d057636183e107be1ad408a907d0d1a057436a84d7057e0c2c5ac42bf822a057426b8a190d321c141a188dc822704340988025020e0c34145812b0f0a107428282bf141e25240f889bb06fe2864271838f13ea1a64a97811311ca24bc84f830f91a60f0215fc025032a04360988025020e0c34145812b0f0a1b0c20e8ce9125a1b543a086eb021a141418782be8227044c0ae430f868e0c3c4da43478d220c2c0c988cf10e21c142718939061f0e3c85b42bf941e25244dd84e3071e0d1c51083df00421fd450183fb057d04360128107061a0a2c361892d0dd604c41878351021a543c4bb829313190d464dd838f068f24bc46983c110860d0e419854c861f1b0c49686d5004a041c145830b0d221b2c46788710e0617e42004131804a041c186828b02561e140988a2e861b00944e68ce90b72272216ec68d05b31ac40ca42b7804a06562e8819485171b3c68089210d56259c1f289ed0ef627d210cc5b9141507ee3558d0083e31b0c1f083df0dd641f449686b502f10656674873c832704ac3c282b7026316e46748a22810b041c0c940258262041c04281f102d200940c9c78b0f4207ca012c1f1010a04c40b489bf13b227843bd830b02561e144f18193032a0adc46b909f004a25449c4834106b64bec4cf402583e2276404289bf026205a44f0877b02561e144f18193032a0c2c15b88d51132009c00d8021004a07ec5af820f89c6150a0fdc12d015e043ca338969052626120cac9e113c626fc18589d90ef6274c26f935d11aa22644ec83df07ba15042859458832712d44df89d913c21dec095878513c60f841ef819306b60d244cf89b10d6a41f20c9c9d913c226fc3bd812b0f0a278c3488923061e235c84f830b015e0f841ef93570c7a0f044a88991071e440c4d894cb20fa1ac41074169820e26fc4ec83e107b627a43b48395025606544f087ad061605a40c98923096a1ab41e08847184a23441b2830f0d26162c4ed419393b227a43b4812b083a0f841ef819313a6126c29989d50a1a3d8c6b2871083270c2c3b4935d11ae427c9c5416993b227a40ca89e106161da4083841d07be0f740c9821913a64d744669075051607ec4cf8343136205a429b8951117e2f4c4ea428b804e006c010802516be0d744c242198682009c00d8021004a24cc97d8b5f06b2267a0c9c3e1004e006c1ef8021004a12d43568c250d1a1b944d88343068e267c0c98b5e832b1da4095879713c606541af8984832b1da4095879713c60654478909f11d621c436b8ff913a64e3418484a71245065687583510a1614344a888d913a902160f88085032a0ea43c490190866041c68086ad0d4612d20cac08503e227644f482190f3e04ac3b0819513c1086604289e903e227644ef876502561e6c63a89df0eca04ac3cd83a4810b278c0a380850f2604c60f88432810b278c0a381f1010a25a410c89dd0b7604c44ee42198432278c0a3828b13d227644ea850d13c61b5c0a3875513c21eac1868d3f056e2644466839f2ca108664f189e90dae051c3aa89d90432277414589e10f560c3469f82b7132223341cf88e70e7e0d4428588d912a10a2e3d285a88433278c0a385bb02631e942db89de810b278c4f486d7028e1d540f889d9045e0c6410c89df020e1e941bd89e10d220a2c04288cd11ce1b6c1a889910e162542042d46b061e267c491813101090a2e4f08691028e1d544ea850d051623b4468887f056e51ac18782d90222267c49193ed2a1e044c4e9428b8dae051c3aa80af0db60a2c39d899112a2187ca65421993c6051c0f886470f560864411839d13b907c60f889df05ba0e841d2c9e107c20f742d990d113b90e8616e83210742278c3cc9082874307c416e821913be27743798823073b16ac4ed42dd83e2277c4b482dd13c20e744f181470f1a16a42db89dc873b0b744f081f113be107c013879902560e944f48767137e0c741958b5d04a10b764b481f10b9a277a145c3a10a2e4f9a107c9e112d2171c4ed41f1886202ba0bcc37f13e902be0f881790516083c48480af020e245c3568d0112b207c41ce812a8517128c16e420f92b207c4095820f190e0a2a107c44f03e2083a1bfc9e107ca2862145c28b015e245c355837e878f248c1f28928852b0f8472d40af83e204ac0bc80af122e006c01283c7120a244c48082950ef2245425186a30952242468088f7023e03ec68d43c7922e0ab43578d01052b07c409580af120a244c3b3891883e30a540f88179122e1e74344429582f2245c3cc891483e305e448b87870f3a16a44884179815e2414013801b00420094a7f8179122e23843bd829482f305e448b81f109fe24241f083df02561c6c38783c912020bfc1e3834312060abc0b4907d0d1a23ec48c86c70d82242c43d8914878f245c0bc870f0e361c8c1e341f182f2245c20e88f90a061ab40f8812b0e461c3c1e4890106b20f1e49e83c68793245c0bc870f0e361c8c1f083df055a1a34173880f079211d425743c9883a07ec72c4179803602c40bc4357924e096cba64193822a23f20bcc19302f207c6470890c82f304ac0bc891708721e5c48a417982f2245c0f8841f1861) (ReplayFast.packedGroup 6 0x2bc21881690cc6118408783db1ee2282c5918a1527aa15d4335408f811e0d141e58976811f008400d81290eaa0f744b489e10b76171c4ee89db1a7e33a4a5b899113d2187c32e839f02f210044f1899f2736325c47640278d9a4572012c6c70955008600d8cdb0251006e00d812b032a336c0f9401b825606540f983e107ba04343d18113004a4fa42d08c3d003625bc2de8a0a80370084047812b083e10740ca810d010a041c36081470d4e4574378802700360dd458c4027828e008404781150037044c0f583e107ba04ac0ca81f3021a1e8c9f485a1004a199c0138113003607ac108812b032a07cc3319768811f041c08686c1028e1a9c8ae86d5011e04ac0ca81f30f460214693893b129a126407a83091282049c286814480430434089808f027e04ac0ca81f30f46107400d802107ba05f42718505004a025c209840d1c55051e095819503e604343d1841d0a0207ac1f083dd0cc200942d08146822704ac0ca81f3021a1e8c0f5841d07c20f7486881130a0200940a3c1ed028e07ac0958025042a0f742068ceb09be3dda0a3c1eb13e20f9450a411387c20f74868808f025606540f9810d0f4602140f58499004a103408781131446272450588ef13fd044e012840d011e04ac0ca81f3021a1e8c0f58caf0b5e28244e388ef13f9043e50e85af144d023e095819503e604340f583e107ba198401285a1011e129c49485af1255023e0f881ef07c20f74095819503e619842d080af004a04343d1808503d610742b7810f011e43e4250821f0a6613f42068e311c5a188c0a3811283e3104c01241ef87c20f74095819503e619842d08025021a07bc253891d0b7a24aa0f7c3e107ba04ac0ca81f30cc2168401285fd03d704ac0ca81f307c20f6c08686cd1a4a162a0cac1950e8604320cac12b03d606543d3810c832b04ac0f58c9f021905e61f083db1575051e4a78a0a8257043443b82af0dca1b04351915c82231a7433594110e050436095811107b6043469283d1080252a2086c10d0256198c1ed8111021a0f84057841f004e419c21884b5011e418c10f824a821b043401285a9028e28a42da8a208257044408683e107b604ac0f586ab02f230340c9819506320f3c1e682f315e2162a0cac10d025605e4606811103d61aac1f083db0b22162ca5483071985064e16f82e9079d05e6088810d03d61aac14a417584e604c601c92ae822300941f083dd19da044439e8cab21a217144bb41138226284c40e895e8227044c4ab850d12a9044e288851713f5043e1e38924821b043c098810d004a155c08941318262043420f86df021e1e1c0ba86171d8d05d608787870256064c098810d004a05d43bc81788327064c0988179139a24841d4878905be0f3a098c10d004a051c09881fb05d20b7c0868a29032a07bc1e789cc83df0a5c4c641958f0e10ca0c9c10d004a051e1f083dd0ba216e42e5814712e904c60868025021e04c42ab81f2828f434450f41318f2a044e0a38a2b0b9628ba087c433021b0094083810d0f26051c0878ce903f6288c2dc8a2e821f04343c98147004a043c51785c51435043e20f80272722092a086c107004a04343c881f3124207ec0ca8178821b0c34098810d06b60d2408789a903e226ea087c131061a04341ad834906be25fc01281950d8624b43758980821b04c40128107061a0a2c09587850c8e0434440810f03de0c2c0c989431342044c571820f2d72107440f88710cd60af4381857b01ea28243588ad8841f2b8c08386c307c20f7c36a82dc82270c2ca358363119e207c438811283270c340128131021a043c0f7830b020e0a2c0c988d511320864107893684330094083830d051604c4086810f03de0c2c0c988cf103e10740958785110219ac15e80f50432138c26f893f05b22b6210cc1e90326233c438888102561e1408386470d860f841ed83df0e0a1c1c36a86d90bf21a340ae844f07a21ada0f7c41d020e0a2c09587850a0a220432383dd141e25244d484e305fe07bc9c483c112ba0e442988999140634fc51083fb071a3efa0f7c2ff108e211441088710d42044e33587050e0e1b640ae410f826204344408025020e0c3414586c307c20f7c08982191352043c4dd907d0d6228640128107061a0a2c0958785004e006ca8f82132ed1043e1c782b71432043c0f791c1131907be05788e311ca208484f866b061e07a40f7892f21fa25da087c2ff01ea043c34f892f103e211418742b7871e041c1f083db07be1ac4346949f03d219ac40f87c3108a2394187952f125e135c087847e843304c40868881004a041c186828b06161b2c0898131021a22040128107061a0a2c36183e107b60f7c46788d7103e21c484f82b70d6241f434686d5293e1c140f484d70cd611fc4cd810f071e0c3c48f415da65a4164a834113826204344408025020e0c34145812b0f0a0f841ef811307ca057435b81ed06fe30fc83e84df0326291415f415d861a04c4086811311020094083828b015e0574471882111a2086417f866b27320af40f480f528d624bc87e896312ed08664d089a90616064a0aec025020e0c341458131022633a40ae812b0f0a1c1c2fc841d0a02009405783dd081a104c7df8e2b096a023c656415d89be08645074113804a27d467485b913e104360988025020e0c34145810d022605740f6834713ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9e1f882fb96820bea3d1d1ad0eb61db45f147a1a3462a5c91d877b154d1e7e84994f522951e6e84986d304191e661d695a285f74b7c8b482fa8f2b1d84628436b8dde0daa255ca8709562a823c9c41325611df609a80288eef1ddc3be8c668f231e445998afb051a2c5a3c8c79105220a3c576479195ce0a64589478d980a1e34652877918b51e363b987710ed631621a4c89116362c841a48b1c83db33240f696cd15111ae653086b914bd1e268d68aeb17851e1e1da814688f711ec08e476595ee5be4652875d18b11b1e3638cc08e9f31842e28c5e8c870ed41d886428e8b1ab484044bf8e8a2fa43d88c410696311a158d6ff0562319425f876b18d11d161dc8c3b17d11d061938176860315e4180473f8af20c1a39ec41324cd1cee17090ce8e3b15e412988c88e372e7c5e2875d178d1c4e3df95908e1f57d4a1d43018602120a385c00925b11c1e1dc85ce8e0b01a486c470380861a42183c48311120c1a378c2591afd1bae22c8b0e8dc3096478346df84aa09647cc46db9032496a36bc11b22aa08bc23040118572062c00846d5808e5c8a108c2b908fa136c10887d28d9f0f6c11f45078466094c15c85068023004408046cb861a3fac0029260860340b418046bf8fb6437a2a6c0b50032153235ad049056d1aa62b492628d435b1401b4695881a475219cd3b50e260ce4267847b0d291a7ea4f976d09aa19d42c840eb81d603a426a46958cea0b2c26a80e903320482349d76d06851a4607480288107020c4038540884708cc0c782b7077e20ec211468f81b6402214ac363052a1cc2344d31306850ade32d82b68cd7155c87a40f3889603ca333c5f306fe0784182465d80664cd41f5463385de422c860462d88b24962311c58720550f2e0be93ba86631c3c975413da9424ad2073c2c7009e07842f9919508c641bc89d8331286e0f748ec80e7079604ec09e45718dfe15c430143ff87fe17f63e391908bdf12f4af241dfa0e2330c0ef92cc8ba34f6442e44ff8bd613fa2e6c5e92b8d172e2f6949a8b8f15a43a245c38cba51c22ddc019238516e61da95bc8b6f589489f44efa07a13ba2d9c0e9023d13be27786148b5b1c04b56910e8b5713045f5886721c51006030900510b602f42009328825708dc09545a99016001a2d0c25704b638422b7c5ef158d15362f6950105a1150e1bf85f30609150601d818f04a60ae400882530572486216bc2d708ee1acca2e453786f2547a298c1e105a10c36030830c8a2f17b480f97388a2312dc1a1450dabde4d0a27fc4cd068513f62f9948c89eb0cd474844e985f20bcc0e6912a89c71324ac744e189920dfa257c5f306c112ae3ae8aa2890b0be417981cd2bd90ff635e86bf07f9118600b934a88bf4bc461c442384a60ae437e836c883f15a41c1441d830200da202c337049d10060da826923f90fde1b184d48037006c93f43e1803631c21efc01b194d04de00d813687bb006c5a2413b803604ea1edc01b2e050f2e00d943c8793006cab443c7803640c21d2c01b10010e8600d90e0873f006c94e439d803654da1c7c01b25fd0dfe00d913886f7006c96843658036442a1b1c01b0dc10d8600d937486bf006c985435d80364b9a1acc01b20490d4600d9032868f006c319434580363fba1a1c01b084500a600d80288653061c01b430f866209ec126430da7de49d2185c5f30b850c1e22c84e8860b5dc41274225849e0ec411242978aea08cc14b42dd807e2eba16cc01b07ee0fcc8e1858109ea2e445a842d18bda0b4215fc18102990af601889e4856f0efc15042aba2a23d72154c19123950a5e305800706b60a8214ac67509a90a2e39c86530902224a10cc5ed04a1085615482ab0f6908463f4959e841f48748b641fb836e10b40c392d883e70194a1d41f189a64d3a0f7d673297245b4aa0958909365d2a0f6c75d0ec62a920f5c5dd0c9a312a0cac01b075e4b4484441798c265d241e841698626081483d4147803646ccba3874e828b0c2416988c0825708cc70d4129896e5cea08ac01b0a8e108c8be91292635044ea938250822314bc8d9410f967258a2086c4072dce1012057c46b25f1023e06e943e810b0d6c08840278cae46ba010c02d21e65b5200dc01b025202bc20f83e107b60f7401086630cc23dc42d08027011e08bc39e83d118e6021412e8cb701b6035c0a5906e810b0f6c010801b0252198c01383e107ba19842d0808f045e1cf41e881e918e6419c20081790eaa288c51089a513e20c141b08930804f0f841ee8021003604a433085a1015e10c433187a5010a11840b480270b9218b2013c0af004210c400d81290f4a02140b4866308c20f6c7b88027022a043c2d7810d04b6261a087c01b02520084095866308c20f841ee86610b420f6c7b88a150c022622086c01b025200843cb841f083a1e9404281070d821aa48ae86f10cc2043a013c021003604a43d2866308c202bc218808502d2044c09586c1020e0d6c08680268257008400d81290cc611843cb83e107ba19842d08946822b02bc0108431003604a43d2808502d2198c23083e107ba19842d089a30b5e2692086c021003604a43d2866308c202bc218808502d2044c17f810c82272c8c2d789c6821b008400d81290f4a02143308797083e1074378810d021f0cdc659410d8042006c09487a5010a0f841ee86610b42) (ReplayFast.packedGroup 6 0x3804a758dfe93630efc73c49afa2f22ada0fbc8250536002c0fb88168bb308cc2bc85d8935b416c32882dd292637fa4adc27321fd22d62b988b490ef21dcad543c983c20f248a5420b86ea1ffc10548d3834a1532282c36f006e13044694261899214120c7c26108b2063c4ad41f7900e07da4d5c04503c209dc23183dc8437086c40249a985861b3a4d3c20904ae3d32282c19f0a09180e30195e707d9269623995c2929f09844a7454383c2150a1c2c405066e03bc0f293c10709268e0298b4106fe5c8c53683f28a2b401428a49a1a3e612d24cfc241220d203612b880c8e4b07842f692bd0c361c948ee499d846e2672477c8ef254526760178bf493373d741298f4e91db08dc47649999cfa094c73a4997a9d617cc1bf81e126b20c124cad15f1c3526164c28e1e9143556c2b9823700ae57144504993931a4c824c8d2bd1052227a49fc3bf127d263e2f694a30672257a4c6c5ed003e01cc12792cd2a852626661907106a20eac9434987998641c488a945110520eac8364985a2a237e24c1c2612075240e12b857b120526060da92ec86730ce44bfc33527fd0b16027907128a20b141d247fd857a3d5a348c04f0d2113a6b709130881713a4205472f81c606dc0af87fd279d07c6026972320aa2d040f844e9833e1324b3d848f0a8a5bac9dc9129263a4c6a205c48f098613a4397897b068623a41da840b039a0bd4b51497b8a8a53124bcc2f52b6125de2be858308e200949b9931092eb0dbca9d49738ce63c3a4b8c5eb253e2de24b7c18d1bc507c68fa858903e1258e5a089568ddb1bb44b149578b06255a1a5c1e7049507e60fc834b24a5255e956868884cb09944ab42a984ca0aa24b6c22f2ba525ae9909055242201cc44f496981c6483a4b3c2690b95259621093b492c71bbc1a1495fa79617b42e58335049e008c0f281e7050a4f0417982e1076258b4393968d0c35257698290f12649256e380857b265a256c42b84192b29256e9e3932c92b3133c6cb411b846615d4ac340eb89aa03ac221811a8b5b064412c80a90fae1f54456903d0b59255e88784190551255638087d70faa22b481e96ad236116b60c895eb242e16b24a9c8f71221084601a82108677236c19d81349263098c498495184b209747b2494f8af658da4a6c25d147d252e12e88f7014d252682c95ea928f3a347b2825d1cf5251612d82b9046615d4406489191224afa4a1c569123d25062bc92c885bb103416e48bf877e22fa00dc4cb003524fe12c8035031653f249ec575245524eea1b9134927351fc2414937831a1be48fb84fb0faa1064b21493384e617749808606926315ec081492f971e5614953492da0e224ae43994f68fe312f4071923919c213b407f810118720c0c41b87f127511c2e0c39383000a1c2a3bec407297a1df2494c5730dd5244e32b85730e9523de48987d690930f5447b44018852100223dc5f310924502165c2cb08f5249e03089258ca2095411988249247248c5e68fb6924706447de492192423edc0c28f4292430644564491f90ee445248ed34d0151246e7f58036923319249cf4103820650ea48bc2411729245611b8bec922722ec46a491184ba4d4a486c90b01511dde8d38776921739847248f5c921313040db88d2920f517c3e7927681770dbc05d416f82de465a482c41317e105762ee815c920756dc99649018cae2e0a14bc657052d23fe17682eb00ea0d9247ec5690f7d233e1e988cf240123ee206903a91f35d0401b48f7919e3fca28ac51510d1239e32b88e691e31f3c3ea8b73207a17ee2fd9546852f096c14b45159fce145499248ef85c60a120fbc2330aea07da476c24114b90aa60c894a5055116a63eb80fb0b51239e2ba94328423062c10848e5aba21f3c8fb444980461122471c45914a6499a470c55d24352376034849b026a0d14ba548d984ba08cc993480dabd6203400348d78aa659da46ac64d0bba09cc21783830e1216c431548d3a64a233e3f288228e9700e412e93548dab1b54988916c86ef1abc1bb46e9aeee1d2c3748342909758b4011884a917f096445f48cd84e6194c88c48bfa35650ea345c68b225911f615c847d1ff6001a410c6fd104107d692f952103e92266561807917512246a7993ce852b0a541a1488998561d8c5fe43778dca0ddc3984881989e322c3b18c8e90ff17b430c487b9916323c3ab8c8c90ef41c43ffc87321990a0e14187fe90e33514b0746e184aa1b822a1c37b0a850456261811490971a0c425483b814220ea400c2af1001112600b844885931614164436b88420daa3a2c6c30e890cc62638330860b10841824783a5321e0a2c9c7370b2510162fb84048b9b15fc2e6486f88ea58820e4c3b1039121a604f8bba81df592c0774867ac0e52ea29bc5372341212e33c8b7490770f4c9124783ab721e0a169c30905a520ce3298a3a9047027c43745938ec6164a410c191249d11a6234928c903f19cc3408730903b0b9c17b82428f2b042c3ca8c77189a1d8c085444d952a1132272c673219d08e602282f505c608e489d84e52409203e53b8a790eae29ea400c6ef08961a32224c44902751fd6188820c8d6f42145e4413b82761252164c2c90e4e1ada17fc2ff10951f6e7b787c386de3aca3bbc0690d8e0fc4ab744cb8996279a3b8c7710eed1ec61b98cc28f5700cc01e80391b85)) (q (ReplayFast.packedGroup 6 0x244c1198657209e0a842e9844d84de42da19dcf5324523d5205cd32307a652e404f94910c8e18c431c9359156e2e3c25b93bb0f9e400c01b92a724623d5412e911901721ed2157c4591299046e05f811b1c0602fc08d8e0b017e046c6f18573017e046c19d82af2e5637fc7038e0f0906416449e42af816e456c5a089a507a215cc12081cf1bfe38241b782ae867702fc6e3811ba72639849c98e692726391ca5c859d2ce601a436383d102364c8c2468e671cba095c2b983f11cca33bc22c830117e6397c73687110aae19842e792c111cd046ea5c80b7158a4c8ca4885510c8e18c431b9359039e3974733857306de2e045c38e6d0eb61da408d40bf817e0cec7018b410bf637c4673892f1c76152c990915b002a01c471b92c923aa4efc2b485c90fae20649f48e3d089a254415b8f64925f24bc2708e3709725dd429f972b1c7924be4978dfa8bf717ec990805715412a8e37c89129543304c3e790050fae22b412e9043082e536405e49978cb224da2fdcc130f9e17ec6f789971bda59ac6f084fd1bce1c0448949978bf637bc60987cf04ba52442a884e10c8e37847f5857302fa040a2fdc97b0bf62a5c71a45fb98261f5481e87cf07a617ec703897b81461dde05b808e8bf7063422c92c90bf6157a19dd673092601a43638045067648543bb40bf954202fc4bd8de91b9a265c2f99135232a457c1bf8e2304d205b4ba08df692f725ec705972b1bc6383c8af837f0df205f425b892892f7370c6ea84590ae61d0424140bf954225ec05f4997a376484431c913492f7265c70340bf9ba2370ca4880bf1ba6130c1a3897a817f10b4270893b1b8a1fec0db87e129b202fa550d6732726124c03486c7008a33bc3bb833b8be609f419d911a952f15cc96447858f0a14ca54ac5791ce918fe32f85e70c7e4304a164633982a18cc0a342a38df20a8a523c573148d2a3e21483d5013e20ac2ed92a0951319d4b204a6d9f4e57f49424a5f88622f0a453c93d114e40d249ec2571279291637c924e8fe3195429d47b5806a038c5f592230f690f2e1e588590066016403f92f50f9205f43e88a4522590f2e3ec83cb0fe12916adf89508fe300cc3ec87cd225a500c96a87f112a128ee47386611bb11d062f985730cae294c6e584fd232a1d046e2493b8be613841bf83611b8a12dc6e980e3036e05941939194889b56ec49d44478cae15d481a88a72bd50dd61b5973a813710a402c976f1ea615d412b8657202a534c0eb809a86d717cc02688ff226a07848ca915f04f21bbc0b6836b06ea4534109890f103a16042c491f500ea20042218447089925a625b85f3232a457c505816d02fa378c4b48036946b019493c4a31aa9a3dda517c6611cd91b2e3658036945b3dec9158f7e94570aa47ae4a0b86a6282a514ce07144f5d647c14a2399e217cc07384fd232a391c3a080369423381c0f980591421288637c8e6c942308dc94146bf846e0164019955b28061afc7c4454d9422153250fc36f143b0f4412082af1bfd146e1b7851a9437517c9304a199c06557c7054a179ef23bec03288b0942b13241a14a13806e3be47b787db21c5283e32f85e7141e4de2508c5e70686197c27b937887ef0fdc1a14a0f982a18cc9bb49fd85da0ba40ea96048a3b10b432f900510d602fc28e82690e6e4d124fcc5e70cbe5014344916c876303a40cc82c326920cd44fc95390cf6079c8b183b113f9283612d8c00941707848af837f032e0c12157c23316d90146227805081cf17cc8ca82af01cd1b3e8ec86cf012d048609093412a490c2e330830a8a870d4c2a14a098b1e3dda503cf71138e3daa502c8f703e5082e661907103c2082c4774a039df2398401a89dc92a7371c70589531bc52806034958c8b1f17b4a5c858f2a8627fea4b94f6844b17b419a85cb044a47924fed1d90e0527ee15c8c4090cf13fc2f68867059e248cae549f981d2066419a934917aa0be4179967c8a2b21b428a49f7834a55aa4fac27300ca237a4d7cb412b2226ba41cc839015127ce26884d329424d9a4f8d1f52371248e16780888117028c05b861f1246051404548ef8bda330c83881e1259e0eac47749ef84b62e4a4f6c5ed203e49124f5d6df0e025daa4b6c5ed06be0d64ba8495f8bba4a023f8c13f12d917660c187f08a2b10bc28a403f807e1762476c07711d90516a51895e8237095c08d401184be0042092c12502890f2602783c8817710b405d49e9881a47c24a2c65712892696b5296f0916b103445a45538aa626924f3c4212e6911b62689474802300d4008433988da0ce20e4c3a10391108e129842285b3014c16c4869885e21a216ec65105b927961b1872c924f249c7b549e392963e0a4f0c25717e523868e1843507e62384aa7432fa5e20cba4efc38f1ef127764a58f7093b706d4abf836e93b3252c78549d580620164118928e93a719442ee825b2245274601984131629273e2678350939b1024aa780152385272e17a85a327f527262aa94e6938f09cc4e2cff3260e5c524e1c5dd23ae410c00096e9114927060f08bb4937f1ba456a49bd88d655020fbc2330ca2095c0fb8001104907de11982730ca2095c0fb49bb9c063dc41aa8f4e936f3dd432989b693730824a6e49b784e6380c7ba8f5d2402342c1049350936b0314a6b415d8c9a05724d8c9b11d111c7e38f95829367) (q (ReplayFast.packedGroup 6 0xd0c25b80391dfa3c1403288210262259c77b42af830202e214bc0f7052e03dc6f142978172197c1e18e46823711649ee81138a7a5d6a07bc0b90cbe46ec05c865f0bce03dc08994912eb6349429e811b052e14f405c85e70cbe50147bb8f871ab63e04b398be7085a07cc0328481093a125c3e788b10cb621ac01b8343096e564428c873710ea09a488c88bf1ea60b247b0411b8bce046c703411381ee02e40c0865f0bce5d6c692853d02260a5e22c92c9277e06342b484ef0fa9044ebad853d0146179c7c0837f03e6019425b87cf116204c428e803704d206d443a85cb2112044a08dc5112ee903de05c811b03025d6c29e8d252012179c32f940501ee036c1a18e0708b238246688e0f164a00dc32d84d113e637fc12082330af22ef49168bca81ef02e4bad853d1a4a40242f3865f280a02dc06e8e6508b2398c7338e6d19de59cc5f384b9164a127424b849f006e196c64e8c6f15964b842e29591060e326407b86b31889046e05c975b017214f40c0865f0bce402408d80db068612dc15782968237197c2f3811b055f1034950411b909e046c7324297909e2214703845909061aa427341138366044a0c0c65f292102e60c08f710172060477c4287816e057e2a594e481c310441ff40b9817200bc070818100b201dc05b8071095e3dac7b69191085210443e487c7061643bc8028f75127a02f4a6c8f4e81c3060477c818101c23dbc05c80a3005e060403b80b7157200dc27090991eda02943ea903d2f0a3dd4330855701ba10ea070c1811ede02e40c08e6101c25cac0af8f75272e45447ae8d0b079a1ccc50640e1817206042a880e102bf25d43ee87f7016e1f0c01b80e30982057c1bf826784ce05f4193940081c302dc4fe8d5101c106060c08f01050e060405c803300ee02dc0388413052e18447c142979ef658cc2fe428783023c040c080b9050e39a47c48077157200dc20991d509c22842143c2870c22289a143c551082635a46b680e10d7e00da038d32100e248442ce8b41091e152c219835f020e18dc31885392dd60b3c474868d02b212b435384b2837b09744cb4181aeb202e205fc40f085200cc02c936504c2113c37983e910ae213c42c88ad200a1f3405e9403050e56d205cc0bf1c0602e405f8e0a81c328549b285f10add02e605f80b901c20604b068deb095e2a5c715418181c200e41e980bf0172521412e960d1bd638b44588df909c20a5c71540e1817e02e40708181037a37ac01e86570ae612bc71584590906213c42a8a5320061fac81e85d9130906f605f8de3030202fc0de803d081a0c2c1bd837f1c0e12dc22c9267109e215480187eb207a077427686f90e0217646fe41dd830600da0dec4af030302fc05c8e05017e378c05f81811c1210342f98e0708b2499c4278855254240f433088cb1c1d060607080bf09c20dfc0308429016e38240e789690ae6287a070c0bf01721eac6e78dc301c212bc6e88459037903866e980e1030237420dec40d24ce215c3a088ad1b920f44120893d1475060622c8dd30be61034933884f10aa4a8481e866111963762070ccc5198e1544206857307d613844278dc52006216c071893b1b7e22541e8859702fa06043df8b851b9502fe05f8f71017202fc157844d013e3dac7b68ef91a96353c84c83d500c2019401a891d23ee1f5c3e787d30faa22b4802903d201609a4137826b0ab6142c8dd96d90c8e3dd449b84fb127a114c22d84190bbe178444781dd0f6a200c3dc80e10379156e7b78457af0a5cac7ba444d816e01942f984e106c2284a157c0bf29f63982072d43f01b6398205fc0b9017e039477d960d1e01039605f80b901ca3dec15784af152e3dda157cc1307a6285c7bc803709c23ddc14bc18d052d0396b0681f30f9e1f543ec903d01ca3e2425786951f05039680293291ad6359c1e9861f06de13847c1818d08b24b24072855f2a8e1b642ad86990bc90a5e22c92c9097223c205fc0b929f6391c73480bf1cca398c2b98657081a120c47188571cbe22b451183d11cba31fc49e8a2e83b71b4425a40bf817e30a472340bf985239a401e85f309c20d847318e6706de02fc994411b881a499a05fc7dd10a2333205cc0bf023602e422681db1c4a37a47098e2104c647dc3eb88ad1c2638941e88241127a239c3308e2883b7113405c811b017e076c6f88e19128238da0edc11b089a02e405f857303b637946f6826318261f5c456922b1be619846f283d10482239a0edc573055e098c86e93710fae202c40c88ad26de115422e8ce319ca0f4411982411ffa296c489865724420a5c47381db08620a842f095650eea2efa157c2af1c29113605c897b023502e608d80bf01723dc4a5c85972242115c12e909901561f5c45688190f7a3be47b697671e9e2514119865729660a842e9844d0c15115ea5c80b704ba4c8ca48863126b2284a05cc0bf023602e422b8f011f0603142e7d76921b9115e99194b9292218c49ac8f01171e4eec3e790031f124a9c01b40b9817e046cb3984812972187c2b993230172173c77a8d191a3a3bfc77e8c13129a244c11988d90cae10b425c845108ae1f3c37c86f709be413c0ed886b111e1464137932a8b9f52442a886470c624d6477a893126e205f419dc7cf12363bfa05cd3230ae652e42cb80b90676098c9b887d7115a206440587bd052e) (ReplayFast.packedGroup 6 0x39405c81731ed646eca4880b91a4a179c07280b700ca3dbc14b822104fa0d0a14bc30b0d9505ce8dd94911a4a02dc0b98f7703e61f3c0328f7f1ef235fcb358f5f044200da0b9c5e7081a0a5a07bc0e501ee05cc1558da31b3a553466f42ab866605ce07280f7055a0acc05c804302a6178c08c844f02fa353492893bb0f9e40142b982aa81ef05cc07b8f711ed603940e9d54d1c0503de0b98f7102e63dac8dd817301ca524412e865701ee3db4604865704ba01842148f5d1ede0644132891d0152143c3eb87cf115a216caf585af080503de07280b702e602e407b87db03a505ce0b9833381ca02e41ff8447066638bc02c8a6d046e0f2a223c0e50847103451a8a1887ff5834157d7591c0905ce05c80e5292205cc7bd817323760aba161cf7715463dfa157c0b7055e03dc12e943b0fae22b42b98f7707fe3d7a157cc130f9e3ddc01b966b1ef105ce01c842900c258340b9967927764b643e7885b2376103454794490a263e220b9d1bb2c1a01842148039016e03dc7c4948906de4b6207bc153008603a4157819901ee0b0c0b994050d9d0fa60cc957113510f0e2088e028667104c717430b86523db2155c0b72d76345a0e9c0b926521f743e8937105563d3a0b9c3330c8605ca0d3c1a710de074c38b412182fa113c92840eb83c209447f8840081cb039432f91bb01ca197c07580b91ede3984bb182c1078600dc70190df0fba201cab3853105a215a47a7899b03ae00c490540e581d602e405b80e508460124baa837b227a3dc47018f6d00b25d8c7ae83e914163dac7a78411088d039607580b708460c2c22d87db1ee23dbc7ae8037041203947dc8f6d1fd6221422b40e5898210b407580b9009211d40d2855101ca14247018657046e016486f94d30fba282c13487f72266048222dc2c101711136bb38bce884703ac73042afaae2564c252843281d703acbae82ae8597528430b42af81d60abc16584232eb21ff21f4c54b07d1108e2a180b885975d5470580b701720dec2a5804905960fa624791bb080e484400f8637039a14e2165c0b9227a5d542a1830b145237fc7008e050e02195c2068982855f0abc73480eb059612bc6e393232376191c3308e651cc639b472e86f904ae23ea165c0eb059612bc6e383e9036225f48dd86610e660f347368e5f0f820efc59b41cda83204dc0e643e9855602e2165ce69016e02e427080eb19de371c6788e6505960cec7318e5f0cae1034af48e5d2376041c267854b225203a4ae4815307d10ffe32b95ea87d30b341ae42cb899e152cae4848f2cfe484429981550b3a1d1a075c0b90596197c07582c111a60c1e2f397630cbe4de41fb8d251ddd03ae0758307059703ac16580b92eb2282c3fe430baec602e2165c0eb055f5d6473442958f9655720eac3d323f503de0cc9349084241ac36e81d52b160be409c82cb08d245ca075c0b9016e03dc2f3865f01d65d8c1e182af0582073c704836f1a4a380470383cd1c1e1bf41df829516f50abe32f85e7142a234a075c0f71b8e197c2f380b9016e3494a488e671cda03ac1e68e5f077e0d0c13e81cf12fa06c41b78ada84fb134c13e40eb9cce197ca488e6509725d6c29e80b704420dbc28e888501d605f418584ea81d7197ca4881530086179c075427d8cbe40ac85a937881d74de438a80eb068508860a980431a4a179c32f940501d206641a192b92692279cac8855d205503de05c80b701ee09f4a7d8e0b1c120abc0e78220855f3824a6d91512e56382c7038e010e021ccc1e68e0f0a7e0efc32c94d518c509f607b8dc7017202dc0a98e6919e2399c73284b907d2073c01b836f055e039c4be81b10f822b84399866108f609f413c8feb14961432157ce690172054c72e857b07fe39b433082ae87ff095c2bd80430df219649158bf30a7640ec454844f02fa202436b43e9817202dc19d972b0763397c1048e690f821ccc1e68e6d077e300219dc15303320b2c1d842af87a22402155c0e72a3619bc3d940f7816e02e427081cf01ee415c06d8e0b1c1208861b785731416287207bc0b909c252443308dc7016e073c2a884750086054ca2d9093281a047c1e68461218a39a401b8e671cda397c0db86fb279102e605c975d04420cec07b8ef9044203dc05c85e70cbe50141578e6106863dbc7b68d251eea0aac01b85ff02990aae6a689f31e9e108c155422181725d7407b8ef90172197c110949101ee426401a80b90cbe5d6c29e8f6f1eda12e4927830b8de64de2110c0f70172402411080db1c05088673080f781725d741108eff044203dc01980590172179c32f9405016e34941a1830b039e25d41b787dd0fbe21443e5841323fe2df2185c0770826346c78289f30615088607b8221067702e4051830780ee099e05b80dd2011088618382af01ee02e401b80e306765d6c29e8221082657ca110c5e70686038c7c0826704410cee01b8e67015a0882183c2af01ee02e42f3834300b2197ca028d250c5a01dc6ad83071f0d0c2e32d899e860f27cc32d8413133d03de07b975d01710a5e950884f0b8e40aa07bc0f7052e0abc6f183070fe60cec9dd430781725d6c29e8d250072179c32f9405068612dc1838efd1dfe346c77d8f05085a07cc032967317ce20843eb87cf09021274ac88ef7103221ac28c865b0e4e1cdc2c9829d04d221d2183c0b90bce)))) (q (q (ReplayFast.packedGroup 6 0x58c23c8efd006a019405587d7115a356c6af972b1f0e45b4aa081250ad2119c23b8f8322e619641a1860b09a656448cd89f10ac23d847a98335040504a605c812927b9099eaa0847722da11e4b3994b907e2125c46e88c30865085601b842d06de3fac87487cf277e378a0e9c1d3017105566f181552e424f720f8cde31c1e00d452241d38df204a4927414d817205340be9581029a05f405c972b08f202dc73381a71cda5c64732839703a603746e39009086e39a411b86f90be613f48b58e5d048215d45308187a192296a0a6c0b92e5611e4133953d197a119c23b81f1006e061c13e84bd029a35946b18f8d22e60d0c26a8295042a3e2214ac5f90df219643f7820904ae3d8c5bb8f54829b02e423c953d03e2061c01b972b052a383c0a68f04852b02e423c81f1006e54f40c3827d06de0a544428cbd08ce113c4658297042a05347804297842a382a14ad005200648e486f8de284fb3e0477e814d1c0d07c605c8cbd08ee119c82a953d2e5611e414a81f11aca358c7c6917312ae0d0c7c484b709a61be432c89f10fde095c7aa41f1817211e4b95953d197a119c23b829520aa07c46bc8f051afa45cc4ab83431f22134c4f88f5b22a20a5a0f8c0b908f25caca9e8cbd08ce11dc14a94fb03e256040ce82ab0bce09f494b42ab879a03143998f6528ca1bf460041559c163354668815483e302e423c972b2a7a32f42338477052a41542b480b70bf25e1444588ad0556067491586592bd6269c6a381f106e90aaeac080b8852f25147b44295817241547c38d5f1ab63bf48b9895706863e0c26989f10e5a3d4c8a88f61079a0b5c8cd83bf13f5099e05c972b08f2399c7238e6d085a099c01b836f01c622543fd90030fc2221486f8dc722da55048ef844f1cca232c29f88651cd21204b398a0e84cf02e4b958e6d19de33c473380b72e3239940e980dd201239a4bc2973b1116134426988ad13e2083e49e8e5c83a739947368cef22da55044fc8569089e39a45f98257076213f472e41a788f2058c0564187809a1a3c06d905b2dda1a4c1074163a3be023a0aac5e70d1104960238a0f242a27e2073c18708261482072c107086502e607280a3016e02e40af80e50172039c05180b701ba40247b880e501ce02e405b80a301ba380ca1f8f6d005a01647b781fb006e039407380b9016e028c06e8e03287e40247b6866b00ca3dd47e9905d235e1f5c68584fd115a5d9491540e78172039407380b7014603748048e0b007207cc14a87d281ef417ca4a40e7aeb202e405b80e501460374335943f1c0e2a8c70740b981ce4c8cb39848d01ee049405c8155292208547b841558cbe3dc205cc12501ee039c05c80b725ba0cec7b88d25034d049607b80e701724c8c072812502aa3dbc01b89071eb9055607380b9016e039407b932317ce59cc09287db091a2d040aa8f6d1ede00dc12e842d0e15049603480e90e06075c46c88db1e9d03de072803901ce02e409280f703a6058c35087cf2ce612349918215291200dc7f58f88842b197c2f383f726f1074e01c9673091a2d045f393232922055432f8f6512a2587c01b8a1b1f11058e99180371f023e0c0f984c106de5d6c3e7853d0a3905562a896a90e2e21ba092c0e70172039407b968100d2054c07492dd0e06075c09281551a4a59e41b388db1ead055607280e7017207cc3eb881902a65a04092822f264601940aa8f8d056e3d8a0aac0e501ce02e4b4080f702a604940aa81f30faa40f496e8163034f09f49704163acf23d94b318f9082ab5cac0a99681024a4b741178f871ec207cc03286b4824b03a402183e881ef039ca5c85972ce6120405c9681045e054c99180e504ba304c3eb87cf115a20643de886b01ee195c2b9904312260a844a685d3082e10643b7844f0d9212d429e85570a363e3207bc70507e22d04a5c8be700d25a040a9804306ca03dc3188431024903de12e8c130fae01a40218365103203dcb40822f02aa155c32b891305421bcc383415598261f5c3de881904ba52e42cb86570ae6244c150829b0ba6466c31e412581d20d0cac88155059a08fa07bc0b72ce61234b408b4129722f9c0a98043264611d4a4892dd0aa25aa4562945b0c7218dc0e781a7212647a419083cd04ba4adc08f952b0f4e50ec0be80df096e0edc3e78327200603ae0b1803681cf03dc32f81251ee2039407381d31ed5039e072812501ee197c7b88661016e02e410a8f6b02a6099c12e82970a963094155830b01521f5c3e788ad1eea4014805826904ba02e491592132eca176c07380ea855702e407280f70cbe04947b88661016e0854133837b052f09747b58f7505560a5c7b742ab816e3dbc19d84b90a7e28aa133c12501ee197c33080b7017208547b64005830e01840fd80050619049607b812501ca197c05c8267055e3dea133c65f1ef602dc32f86610586085610a8220824b03dc09280e50cbe108a092c0f701ca049405c42158a9611d496e93030f1e57fc84186a311d21522092c64702a610340218061085200e41e980f5013e099c29e84311472489c0f987cf0fa6401442d821510a6402c99483fd28924f8413581250902113c53f84b121f6047a133c15303e61f3c3e9885b10a6512493793e08443054c02184750aa257fca7c90930892047a0b9c4cb205503de07b80e502e6028c133417381ee) (ReplayFast.packedGroup 6 0x123c2468f8b157200dc15581311f1d0aae6ba8d711a4a25c44ab8f9326b22adc1f78f85096e113ca30413180c2523c0e9810d091e3e2c55c8037085a52f42ba8b9b04c61f5c15688df115a3d9c134833504a2176c9104061826209f451a806084fb00147be41d381723dca0c5d0711e9d04c6157806180c238140028e0d014602dc1088ff31c061f740b187d1277e381a030c13122da02e40308f7d22da02e47b980b703e61f4c429961d23d63e3c0ef8f5880c304c48b6803501ea028c0308a030422252c7bd4061826245b405c80b7031601840ef81d280c30184924892683a708447a7418b817202dcb9681df1ea104c616b8569000a074c0988f7300ca582a098c569000a074c13e8131042200d407a80a31eda15447f980650fba1f440558ca103160a46b448f5c84fb4b249df926b1ee504c60e980050ad200d409892c904df27747b941318ad2074c09880f50146280c108c06502e904c60028f731ae635bc7c28f8f00ca07cc2a8894d02621f5c3e7844f08aa117415b826f115a20fc8028f8b26520dbc0db81b50992320488e85030de63d9c0be87af0c120a442ef85e1065e0da20e9c005006a55048ef86b103a608444f18f84842301842148035031a4efc96c87d70f9e1f4c3ea81b5115a4014801903d201609a47f9818d2a82119c002806107aa00d404f8d711aea3e3c032972f22f209f438080371ece0aac19a916324a9074e227800500c215a4945830b277e1f3c802900b04d23fcc6ba8f590422074c7b3430b9f0a24947a942d78ad20b5c7b592c91eee00147be8273070607cc7bd87cf13be400c95382c3006e3dfc2718653127e3d7a16bc0051efa35546ab82d71ef20e0c7bd835f0da90b5e8ef8f77277e1f4c3f487cf200a0634aa0844f000a3df401a80f5016e3fac01b838320523dec004928b028a04047a882b91ebd0b4e05b8162858b154c33242c38cc6524215bc44f260622e437983e52922191c3a542b3971e4fc401b42af885e27d2156c7d30fd21f5c405823504be0042155c6710d020cf44254297a0ba1f4c3f487d71016097411880118572004214ac3d3104509f60718ce122de1ee2044d1bb020e074c044427980a65ca2135c46507c1099ea4884c308e247341f793030d5609964518342802300442798006811317b41678867011211dc1f742158ca624fa107c18d1119080e9e585ed08ce074c101925526221efc0f389fe840717b423b8715080a0e140f28c1d05a907c629f872e83a717b4aa180ef0b7507365bb89f0837746e40298b772e4d069e6c3840d0ba105562bc825f08f905368be8b8482531f640f941258ad2026e02782c500d6261a03ac07501364672089d73b00a617ccb57919506d61bbc5a091c3088627c204dd00d03ce486a046c5f3283e436c88d40758be6470c00c824a800b02e405b800500ea028ca4a84792e56152c0b1905f01ba46ec8b6975b2a82041c2b4844f08ce11dc04681a7090a45cc04d8f7b1df63dfc0de8f76813700dc05c809f07aa018404d8f831e02031425e93bf123a1f3c0da973b0f6a10042958534813701841ea8037013e026c25e806501521f5c3e788ad080248ac31d87b51e09026e03083d50172027c77e89112e7601943e784b7080218ec3da4075800a02e405b949508f25cac2a591bb020e026c06e8071009a32f482a835f08ce11dc046848522e649542b081cd00ea092a04dc0b9000a46ec083854b2eb65cac04d80b722da5504baa844f08ce11dc0468485034e39a473680370df212f4276888b06be22b48fa820e8137001405c80b7292a11e42a591bb2eb6041c08980dd00e254f465e8f7706be3e0c6af8e0708ce11dc5c591730822026a089d75523be399203ac53504f2124409a8075104d0236267912906b9001605c80b708f25cac0a680a3000a069c046818d1dfe10b4032811301ba378c46f8269046e44d41208a5482273c1477f916d2a8204942b4844f17e63c02046c14d014602e423c8005016e058c1cb81a700ca023406e8e07201210dc7c186471462413419a84fd04d25674470408d816e02e40a680a302c6357cb958f8708f200141cb817d034e4d248b69541024a119c23b8f8322e619641a1833509fa56441018f52800b053405180b92e5611e405b8163000a3bfc7c68f81006a019405287d7115a02348b695410ad2113c915812902263e22046c0a3016e037480484351f1214f40e94005829a02e423c81bb011a085404680b908f2053401b81bb04ce001450b408d837612e40a6842d016e02e4051972b08f209f406e9009086e10d4323853d011a05547c88f0100ca4f7446f91af089e09a4a3291c3066a5672046c1f104ca016401690e9014a493c3eb87cf0fa61be440c90050f963c146bb8d7b046e02f4032807b054209ac0a196d3011a210a13ec1bb01720534b95847922da55040928569089e119c23b84b904fa3e44a308f0084fb09f4782806517e509f625c93bf27ba14f429f84331af235f4323895522e63da41a1833509fa56447ad8203ad7a458a0ddc0b701720534051816308f235746ac8d5f1dfa356c01a806501561f5c3e787d3101640147f587cb006e080c06e8e07201210dc21a80592a763e0c8138647037609ac11b8a31235e5cec03d89cd13460b4c269859d1ea609043f692550aea001c9c08a588407053405b80b90146)) (q (ReplayFast.packedGroup 6 0x19c1f180b903163d44b96827c83174c8cb4094b909ba2804bb68fe882eb0e3c1618220824303a403383e30172084454e8f5882330464090811e81d3029403383e3017202dc073c0450bda08a448f9071198616142bf8873050a0bdc40083428177152c27f82ae814b019405d80a500ce05d4a1d87cf200a40a4992805720f208bc3848f7b20f208bc38483e301724c8c500836f1f1102ee03280a500ce0f8c05c80bb1f1e3d6460987cf0fa6214cb0e8f7d2646039c5008f8b2a3600dca2f8f668177019c1f180b903d23ec4119806707c602e4052815300863e3ca74894d1ffa1f5c3e787d3089e002c405900510a6001c15a811f01d202ec7c5932323d609f2052c06707c602e40308f03085e019c05294b90b2e01841398f01182622f44af414587c602e40a240a580ce0f8c05c80611e0600e4030821112963c72033c06722da15a423c821507060aca033c0611df2062c83c806700ae007c0a98215000a02dc81487e3117602942a595c9184a23547b89473086613fc3238107056e095412c824b044a3e52125c5ed049e11bc12542b7a0521f8c40c8273104a0a741198f4f1eea52849fe8d0a814b02947b7418b831608bc3848215800a08547b9422590ee25b2052c50b014a0acc23c818b9ee211e40a98043000a02dc15b8f4f044a062a15bc47903a609cc032892729d25a0469287d7045e3dd440c865305350ace00280611df23c0478196cf055b5cb477a426f8aa207ea112c2290ffe1182052c0a50055039eb409589297102960028061014a3be4781841f22d90296021847903a623dc384838326e208bc2b491151e9d022e95282d080570ab4015802d01ce187c05b92010fba1f4413782b705ae022c23c80e9225a0294a74825902fa08941598f948117039c01582ad04de0adc16b92010fba1f4401680610616022c2a89689288a3c32045c08b01490c2e073802b055a09bc15b82d7014602dc94581630c3e018405b8b0d1726348c690898f0dc10b5e03082d71dda4a2c5868ee885af48043ee87d1016e11e416b855103f63cf412c8b9285af00b430f80a529d2248443b8f3a856f01640168b0700c20adc7a284791de10ade90087dd0fa201640168b0701460b5c23c8da51b4644b415b8b0885af48043ee87d100b200b458380611e2e34b4695912d29d225440dd89d8856f259419c42b3809e08a683881e110e600a4114828484df039c015826f24010ab6073802b160a0ab2157cc250d190ab64bd802b005a5b14156847903e63db2156c0611df90a4625c877e80573824148802b0072039c05180b71c16023c6928e071c1e12e429f9463104223342f680371c0252346ff42aba9ee1022148c0e7140a00ae113829101ce01846f4894b070600ac90f429181ce01841138df11bd20184945972d1bc9089e23c8e0281cf00140738f85041e001410a81451ee63e2c2a8819b044e21bc395829113b63d2c12e868a8523437c137c7dd0fa207ca113c42d0336089c7a089db00b22a42113c42d036e43a40c28f6683f71cac437414580c23c0a073c215041e001403080e71e463c640a297591e490516030802d28c63bcc05b81451e2209646bf8d251e4d039e1078005042a039c0e995631f1d039e10a81d301ce00dc692820f03f600b400280b7044e013c25c8f930a7e20847b381992b2655c4252884d0869089ea478f5883f700147c540e7841e0014016805903f608540738fd0842b001403084791e05083e0028e0c82ab4c8400a9211091e2d0433f81312c6251dc84692c280c300140304131a62a101a00ec01d0811043e69285571341025e0f780dc810b26fc03c8bde80c30214030810f012d0406a5e8b41021a014c13c848d238619c43408b77262e26bc182409781ea028c05b8065055e254c06e8dff251650fc21a94951c06381c29e93db1c1101860308b41010a043c99196732972123433f80972922154432381011eaa09cc0aa41018202025ca488647026202120aac597085e018401a815526b2176c2b1931b0c5605f492088b282ab00dc07182b282630184a5c85972ce610bc07a827303e61f5c45d862b0bb64d64113410180c2025c2a8932303de021408780f5016e3d3c1378d25248e01947ba82150522284a04bc06103de52e408780b7012e3d3c137892b0315025e03094b90b2e59cc2409323010a043c04b8f531eaa12e49148f571a4a3d6c32987390a7e09cc4494097808a018403494bd0052037c022806100d202141fc8035016e0194139865103e61f5c3e988190fd20a6c1178097027e040450489e2820300d40c69270810b043c030803501ea3d64a5e813103a60f4c0aa932300d201147c5806503e622c43eb87cf0fa600dc45688190fd200a406f82ab1f0a06348ea8459259248a425c97750abe172410781010b8214fc36c808505410aaeb39848d008a52e4a5e8d751ae215449ac85db0ac65a8c98d90431fd20b8c0d092a31f1d05560878f590262074c05180b71c1a104c8ea808f1f0904c60308d751ae2043413c848f091a19c434081ef1f16383455c89af006d043e0308131021e5cb40f78e0c821f04c4030810f26465cb4706410f855607a4bb3826f00ca08cc0f9815525925cb47fe87cf1ece3e147c5800b200a52442a8810f017509be01a826e855704c403080b72e5a163c7064131855e523c03081d3021a) (q (ReplayFast.packedGroup 6 0x398413982111cce0dbcb8f80c0842300ac00e81c7871e3992077d2a92d26547a05cc0ef016e071c025821101720924a75935f11dd09f633c86830ce21a041cf4249a0b6036c00e8e0704924a2c00e89d11ed9092605c801d1f0902e631180b88423001410881c7009602dc13e82ab239a4edc0a5c1e1055e27040a587f9049257ec8d042af8d0217d492242ab803a3e0a13ec1c7003a53ac7c1422996822692108d4fb038f071c101c02b1cd1071e0e381f7803a00ac73241dd80d211d40a99079042259a20e3c005016e17b48378cc327960eac49687ff050a173417b82e30e4a16148e2835081df03bc0158e5c81df03bca9e8145803a3d4a077c0b91eb203bc7a789d11bfd03be03b80db27263d444d68f4e81db271c70f4097aab63f42041c4cd0dce0d0a033c40d028a361a00ec01d0bf2001404b81dd00ce01348e1810d092e10cc332864709320fcc2b4808301da17741398237240202943ee87e30e6e43bc40c9639220a0a7a076c09703ba019c02691c3000a043424b8433020e25ac23b84791682007404181c71bc6382413981f72e8237fc01b80ed22bd019e0ee801d0106071c00284d704063344701857301de38240338037097a09f2077ce0307a617742fc842f012e027c25c855f057a03bc4278353055d080e041801d03ba17e40e38097040626ec13981eb13de165c7ae92112ec656a47b788f91df1080ebac801c83bb080c00e81c703ba3814bac8f6a8407020c00e8097009a02dc0e388ff2386119c0ee8e051aae0d544f78f51039a3d7a0eec083138e00720cbd4bd017b17b4aa1898d292e0aaa00ec083038e001404b80b703ba012c1018e0b2516380c05e87df10be1ea44968229003a381205ec1c7012e4a2c70180bd1c12457c0258083000a02dc992836f2b52065c47740bd810609cc21781c7066602f47f9805726423812199c083038e001405b87df10be1ea419c4203810648043f1881903ba09cc0028097016e27443288b93046e0a7c062928b1a4a3dd40ba8d0a83bb020c13981c7012e07746ff8d411a863d5c90089d10fbe3d3c42f804d08f20fcc8e18467296a3bd494f8f511246258c47c8f5483bb020c0e38241066607741188005012e02dc4e886511726094c0628d250a1607d40f88d7d1ed23dd4bb1804d0406470a0f8c7390a7e2f7c5318431178d077625c8083038e001404b8e0b0ca208cc19b82531c025d8c16891511bc6383c01b81dd03e10cde2858b950cc6383c0fa873917310cce04181c7000a025c05b83371c16382466a8cd10666380c16e83399326381219bc083000a025c05b83371f1235944e88b931ede094c02684792386080c7b14337810600c458a89d5027e08c40e38005012e02dc2a58433184a191c08394d7018a0ccc4e883c313263daa199c04d24c90af6217809f13764cbc4678dfe85673d6c1aa8e0e855f120c6f1427d87a609cc217809f0c9a233c42495f11c12593c70240ef9c16573c7004083838e0014706808303a603bcbac8f8e81df001404b80ef1eb2071c706804b0106074c02c80b7046e104c15740ef800a020c0e981c7057a3832041c005012e01348e1847707e635c4041827d12d652f40868497086603bc0808f5881df35c46ba809709ae07a44518ab72b02093c8178305066e4722041c005038e383411b84791e0600bc04b804d238611dc2338d711aea46443e487c7200a402c1349179215a3d6404180ef1ecd071ea7d809682630f4c1ea8f6a812f00140158e6b0566071c1e981310666025c015809f085e17743248e6304e64c8ca5c8e670b2e12e441642b38262025c002802b03de398a0e3c02b1cc104c6002802b1cd6271c1994067899e152c2478aaf026214cc0e3806684cb099482c9044812f0acc04b802b06725d6473043398056371a159c097056600140158e991baa27447424097856600ac04b8e68866700ac1598e68812f025c197c02b061b00147354097816e057c0158dc7061a001405b81eb0b2e273404b8434861b0c2c25c802b061a373c67c8cfb06aa21a473988a504f22ddcb6f8e7a861b00aca15830b0972027c21e87dd20510ad644288a52c7613cc46542b3800a0ad4159830b8056399a159c54b056602dc8dd815f020e4c8c2f6835f06b2121436a830b0056398a185c02b21524c7a16bc92322d90ade0158e891b9a1ce405242b5856e0acc26b802b016e33bc6788273056a263c01b82d1112239b2168c66305a10ad601582b705660ad40158e5f0972142c21784d70eaa194c39c83bf079a1e0447a88f3110e4014435886d24020a4428c88331b8e06d41b784812ce6598c731817d072e0feca9c925f18a90b462f69504856f00ac29f82b59a4a39b2078c6630bda41c4661887f10e6315c390870d234203e40788228856700ac73542af92861972156cdc7296a398a091c12329690a1e45a971484cb15ccb1c424b88b2057210ad17906961a320bad76302ab457c025820a828b0f9c42e40e987de12d43528264814b016413994be80cf1a04033815480e702a47ff93e480cf4c840398b41091e152cb2e8533076a1d34b1892e5222d018678c82671e4100ae030802b01460a1a030c061014a05140334061814a03a403082ac82435a7408e40a5814a019c1f180b90242054c021855108ea0b0c0ba96692d0252e4108c6731fd1048609080e9014a) (ReplayFast.packedGroup 6 0x2dc66e840b01d9027e02c8545098644a4baa813119b238440d4814c80c301642618545227a001400e80b7013e54f4baa80611b4e389c205802f01c23f1a04fc0b92eb2001402c97551c19016601d80051f16016401d80b9085e1774326953d0aa2027c7b181a929d655ac70b8e2304ae051204fd53d00763dbc05c825b012f02e4139842f0bba410c452886d12be22bc40d864d138616f414d4059807602e404f8f6313de02e401d8059000a54f404b409f807600147c594eb035200ec05c85dd0c9a48040f583550fba165c6c88d8f21de2144a9e85511f3e2e1401988fd0c0500ee04f80590172556c05f803b08f200747b640bf807602fc04f81a5017204ac12484b7119e0d5423c915f1e9d04ae01d80bf013e066c4ba87df0f96154423a81a508f2012402c8005025604d47d18231006201ec09f8bf92cc24ada09ac09f02635d6405c412b817e568401d40bf813e02e402c955b013e01dc01d80b9017e193423c81f7056e235c17a40bf800a00ac23c8e86813f00ec23c803b01720014015809f03ee066c05f8dcd1bae37141e98908817f00ac18681f70076276c05c8273264a1f8c45d973d0b2e52e40d0409f807602e400e809f017e04ac7109393138e3f02095c03b034a55ac70140bf800a00747e789f71c4d027e002801d017e027ca7d8e38813f027c05f80b900760dbc05b850b039e00142fc81a52ad615cc8af812b07a209045b640bf80764d7c13980b9003a0cec1438f76813f00ec00e819b29b6036c703403b826a00eca9e80bf013e00ec0988135017217e41148a06817f0ce404fc03b026a04c4114809f0aaa098437989c92e3602e40db864d03a602fc19782850b41074e01d809f0aaa04d40989365089e02e40ae864d04c21bcc4e4832f04b64edc0258f96836f04d401d809f0aaa04c413086f326ca113cb8d819f01720014bac865712062652098c13529f600dc2168131026a00ec26081d3036e54f405c85f9041e177470182bd07a653ac1998e00841f083c0e9c131098206dc09a803b2a7a02e42fc953b057e1f940e9827d1eba53ac4dd427d852a02e20e9d53d01725d640e9409f817209f42ee833d07a600ec09a842d0bf2027c326827305661ce48f080a5116643bc41793051372130401b971b13650ace05c827d0bba0cf41e9803b026a04c421682b31ed20d2c1b78332869709f405c864d0076154419e81352e3608a470780bf1efd0ace05c94eb035255ac159427d84fa0cf401d81350262142c05c8005016e35d47c98d711eb2095c2a8834b03522fe45c294fb22a200642fa8e0d039e0dbc967823116d50d2e05c80050cb2095c7b383bf129e0ae437d88ab120620f4227836d26ca107213ec03b026a012ca7583cd04fa4edc1b7427d817200147c9803b026a53ac7b383bf04b6457c01d81350a1602dc13e433d869600ec09a80b90bf254f419c8f4f29d626dcab5971b02fa0cf21a5c03b026a54f419c81e9026a02e42fc834b2ad626ea1a5c135007654f40be81a9033e0cf609a8131017217e413989b7272600dca788f6a867300ec09a953d03a5051605c857b07a6027c9b6844f0c0a4164996403b826a04c405c801d0672051401d82f7067a0cec7038f7701b627a48298f6c867b0d5405c433985ee04d40988339133a02e400e833b12b63dda19cc1350672007409a94fb1c0d0cee9c98e068673012c05c801d0826104419b8b411ab63db44f79723039a3d8219bc01d1eed0cce01b841d24ad0cbe05c86070a2a229209ac135065e068613980b900562714731413583ee02dca1f80dd2ce60cbc0d0813511b607dc05b8163065e06841b780b90bf200ac501895d1cb9068605b81f7287e0374b39848d2972165ca4881071682154400293590ac64c6c7f481a1099202dc06e81070c8e10b405c85f922f217dc23985530a021bcc8e786af284a39bc49980b8856f02e4002802b1d0e177415b42f5817200ac6e689ef1cf10abe2cc862685571dd463d42039cc2493473141318056391c0988203017254f4bac8ef88263001478182030172378ca9e93932e3604c4282428580964eda13ec19f039e2dba101c01d1df9030621085e90bd6183c86540bd8866041c69280db071e17b41a880b529a209f450a84c50032084405e9543248a525c5c282850ce60bd41718159092a4f3205cc0c1055e02dc05c82ab2a7a0ccc10183371c0600c430f9613032e3daa19bc0b701720aac30f83330406274416e81971c090aae15780c12a7a00141998203017238347b9838f0bda00c41188f8b085a285415542af818253ec157801d1c0d0ccea7d80c0855f0abc17bc01d000a3e12157c0b90406187c05b801d0062584c0cb8f76840700747c180c104064e4c70580b9046252443238005136a3e3a155c36f1209080e10182ab000a3e3c06082731c16036cab59755295e415c0be8f89006e53c478042ab840600140608fd91c5e09cc06d956b2eaa52bc82b817d1fae3d1c9fa8f1c84070304a9e800504063f144e88fd88493069484e420384065a5c05c4203800a3e3a060c0c10405084617c82e702b23092060c211065e030400e802b1cca397c7338249058639b2124c0b904a609cc00e802b1cca10bc1df86530bda53bc9f9836f26b2398a060c005005639ac002801d005602dc73281630182398c2c7808e818300740158e6509c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4fa0a5c64d0096177408a82570af65d8c90181b6809700ac157953d0566067c0d4811529f617e430f804b02950ace15780b500960452157c6490bba00aca9e829f02f2095c891429fa9f6068214ad30d02550a4e02f865c81ef1ab44f24087886e03dc06e80870e060fda143c1830dd50a1632f937884fb1a1ca3d4275925a26342044273a662183494b40fd97e603f429d426b942a13242f682c522f109862b990450cae252212dd5f527750206379803a800b00140404249800a599211cc005180d08a60028d06841f0014720420b800a3b82100c00504e906fe00281be83fb001476e41f7800a3b4a0f5c0051d75077e0028ea883a7001475341c9800a3a920e1c0051d3d06de0028ea0834b001476c41a1800a376a0bfc0051d7d05e60028eb282cb001475e414d800a3b8a0a2c0051d9504fe0028eb0826f001476b4135800a3b52099c0051db504c60028eb8825f0014767412b800a3ad2091c0051dbd04560028eae8203001476440f3800a3b0a076c0051dc903860028ed081ab001476240cb800a343205fc0051a1d02e60028d12816f001468440a5800a345204fc0051a21025eadc929903861e0a039c32d14c9018639b82ae80b301bc3be403d95a61d5c568403b84ba01ca00ece070076193400e802b007a0e8402294fb00b233fc9e84059807a00ac04b806100b1025e8a3917b01b20e844d586c514e636ba030c04522f6078409b914704ee53ec03180d92d920e8456e8397234e072202cc04500c6451c13480d90c9a52cc1178094807b19342ee94fb0bf200f402c806304ee036403083d1148e29c202cd147007b001476192db1c8500ee7038651003a00ac01d8db92e9203647e6803d1f5a0f442bc8a70807b00ac01d8db91b6e01149e8403b8056194430f80d50bda00f49e5830f105203648bd914705a20d0c0888059198600ec4d583730d82203c6dd405981b229d4031806100b233fc7408e75152a3a5c1198a7114aa05e4960927303d90186023901a80b3451c13491191ea500f62f6802b00b200f466140598056035432880591ea6451c134857904660a6c40b88150fa2201c42d943b203a001c73e800b0572361c72796271d15016601586510bda03541a1806100b2366cba48fb680c33634ba48f9c80b3451c13482330536205c403823322f648dcb5b805922da3db202cd14701b2187c2b49051000e52e402c85991b5e5d247e0405994fa0d34526402b800a3ada00ec01d1c0e0194149802b01aa399201ed17b246e0d0a01dc46316ee528c022806303c200a48388cc30bda0e8406c917b05a20d0c1ee83af1b76112c26a85250d821e82015c0050c3e53ec721825904ba09547668ee11d86528c2c7892d20e221dc02287ff1d5a3b64751820b02fe166457c401d800a187c00e802b29f6390c12c825d04aa3b347708ec32946163c100887703be3ab476c8ed11d4615a40bf9578805700aca7d917b228e305c1d0803b12a209746dc89aa807753ec60b83a1228e45ec7498cff04b626ac73e402b8056095403180d922f600ec7a98045012204bc2f681e119860f241a1802902e203ca01dd14704d2018c06c96c922f600ac12a822f043e0a7c2f693cb102e0d0c3fb803b0dbe08fc96082d1064204447d78a8d0f421ce42928faa807717b41a184b7228e087c8bd81b5008a08ec0f08cc30b3e0f74193817101be059469e402b81aa018c67e8cff2e9203648bd91472d9200ac10f85ed068600ec8d381330b3d00ee7408a95133208fc96082d106422a1c5418e97214604440f6402b80c6035406c96c919fe5d24740914722f633f40158a5714ba198c74b803b152a17b452d83430c2632a408886b88077011411c869b012100ae031861f29f603648a382331cea011404891ef1d16581c2cc8a85153e0c6c33180ca803b007471b80651ba200146ee914901ae5dbc12080b3203e295c2f6835106e2093a00ec0051bba097412b8dd122923852002c0b900765d6401d801d000a00ac02c803d1c725b2c19d8e2a8077016401e802b007602e4002801d00c238e47108e3512d6271c715406180560bdc01e802b007602e4002801d04e60d5409180611f563e944b58f9c80c302e40f5859704e600ac01d801d024601847e592111f810186139812300560cdc01e804b00b25ad4002810080b300f4015803b0172001400e975527263f7c4e38fd4807b07dc015c02b00b21dda015c0a52922041c2a284c322524c8c05c809f00c2016400285f9005619942a980971d1e15cc2069633109e0f841f595c9007a394204bc0a52646027c0308059017217e405b8097138e251a05bc0a5098602e400285f9292219942a981070a8a44a459c826b2605029602c803b0615027e02c82d280c3016401d80b9000a00ac05b8e871d06018406e9323138e39fa030c02b00b200eca438e8280b3016405c806101c207ac2cb92112a7a02fc04f8273014a048c7da40a580b2151426180b900c2177432680e1014a1cdc299848b06aa54f404f81a929d6360c08a40bf817e038604f80592a7a5d5470140bf80c227bc05c409f80c202e404f825b122a018405c8059000a5d5489e80b719a2378c205803d13d2381204fc05901725d54030864d0bba10bc2a280bf013e095c1aa9305028a22940cf81a9200a07f47f98e1e817f02e4bac94eb00b202e4002975500c2) (ReplayFast.packedGroup 6 0x75c01180d71b8e142c13f8cd519a2025c14983c710ea172c3c3816b2b22380438c81830ad21ac426d93411bc50a4e0d080d71b8e089c0f08dff03ae09ce46c8e0a844f467c0d041cd84fe4404068801f00d650649e981d0824b00eca4a40618076018470280bd886e073421a40618b3200ec30f843503f210da028c74d039602f201dc61f00a200ec704812900c2382c70786e90ca64a2c6ff8241046607c2028c0611c0607cc3eb88ad00ca383c32996471c1604940288e0f0c3e38243748739185d04960328e0303e61f5c4568e0f2c8e382c30f843100a2382437487390a7e309a028c1a119aa334414393df1c0a1a5420682dd1bc64b4c0928dfe8077335466880511c1e00ec3298e0b23764a2c6ff911904e609a4806954280a30144a398e0a80c301446928e0a80a30184094957500a104a62ee81a101ae371c32680650252380c1138e0708f20e6c6f1896f1bfe554c46242278252380c0d080d71b8e0e6c8e68dfe8253068406b8dc700ca177460987d7115a410a028ce090856177404e80511c0604a40ea40519c12014437f86f7044e383c032809d052657643e791f708f2378a149c3e3199e334c1ea83d907ae223c43184150aae275a028c065097210ac04e93e526d6410445583d31bc640f4701805109cd089e704864d00ca12e421585dd013a1be427d936b1bc60f4c113406183420274143806501521f3c3eb88bb00c20a2e9ef8e0480c319342a785dd0342109cae884bd006e01841a7428782fa0ca43f3896e8077192c2ee81a100ca13ec6f1803b0fce529ca55817d064e4514700403b8df20ca401d422d81ae10da0fcc4310aa2381c2ab8e0f0a9638240e686e903f2383439c8e05144a32242068e03045a382c94582411bfe08cc5ec422d8972574415a41f9845a06820e6c5511c0e152c70484b90aae383c0d084310a7a5b0ca1c939d28a6165c7068269051507268db81afa37a07ca0ced6db141e40aa072c14f0a9603920c1d413078d053e0a780e50aae0ba434287531ac635e42a88557020e1a1433b82eb05d20b7c1768d5b1ae21ce432993cb0e5a5a3c37c8cb882eb136401d4155826a08e480840f181e2052e026975f007d03d61d9814681e300fc07885eb0296035c1a184d30a2e03c407a803e829717ac01f87150c3603d68a4949e81e300fc04580d72dc255644f640bd8766034201ec03d15a902ce5ef8bdb0eae2f72045c5ed0686022c33a868709a200fc8a480d7016602c400a80192d92164429b824e81170d0c045803f0686035c80f824f13da05b4059408b807e035c05980b1033a005426a80cd0a4a2fec01fc0f1007e022c09f403f807e179c1a180bd09a62854078865f197a4de4b95923e811700fc2f380bd068613442698a150cbe5014045802b2d5e05e41658301022902f601f865f2ace00fc32f854d007e197c9bc856901e2022c07a86f3035e560405e40f1807e179c1a1865f280a022c07a950126f240ac37987150ad2052cb5780f10179052e01f865f26f21c9c81585e7068650141ac96b12b22157431f40f19246472465e40bd805605dc0bc408b81e200fc05e84d70296022c0e4414baeba00fe01f8164817b02f4078c1b726be00aa05ec03f02ca06dc28584d701170b04183403f817e00fc8a8829f29f6187c32882370116198c07881f9122d022e0a5829f082617b401f83590262454409f861f079a07d40bf83bf0e72315201fc29f29f605540458663007e07341e68241046e2e3409f83bf02fd00fe04586630c8e02f414f814b0c3e5d8c0ba8037022a06dc0bf8183097a116420985790e7e0a1c3b6803e811702f42f6814b2ace18642b486f301165d8c0bbc037097a0a1a045c5ed0c32559c355814b07c6073404540ef881e0a4a05ec0bd005607340aa85ed053e53ec086861f26be0e3c38f80ef079a07d41578241046e2e5c5c48b8d17321a741ad82fe82ab05dc05e815485672ea43ad8ba6855f599c00c80b509ee0d420e6c1e103990556015861f26be05540fc40bd8c3e00ac2a881a9017a5b82143c1b7050e00da0bbc2af05a2187c0ba976302960a7c0bb864706a212dc0db8037022a05fc0c1873f0a7e5a5446381312c9e04aa0bbd7630bda052cab385690566093c19381b702ee00da159c5ed0c321bccab385692ec6052c00c80b502fa06dc01b84bd0dd50abe0e681e103f304fc1298114839b0c141a8414ba9f606840a5819f88f205e20a5c14b022a5a5c095861f032d052e30f8154801700c42bc8413046a492c464865d10ae213c00580091016400c0fc410d809653ec30f819f029601340d096af039a0454ad4813f2dbe229442d94b50256470c0869055088216242c089ae839b067c8a8814b009a04fca7d81a1009608c4b6f88a90fd220242a08479036d052e0cf804b29f606840bc81cd036e1934157811502960574118857b027e113c8c7880c855f07340db9757033d07360bc94fb0342067c0e681152b52274c09f41cd82f2092c025419f806e193402594fb0bba028425e819f034208dc430812b039a05e4209889b1076165c2159211026107360cf804b097a060c05094fb0342218409582af027e135c2fc861f009a470c086905508ee123c22081cd0b2a16348e4917c839b02fcb5781cc855f53ec0d0804b04c227ac0bc844f1979067e0db94fb034211e40bc89d32ec6)) (q (ReplayFast.packedGroup 6 0x5540ad811509c2199a0adc155027e15442838413086a036c01d4155835255ac01d94eb022a104c99b40e780ca083c0f5820904ae04fca758114817302e401f808e817302e409581810b1d02e61fc818101ce01ea052c8051022080204fc0e504d501f6257807d02f25abc2a384c3225226f4008407d80fa083c04f80a5071e07aa052c4af02ca01949918294813f01f4107803b002201c451a812a80fb5d54261837f002101ee095811502f20b740b24073803a0532008c00902ca0044107803f009607aa008c0a302bd00260b28011055e083c1cd801102ca1934157820f04ba177401d905d0fae22b430280cb0ad60594157820f0076004412e864d235e0abc1078011007641740b2825d0c9a1f5c40c85dd115a181445d800907220e5414d85b10c51002603e8009106a01ca004c09f02ca00442ee864d055e083c01d910f027e41743e7809d0976574412e87d7115a18142b487d30f9622ec40c802d22221be43ec85f911d6200c422887d014a0f0416d8269051a0c240df807b00124e0c244843f089e114422980b907de055205cd5992a36070a03ec165055e083c01d801104ba1774326910f20ba1f3c801807d005a444437b86ff108220dc039c2af041e00440b2864d0bba443c09f80730229029632685dd053a588c14d40738022059432682af041e09742ee803b20ba1f5c45686050ad200b488886f7221e546c10784d701ba01cc0d68329147901ce0ad833500e501f610782a700fa02e4114833501ba299204fc16500221774157820f007600b404e842b20ba0974326910f22221f5c3e787d30fb21bfc37b86f9115a22ec97e87cb03aa1814b1583d9001a0f5c2b4839b020202948dc809e820300b43e28843046e49748d7807b04e20c241e040d5827e045405f81ba802307ac00882d100760594157820f03d6035460c850b03ea065c1138b0b0245004615781eb0022198c322401183d60abc1078165007609d47b485ed00220404837826903f1004611a971704be1f5c3e9880b0fd2214c925813708f200440ef427584ea03540b2850b00761ba4120822684eb03540f581650076142c2f681e103ea4b3c113c64f046e07c206ac1eb055e083c0b2803b056a089c0448d251f1a193c13a84dd0dd2035412084b729d20a0c3e742b580760abc1078b0b02c9089e113813281ab089c06a42b380b6515c46042af82ca00fc08681ea853f1554a1a4293897210ac2ee809d07a600e40ea95d908361f6442780ab0c020fb2148c2e52c02262a046c3ad02e20742033c27f01ca119c23b973b000646e42c0808c800709fc03a4001884e27a4000800300cd0a1eabb82870cc90a2ea4e96c328a64ebc3188ff70a5a0d0a143c35f0a96130c2a9917d07c230dc24587848507095404e8233223225845cc86210c4a20aa139c42b0521096e07294050c66279c2ce951128a5092e1b19036839b035c0eb41298cbe44fc13f96db2af60732044c0f10252086c9ef80051efa398c0328651209a09a42f6907106b23d44194825b01123daa094c21b0a9604a4145421b84364c8c095422780ee086e01f815e83f3096492e41e7805a00ea0f2c64d0072097488441a18d7a086a0bac31920da12fa0b0c6a30e5904a606c8434824b00fc0f540bda77646f48df40af85661dd43b48be4812f35142be90511396168c33f8ff705de1a240e8408b8bce197cb958a0f0c2a0fbc23383f681030fcc1e3801904fe4f4c8d24061813a05d201dc0971c1a02bc702803b086e10d42cc81f88077020470480971c1a02f470787390342018437480af1c0a335466880d71b8e00ec0328e07024a10cc0608343098a022c701840d181d049604b8e0d0342035c6e3803b0aa2381a05ec061012e38340d08663045a10dc2198dc70aaa00ec70340af80c2025c70681a1017a035c0578dc70cc600ec21985551c0d02be04b8e0d1c1e194c0408e090e720684b61859728a6120403780610856335466880d71b8e00ec7039491091a15440608343096e028470181f30fae1f3c45d886b0c5e404c28f40a18aa2022e238897707dd018604b8e0d0102382c09485dd1c1206840458e07097201846e38437086a191c29e85571c1e1ce445b80150161022e04b8e0d1c1604a4a1f4081812e38340d0808b01ae371c03280811c0650ec3eb88ad0142586c70540a18342022c04b8e0d01ae371c092838f1c0d020604b8e0d0342022c06b8dc7024a381c261808106a2382a040c0971c1a068404580d71b8e04947038cd519a211ac057930302fa0202045c0971c1a022c6e38125290e381a045c0971c1a416c1af8dff01425b8483090530116381c6f18e030496382a050c1a106be058401b80a1012e383470089ed1c16521c70384bd2dbe2294ae8828a82c307147488359048e034204bc1a10be609fc04b8e0922c2058432f83c710ea0a0c0e6c111039905860d08161039b07348d241618be6068413f80971c12458470783611c0e079406b8dc700ca0a1c0548e0b0fae22b490984190f9e400c0da81c5006e0584193914083cb06840ebd101039b007c8cf40978342142c04b8183839a0dfa04bc1a104fe035c6e3822703ae007c0f08dff012e16e443a8272812f068406b8dc7044e07846ff801f234a075c285809704e609fc43a878705a23fc48a04097844e07846ff81a1003e46940f281e70032) (q (ReplayFast.packedGroup 6 0x151c89480e506c217dc2fa8c370e2e1c8c2ac404986c2176c981878f25f21bcc7b38e5f1eca05f40f2403f80124f7c7bd4035806a12bc004827f007e197c5628b6910ea1e1c2db403f801200fc02481f30fa6214c06c803b208a3e22024c183001100fe0048e6701ae13a201acf810056399400493df1eee28d401d80d9292900ae0e680088023097449a4009805600fc00482af041e012c034817e80130024092820e801307ac0248011007e002426b803508f2062c03d40498096004401f8035005605fc024813f0de20894098404990ee00d201fc03f03d601840258049041e01a632a857300221be43a54061805605fa024c04b007e00ac0bf81eb006a012400886f90ae61954a7d803b208a215c456860b016a068c104813e807f012c01f820f0cbe004426b803500c210dc21980dd0086054cb408be72ce6125c815806900e21acc1638a6a80e300d432f8437007e03740a996810022135c2199673092e12342f39455010e0a12034c56902d2048408c4061aeba00fc107804b007200442f3865f0056135cbad853d033a0924030840d25a615a430a86f30a22493a030c12302661bc40a2402b805634940f5404b833e00d2015c04b041e004403080db00550186025820f021a155c87a8164809700d423c817904ba00e405387d7115a586c2ab8573147e004432b87af09be05943308c2280575cac004401180560184034801102ca012c01a855103d6019432881fb058604fc038817f1e9200ea038c551006a010c11081dd2971004601a84750aa2004498194910086054caff8797212643143714069830207aa030c02b00c201c40b2804b006a066c23a855101ca524433080750086054caff806921260f3408e811f02fa037c23080a923d21b4c19087cf2a564c0c3399003096e073c11094b90f4e4ebc31b8073076d01d602580a3011d01c612e804a80c300ac02580350aa21774030886f0c921bcc03481e7222501a601a855110de1ca423a878f053e010c0a99669044101862ee861f0056012c2fc8035033611d42a8847901ca097403086f32a564c0c2848421096e13140be80710086054caff9491184a53e4323866501521b343eb87cf238a22b480186050472078c09d968100d208bcb0494b301be09a488d8073864e03aa038c03b2c5e05e2030c04b014600d40cd847900c222bc3ec943b121901862ee93e28097083c9af803580fa00ac01a91bb00c200d402580110cbe198401d8107017e07ac0bf854b00e253940958cbd00be1044233835f114e27c408a4061836e00d402580110cbe198401d81eb02fe039c0bc826108b215cc09f81bd017205da025c107006a012c01f820f036e02fc10d80650bda0b5c69b8178809706dc0398661006a153c025916d28f215a410793bf0fae22b40f5807502c9012e01a80730a9e198402597552646083c54b80f28097012c0fb81352eaa4c8c107812f00f609742cc8045277e1f3c030969f184101ce03981b7006a038406580ed01aa1be4baa9323041e03ce34a81fc8197032c0fb40ed809600d424188590fb25d549dd820e81cf07ac37c817e81c3012c32381eb02f224a42b98419127103560768573026d01ce0db81eb2a82113c01a9755041e06f40bf404b82fa0634ab5820e806b00d40bc813101c201cc02581b70972083c964811b01a90386070812b29f600fc01d91e703d5038601a80e102f201cc025803f041e04c425c811b036d0386039804b01c2083c9c9972b0076039c0198413020603cc0984103882600cc0e98657114103ce22c817f054607aa073c03502f103860398035036e05e496480d58ae607aa065c6f9026d01ce03e802a809700d403e80cb00e60534025820f01aa2c2c0d240d581c201cc025820f0826557c0cb820a819704c401a80cb036e05e406a820f29f6002206ac459031a07ac1498164819704c401a81b702f200fc107845901e501d612e9010806b04c403e802b006a01d400481ef025501d601a8075007604acaa0844f2726083cb9580d480eb032cb9580e700ea014c8e1844f01a901d60738077014653944e680dd086e402431c807481cf083c01f81eb2e56083c65e9055089e15a4073817f13c20452073c0770225032e095803580fa00d401540b9a2a2083a01ac03501725cac22780cb01ab05fc25c853f27ba06da065d72b089e083c82a80d5019600ea06ad4fb041d032e0bf80770ad200fc0f589e10226045201ac0b9029e00d4157820e809700fc0a6804b041500d606580e703d201f401581b702ca07ac01a891901a9039e04e807d022a00ac0db816503d612e413188e48197039c1f9807d0b0e032c22780f3897206dc9ee853f1a4a05fa065c0cb00e5039e03e804700a600ec00480cb8196059205cc07d2a8202e401d8009029a470c02980cbad2e03ca05cc1b700fa5cac1f78cbd2386014c107856907f2283c015817f03d604540c682630fe102deba7889e80fb01f4a9e816280fb05e405c80e702aa07ac03e81650c9a15cc8c9817d0aa2040a03ec0b902aa07ac073807d036e04c432b8573019602dc2a894910cc205fc4a687af0206113c22a845d0de61bd437d817d1902231401b85df21c6117cb0b415b8ca202741e9912d0f26104c8d7904d0f9e1f4c2bb856d28120e4413684870f9611548df866d028620c20aac0b9041e07ac08681b702ca) (ReplayFast.packedGroup 6 0x135c03281192e563d62089c39116063ff40a181d90782204c10040fb80ca44b43eb880b103235ac6b38f011f123d5c0c684b904622c0c7fe904f29c2001c0a1814103b20e4415c80fb100a51bc423853f07810296004806500b20284323807d08f200b40528f011f063e247ab971908e208c401b8b8f2386438c0558015036a1f5c36d80d2814b019402c80a10c8e11e4040856920ba00443eb8819022635bc6b98f591e0608c45818ffd29c2413c0a1814103b20e440524113810215a403280a10c8e41743eb88ad0c161bcc40c807700b2090408984312e5608dc15083b902361dd43b7871b1786051c352873a82370024b9584791f1a3e1c78297190b5600da02cc00900fa02042b48053239a470c02c8f830022019c7c2405980ca014c8e1844f00fa11e4040856900b23c0477f801117e603fe781972b1e09016603280a10c8e01f40408569031a01647c4904d107209a489a8f8a80b3002403280532386113c072807708f2044c0508431042209e434180810b0216240f4864700fa12e49ee853f01fe3e44b9592791ef626bc02c40ff80ca44b43ea903d2386113c0c695470fa61fa43e790030fae22b401680810ad216b430286ff0bb60d0c26980372472585c071950d037241dc07f83030575028603e80810ad2524421985570142014c8e180a901ba019489687d7115a28d451640a1886614f4a48807d08f202042b4806501423c047c18f891eae06349df84b904622c0c2d4946e8143019421985570a7a524403e8479010215a482e80110fae22b440580a11f1a3e1c7828f5b097208c4581951d000d02860049491010215a491580031f0901f608980770146020403d823700ca02848dd807c814302042c1857d00f611e407284310c1a08441a18689238a06b40568ae480fb34940408097141e1ba4a5b847901ca524403e84330142255c233846d093a2eca050c1ad015a2bbc57c85b515f5025e00480810b0611e40728d452d86514c24680a112c64ab40d680ad012e197cbad849d15f9044e21a807700ca044c24b91c300a6090411b8a5482270024a4a94c701aa10dc0409453046e019403b811300f62952089c0090cca0a0408941199eae3d6c77a8f531eaa063429d41158df2576439c8a328227422c086d4c90011040e7c28b0b1eed03d6a23835680c3018407a8ad70eea2b0a07ac75b0ed22b02079d1a9001103ae1918b4281bf0024036887881bb28c47c140db85c60e6206ac0090f0e03d406840bb85f20bcc0e8408ba33e0022040c00907de02ec033800901760fbc23883f3002a197cbad91bb0152020404540bb80120fcc00a83ef08f203948b680dd01b63494075843104224a7c1a180bb2bc61ba205dc0db1a4a03941f7916d08f20374075843104224a7c05d83cd201a340c30d40bb81ca0fbc06d916d08f20374075843104224a7c1a1847108ee415405d902f035902ee07283ef01b645b423c80dd01d610c4108929f06863494238846708ee0fcc00a8017201a46e482a80f301be03545208499094e0c5c9eb90cf05ca0b8c17085a70ace4954ac880bb0dda0d8c0e88349070e2922079c3ef01b611e406e847107e6005c82a80f301bf02b41cb80df0b9503ce00480db01d646e48b6803b046e0fbc06e8431048211c482a80d50206031c07941039a4a2a4c7c68e6d1f0e28d404440f395ce0a2457240eba37245b4120843307de128c9f540db87de036c21984a327d646e48b6824081c3002406381390a5a023412840db80120fbc238847920aa036c0d6916d01ba10c410880e5262e0384233847707e6005480691b90076090433280eb0f4a1264253831727ae1e2c3cb80d501e61bb48cb8349070e031c52440f38d1a13543df850b0b4e085c11b8b01072a1aec5798aab15fe2ba4093830921d60a948f640eba37245b412083ef08e211e482a80db035a038459f40db80120fbc8b6847901ba10c410880e5262e11dc233917901c211c41f98015201a46e482a80db06b2134c075822b04f603cc3a9849b0932090433285a705f6040c1e281b3167d040e3d683252c7e5a4a079c00928a64212076c76501da1db43b0877b18d503b607687690eea32ea076cc670eb631a2075c00927a6034a070c3ef08e211e482a8397015a05f48b680dd08620844233847707e6005400b900d01ca036c00480df01a603848cb40e787124ef41c540e18dda05c4b29868c81bf002406394de81bb00241f784350152128c21b83f3002a033c8dc916d04821ada06dc4770e264c5a06ac3ef237245b401d8b2901aa2cd42538aad00f2090457640d59652171459740478012011c03180d92a8210d425280928197019473040bfab72002205cc2031cd502d617292ee81535cc400440a790f6029c64a875f1921029e3ac876b1925023e3c68771011e1dd43b68c60811f1dc4631877b1969021e00482e505e20704651406b801201ac0e080cc80fb35f40028d65281635d203dc587048101d693d800880e753ec01d82370012012c07880d720a60f44a7d824100e35d9c52d40699cba39ac73096951cc501865678acd0eba2af2025d1490011012628584d7071e00d400484c30a8e44a4072804901ae0a1a024c0e506c2130c2a391290bee17d456392f9009606ac02480092dde00ec9ef820900c239a493c8f7a80c30024b77803b06c2176c99d404b8986)))) (q (q (ReplayFast.packedGroup 6 0x40d42cb923c806700cc1a884b70016399c11b8413006a39ac32880ff01ae3494a5e859709021ba473695430e7209a49d68bb9112619cc36983f50a7a042a01ac413046e00cc03a80511cba1c7472f40339cd2195c0a7859701fd002e2a58035009200dc11b8189006639742bc800b038e03bc02880888017397c1c7800b1cc900ce0c4803519e200cc07281731cd6584c081417382e60dfa0c4c0351cd2479c081c0e91cc5012601a84cf01d2398c019961306fe39aa01ac03501d2273c0c14035809210cc01a810301d2060e0f987d30f96104c0c1410383e61f4c3e5865f236e022201ac50b006a03a40814183aabe46dc7bd40a180da028402c415f81be058a03bc2f905ce01dc612415182a2057c048418180c601ec0b28045012a019a0bfc07b086905e6173831f22a60b349a3417784460c840b14175958201e45d3417186860d4431a866482db42ac1e6839703662cec5948af5136105a6029895882cb018c03d805882b3018c021806700b2025604a8697007501de03b815880ab01dc02a416380ee090a049c077047900ee049803a812b025401d4091812200ea04cc099007505460a8803a82bf08ec01d415382a600ea0abc15700750106020803a8087010c01d407b80f600ea022c0450075018e031803a8017062400540e1884203820aac9a70189002600486e881d71b04075414f846e226a043c2ed010d024e0318092812b018c04a409180c602420a6c0a12cb5052e0409140828b01f4abd4143968236ca0a0ce6904ae397209fc319079d002604180088277148c294839d00dd034606883588273302ca90806e81a3014c068824700dd04de09b87750ef62d9a09bc13714a22d9c5aa877908622d9209bc7730ede2d8c527843116a5001e3288006825306cc0d8804f0b6502be057871a80a304a41bf400980a2002209ac4f5001104ce14580088263096c004412f845a0022094c1290011026e04d800882572644004412790e20022092c7990011048e2dc8008824344dc004411f83ae002208ec34f0011046e3c1800882334694004411399460022087c31500110426898800881ff5b0c00440fdad92002207dc3a5001103a69ef800881bb450c00440d9acae002206bd4530011034e880800881a33a4400440cf9fee0022066d12700110326aac8008818f538c00440c3a27e002205bd17100110296069800880db01b400440a184ee002204bc0c90011020613f800880fb09ec004407b81b20022031c063001101be068800880cf03340044059819e0022029c1c5001101360e58008808f030c004403f818e0022017c0d7001100460378008800f08dc2ea94b480070024023803b002200fc06b8cef19e20204003972b000639a403d87bb012e283a001c009000e17e4001805300ce470a001c0090bf2000c003c009007e035c023803b002239ac04084791c8e00bc02680071cca4734a4884711cba08c4332930f1cc65b0c05b810e809b0024023803b002200fc06b84791c8e00bc7358cef19e20204945807b0b065b9411b8923261e025c73140078012011c01d8011007e035c23c8e47005e39ac6778081000e155c2198237261e398cb61945327be123424994bd0aba5c7444f8ff705de5d3c0e889af27a61ac42c480e8800f0024023803b002200fc06b8e691cd602042b48e6d2c76229442d800700a6470c33282ad015210ca003c009007e035c023803b002239ac04085691cd239b4b1d88a91012193423c8e471cba08c412b800701fa399c33291ba807f0024023803b0022020421b803f002a013402980cf046e0904b8e96c31cc610445d88599220239aa01fc009086e10d40238081007e007c02c807b233e155c3324059801200fc037808100da422c8e186b1086a10dc02c8009007e01bc040806d2116470c3588435086e011c01d8011046e228c1a184f10142398c732841117621664735865f0cc201f47348e6d0df22eda050c009086a0204358843711460d0c2788443029641a490d85950142034405284d504fe4662052c00920d2052c04086b111460d0c0b69171298e1992050c52501b900fe004808123861ac42278435086e033c066971d007e028445183430a4a13c4052814b20d2486c06ec16b2ed902960048047007608dcb618437002202042b48e631cba399c732841117621664a638e6b1cda197c4f08e688143002421b91c3007e0204067971d0d6210d402cc047007600442c3905300fa33c402c407d8f3a13e44f24059801202042c396c3020e011c01d80111cc608dc7348411176e2ec42cc8e6b05b219845108e64807f002406696c901021ac408380470076004440e80df048208144878243068a16048298319088a0424346824b071a1bb40ba8e5e802302042b4847900fa01641338065225a1f5c456803f00223c0477e839b245603fa01fc00900ca016489687d7115a01dc23c854b042246ec32393df01ca02042b4803f0c0a176c1a182cf099a27c451a8f50807f01f401f80588023016403e8011007f28d401f4011801208c403280592376191c13393df00fa02042b4905d00220a5c82787d7115a206430594e102261be406e405980b20284323807d08f202042b48065014a44b43eb88ad103203ec008922b2bd6046407f8231209e044ca7040ff88f203fa08cc0810ad211e403e80a10c8e016405280fb0022) (ReplayFast.packedGroup 6 0x48c08880a480530024218807b0eaa152c25486e900510166004807b0eaa2d342d386a5046e017c02c8bcf17ae16bc5db405f97822efc2d78bac80b31d545a686a50eb6045c5ec85af17a1015617082ef09ca168a024c07909420182018c03118a6027c62a4031806231e43b48c9480631d741554029805200c4024875d010a323a024cad3191a01e45ee40318ee60a643b38be480530024218807b005200c444c875902e900c6629875918a900a68978abf00f22e8a00cc14701061d3200ac0d5185a300c3b98c34801301cc0388031002a000c00480190bda0d4430d94950d3d00660378015020d0026050806f023e00c400a875500120d5c06e8335026a01f409c80e70332006412784210052462c033402980de00540048357066a028406e807d0eaa047c09a81390062039c0cc801901ca000c04b8167009200a402a809901d604aa00cc06f002a00c43aa801f0032019c024805900be04bc18d8103012101660378031002a03d418b8088809301ac02480f5062641b433782d4801301bc02c806701fa002202cc0bb00c5002601885ed0c3603443aa800906a201ac001808d02d6507407386a5079a022200ac01500621d5402c800903da017c02487f480b300543aa80c92126083200ac03101ca1d5408f800902a6056c00a820700b2019c09281ed01be1b04352854b0cca05040b8857f2b2202d20adc15b02a61d540f08009276202220adc1530eaa002401894f503d9054e3aa815300921d548a5831100bd054e3aa8009008a081c0a9831d0062040a0a9c75500bd05063aa90cf011307b4018c0890062012c07280b919e20602018c0730061043ea4a810e806300c4044c06500dd00c6037811f01ca000c3aa81411b16335c67b85ed028a0024018806302ca019ca4a809512fe043a018c071000639c41198e870ca63a0464d80312c2607c40448e82828301c408f8755028239d474a8653003a08c44768c9b06c62a540c34141817255d40318067036a00ec0b2806f01ca050472e8cf11c8e17b41298095278a397c00c948b006d053e11b813b8f461e22095c06301fa1d5404c90190cca0ac2092c125025504be18e805e825712ac53082991515049625587730eb22a32071c071183e3d8a070c00300163dca06fc0df151a2a2c3ad8a8081bf037c55487751535037e3ae8769153100ee0a980430075035639b8c2d0eb21d9c60040cf97fe2222064c0df01ca1b04190815f030208fa037c0c914f6033c53387670eba1da43b18a7514f229bc53b91e9095201ba067c75500be012418d806e81931d54004c00901a901be51b8a5514d201e404c4009801204ec3a4843907be18ec297806e81830b9c17983ce817f08dc05940bb80ca02e204fc75b189901c6060809f00e21d543329490813f04bc03887550be60d8409e809f09c204ac2a8810d01da05dc085409f80e21d542f98361027a04341bf84c5098e02fc04084e101ca022c10a824d0aca1ca409291a080e3000c038809f005e50fa04fc0c1025e001c0f987d310a6027c8228f90813f5cac060812f000e07cc3e987cb00ca002c072809f1ace35ac7c78f890ca2060c209815b209a1e4c008943f01ae52f402b8f0104d25da424680e10aa602ea04fc12f2ac6001a038c071025e03046a88f711eea032405c954d013e3daa038cf75025e0304038935f08ea235c7b880b90196242c19882370cae5534a598f6b04d2524407480ff019e19844bc833f2d460932038c12f018201c47b880371df2328405c80cb01c608dc32b954d20ba52cc7b587cf04d203a480180cf13023dba038c12f018200bc025823707a2326c038409fa92259ec330809e804f097401340bb809e07843488029014a02ec0b7413f818604f63c39089016d04ae44b808b1dd6007c08c410780ca0502077c665086d03062a8817f01822d04360867d071e01dc23a945881830e3c078813f2922197c323814f0cc605fc37480ef02fa13dc095806527761f5c3e9881910a6030464d823705420ee4057924b1eb50306a48814f098a131c08380c1027a2622095c0032922198c0bf80ef02fa04ac0a7865f071e1ba426484c5098e041c06080f10356032c7b98f751ede04f439c823719362e62095c0f1027e09bc0658f751eba5b5411b86b481df524432f838f0cc61ba400180f101de04ac07880ef0006053c2648ca101e209bc485412b81963dcc7ba8f6f0e722c42077c173029e05fc26484c701e204fc077975100ca1c3c7a640ef82fe03c409f9491029e132432f872b10de4af40958509046e15a407f844f24a203bcb42417382fe053c26484c706825d4464d80f1027e096411b8037030a2b920a7d491020e03041a1413f817204be2a8817e821f5a2c05a803b01320114334410b846e02ba081c2370d7102e600180071cc1026e10f81628027004c6b340698cae194432d86470aae3e4c7c8812f201239b403d8065256215a48154057846e413488f826900ae029202fc10f079d0126087813e806b4ebc332827d03b500ce32f80c2800f00cc731840f006a0124734805f1cd6398c0018069000e15a42f692b51311017e0248e69006a39ac0198e6300be103c67880e5000639940348007034e15a404d8e46809300d40198003017100d60198e63006a479c73440358066398c207800b0cbe179c733842500be01d40408e5d0c82)) (q (ReplayFast.packedGroup 6 0x39440f865f0862006452181b30252041401e401b9742006c5d2401f801201ec01780b8803717145ce401780e205f44be8397009e463200ac071003600540088755002e1abc011401780e200a400f801b002a00440048755274e546c5bb81e1024205841098017006600c4023948d2b320cd4210803f02f500c6038800900221d5400d801516ee05840148121041a00c42188fe90b7d00ce0088755217e0334839402980e2006c00a80110eaa1aac011cb770e59007e00d80310eaa004400a837d0006007c55d93a7041a0fd4052401f801200441b98015007e456200dc01500221ec400f801501e200443aa801b01f21e7c00886130032002403d80030052196c44084130195006e03883510842005400f8019001201ec00180110e4e03c43aa86170f3610c43ca801b041a4ff41c08a4308261cd200dc015003e006400887270eaa1e6c00483510842185c218807b01ca1c5400d82450b9a00cc72a8023007b013c1ed817902c500ce004807b01ca011c03b9590803700241a88421002a185c21880110e4e1d543cd801f003252f472a94a3008d0066004807b01ca00443aa86c3217e41cc00c806d0036462200fc01500221c9c38a87550cbe0dfc2f3902b01ca501c2658130802b00f400a8033002200540288071007a007c00a801100121d540a580c30dca0de42188161148500f600a8081003e005402680111936012401e805186e6052a024c0150eaa0d1c024805e807b1e441bc814a803f01c4004802f002a00443aa801f0cbe015407b86af007a052a00fc071001200bc072801500221d540288a890062052c19a80c306ee1d1400f405180a2005202ac07100221d5432f89e4807b0cd400f4029819e300c6198779185d007e038817d015a58d40454015801201ec11b80550052007c01e865b00b22e64004802f000602e400a87391eb23dccafa81f2802b002401780b900063d547b78015209e3de413482fc80b3002401780ba80ab01c43aa866500060044b86802927d601c43aa80110d462792023c071001200bc0d680ad148500f60748009005e000c05c80e100162c2c7b5403180e200443aa8972803f1d54008907305de42fc06686c305e20ba4170801f018d00a664d804c802b06bcb0a40118eaa004406080db079a00a418c88970326013403780928023002403d8011005e000c014822f0172019489687d30f9600547b58411202d0056018800900f600bc05c801100ca44b43e7886b0fae206404e80e5002a00a4117800b0f6e3de4002803d00b20c840bb810d1efa194c08a827305363dec0da8269028a044a01ec00900f600bc014800b0eaa01e2018c071001201ec008802f000600a411780b900ca3ddc3db8f6c8023002403d80290eaa004401880590032048c0a380610266023a00cc6e9019a0062018c17701fd0056038803d005208bc004800300f600bc0d8897d002a00c46858137017201940bb87b7077e03fc7af4031801201ec0148755165a2cdc3b68b3529ea05dc5978b310b5e00c200ac54b00e2002401e802f12fa06c403d800300521d5402380151612020c02c94f509462caca32825d017100563aa8083001210c400a4047801210c443f403d80e201f401e802900121d54001802f08620214044804700aa016424e84a30952035c04392e302da023401480590eaa53d430e408d92a20052044c07d00121d5403d80e5005201e402c86c10642026c0b182ef0225021e03881b3025207fc3484085801201ec0148755010a051c17782e101250216004802f00521d5402c94f50c3a0d5c00a407d8a9600f6038803d023a00243aa802f032a05a201ec03d005200243aa807b00f3051c036c2ef05c2058a01ec02900121d5407686c106421b4c33a86a700f605dc04d8c9b02c603fc043806d043a12543489467095900a6004807b007a00a4004823700f201f45f0877b0ef22f142188bdc80fb00243b787730eea297c5ed4079805200245d28ba70ed61db45d18431173d016600480ed08620ac201ec03d23760162030c52701ad00f6004803d009a10c4014814f0eaa0ea4030801880b3002402680290eaa01e4ae680590862053a02cc87f00b101e601e806080b300f403080590cb2194c7c740598eaa199402680290eaa573405f404d80f6002201ec009007e0594004804d086200a40268055007a196c059403d809a0154014803d00f2029a01ec0550eaa431c18d8009007e00f41478ab115661d5c55a40558eaa14a43c3404d846e1d541d38029027604441a185f3003100c65a38b290eea2cf2014c0290eaa0154074803101b60c743a18149218e0e8c05b8058806300c402680618232012600f808a806300a4219804d00aa1d541af803100325c3c1d780cd003e086433240318052002403d80af0062012429c404d80aa00a4004807b0eaa013403080190215018602a80290be6002403d8343046e14bc05740558eaa015403e813d010217cc3aa8009029200a403d80af00620dfc03c80610646046c042812d011a053203ec755001201540a4802900f61d4408540558eaa0bbc170807d0106021402a406f83c2031a02ac00900f61d5402a80ff005201bc085408580e2020c072810d06fe433c33a86710ce6135409385a4810704f4374406f85de0164014c0090eaa10c42a5813f00520c740a490c706560e8c8bb80a480bf) (q (ReplayFast.packedGroup 6 0x4006400f8012003c00b4007800e00240694017803600640008045002d006e008808100e600bc00080170086006c000801d0055006e12a80292d06008a00bc01100260004004801700710056003800901f9004e003800900cd004600081648013000403d400780c6000600385f9002a000405c4007802634940148413000e4acc00c801f01ae12340748013000e072400d80110012008432f94bd004d008606b848d01fe10cc054849d059200d4018855d006e1862008c01f01ae001c2098793002215a43238433093a2fba00fc02d0026001c0e484132566007c03a8020805b001c32880650021009e1a885ed291a10140164007800e03c400940018002009a01cc0e5012900de072824a803b01c400e40098012220a01ac0e5255500ce07280f280630394956402f801239b2016c07109a900ae00480711fc1000e038800308fd00a600180091ee9008e0048f04804300247ee401f80123ea200dc009028500660048f5a802f00246be4013802e00040098f8f0ca203148d7401780125cac7c840138026005601794c7005e047c07740138006001c7424011800246ba006c07b0075002e038807b0876059400180990cd20c8401a84b501fe0a42002c07101ca000c2ab81810cde19f423f802480030004002807301710016000800b000a01c4004806500063db489687d30f961f5c45687cf1a96353c7ba809d068234947b8801101d23dbc32b80130cc23dccaec85dd27ca0f6400683d70ae21bdc08040138012000c66d8f74802300240018f751a4a3dacaa68f70800b0004002800900ca50ec3e987cb0fae1ef4016800b068258bc209823724ba46fc3288013281201fc1c8830900b60f0442388d1034254b2002c00900e20004032943b0fa6214c3e587d70f7a00b40059045082608dc3c99279237e502403f85690ada0c2402d805d000a3e1c7c185c31f090016004823708261cf4a9f90b30fda22742cd85d70c8e01a4219400180120394005806300f60594033801100ca00040029009086e00543318d7d012a05640228f052d063d6a002c00900060b447ba400180e200440b2807b00c6019c0728003000235447b8809502b2011477c90991e9e0204a8a8f72800301c4008806500f6018c033816501ca00046b68f83012a056402285cf1e01000600480710022019403d806300ce05940728003002e006402280950d8a19bc33d86c11afa00146af858b000216fc3308d74803301c403d80e51ea6350c0ac85cf1de9005e008803907a6019404e816500f6018c072857b0102005486e80172022229445795d90fb202ac19480d91aca056477f401780f603946ba81591e050056038801d1f090046038801b00f6018c033816501ca000c6788e651cc2005404a81591cd201147238e5d08b205740408e6a801f198ca3e400b80e2002400b801100320084011800f017207cc3eb88ad001600a47c38f930dd25b7c7c8801f06a100a62ab8018801f03c4025800f005600c40388009005259547c3403180123e4c2a78f8a805700247c8854f1f1100a6004802f0a7a5b7c455903d0bde00dc06885571f19003e038800907a6155c7c38f931f223d6c25c842b2b9e08c400783928047002400c80030aae3dd2010c0190a7a00442ab854b005601c40048f871f1a12e473682a91f22197c09f4019802e004400c802100e200240018f751f0e0984bad8f90804301c40048017000600647ba8f87002200841308f90804301c40048f9300063dd41e98f8701e239b400581f3013a3e3437487cf25fa176c1a1801f801201c473680031eea3e1c0f987d30f961f3c04e83d300163e3497e819100ca104c32881f900ae1884b5b8b48803300441de83bb002e10cc03880030022198c3308019003e3e0c7b689d31f09007e008801f0412000c7b88f730e025b7c11b88af0fb244b405c804b19360f4422640198cc2198c00186f3003201c47c18f6d04ca3e1200cc0030412007c7b88f732dbe22bc3ec912d003202e200fc413041209846b38d6b046e006405c91d50322008415980bc803300bc21a40178022018c00b8209000601ec00c801f01a6008c0148d6d1aa235d401c8918805301ec0b280e5000600a41e8976714e100a6021806302a203ea011c0710022005c00c801f0322028c03d82092ae5007e038807b00c6007a00cc07100f6018c00c801f803a034c7c24019803e01ec00c807b0076391a00fc01b1cd2000c7308cf101ca063c0c08e5c803701ec00cc0410161005e03d801100e20024031800301ca059403384370cc635f47c38f7502b20254782804506023d6a00ac00900c603940b28067086e198c6be80151cd900460048f69002201ec00b978328f9005e03880171cbe01ec031806702ca000c7ae8f611a92351c0ac8095072e3bdc0228459285e3d3200bc07b00c6019c0b28d491a8e005602080948023000c7ae8015002203c47b2804b02120554b178f668023000c0088f5c802b000c7ae802f0023397c0f987d310a65e040048d251ed1002600c8071002a1d540088363247e4284004807b003e00b400180a30de6342c1df841300163d8c0718f61256612e492780171e9900660388011002a1d541b187310d4642d4004807b0cb60f3411b801b00321d3c627401980e20054004801f01461d54008873306c6428491f807b1936005c39886a3079a) (ReplayFast.packedGroup 2 0x480070006001400040098cfa0002003c66f0001001600a80248003004400480010065000e0068002800300140008156800b0014000800f0026001c00a800d001500160068001000a005a00ac557002d002600a800900d5004e00a8053002500560048015000200440878012801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36308 : (runProg 6 (evenMask 217) (s36308,get4 s36308 0) p36308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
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
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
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
  have Z4705 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h52 h80 h85 h86 h88 h100 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z913,Z4636,Z913,Z913⟩,⟨Z1788,(R Z5462 u86 86),Z1788,Z1788⟩,⟨Z2771,(R (R Z6782 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R Z166 u8 8),Z3722,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1193,(R Z4852 u8 8),Z1193,Z1193⟩,⟨Z2170,(R Z5776 u100 100),Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z6995,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z484,(R Z4000 u8 8),Z484,Z484⟩,⟨(R u27 Z1396 27),Z5087,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2376 u102 102),Z6090,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3178,(R (R Z7199 u16 16) u80 80),Z3178,Z3178⟩⟩,⟨⟨Z677,(R Z4324 u86 86),Z677,Z677⟩,⟨Z1545,Z5292,Z1545,Z1545⟩,⟨Z2577,Z6358,Z2577,Z2577⟩,⟨Z3288,(R (R Z7474 u16 16) u80 80),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z4700,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),(R Z5489 u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2821,Z6842,Z2821,Z2821⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3799,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4899 u8 8),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u108 Z2259 108),Z5847,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2956 57),(R (R Z7038 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z510,Z4080,Z510,Z510⟩,⟨(R u91 Z1429 91),Z5125,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2409,Z6178,Z2409,Z2409⟩,⟨Z3199,Z7281,Z3199,Z3199⟩⟩,⟨⟨Z707,Z4444,Z707,Z707⟩,⟨(R u27 Z1572 27),Z5367,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2641 u116 116),Z6550,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3306,Z7528,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4755 u8 8),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u121 Z2093 121),Z5606,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2855 u103 103),(R (R Z6886 u16 16) u80 80),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z326,Z3833,Z326,Z326⟩,⟨Z1344,Z5010,Z1344,Z1344⟩,⟨(R u37 Z2291 37),Z5910,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7085,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z567,Z4160,Z567,Z567⟩,⟨Z1500,(R Z5152 u100 100),Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6294 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3240,Z7351,Z3240,Z3240⟩⟩,⟨⟨Z761,Z4520,Z761,Z761⟩,⟨(R Z1629 u16 16),Z5398,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2659 52),Z6712,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3337,Z7735,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1113,(R Z4797 u8 8),Z1113,Z1113⟩,⟨(R Z2140 u44 44),Z5747,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u104 Z2893 104),(R (R Z6936 u16 16) u80 80),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1379 91),Z5071,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,Z5993,Z2342,Z2342⟩,⟨(R u121 Z3136 121),Z7160,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z642,(R Z4255 u86 86),Z642,Z642⟩,⟨Z1518,Z5184,Z1518,Z1518⟩,⟨(R u121 Z2523 121),(R (R Z6329 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3270,(R (R Z7438 u16 16) u80 80),Z3270,Z3270⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4580 u100 100),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5415,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2708 37),Z6748,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3386,Z7842,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,Z4652,Z929,Z929⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5469 u86 86) u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2778 u38 38),(R (R Z6788 u16 16) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z175,Z3746,Z175,Z175⟩,⟨(R u24 Z1203 24),(R Z4856 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2195 u44 44),(R Z5782 u100 100),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2943 121),Z7000,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z492,(R Z4016 u8 8),Z492,Z492⟩,⟨(R u27 Z1400 27),(R Z5095 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2381 u102 102),(R (R Z6109 u16 16) u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3183,Z7205,Z3183,Z3183⟩⟩,⟨⟨Z681,(R Z4352 u86 86),Z681,Z681⟩,⟨(R Z1550 u86 86),(R Z5314 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2587,Z6377,Z2587,Z2587⟩,⟨Z3294,(R (R Z7480 u16 16) u80 80),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z979 91),Z4712,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1971 37),(R Z5496 u86 86),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2828,Z6847,Z2828,Z2828⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3813,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4903 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2268 108),Z5852,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2976 121),Z7052,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4100,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1469 u21 21),(R Z5138 u100 100),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2418,Z6196,Z2418,Z2418⟩,⟨Z3203,(R (R Z7293 u16 16) u80 80),Z3203,Z3203⟩⟩,⟨⟨Z717,Z4460,Z717,Z717⟩,⟨(R u91 Z1586 91),Z5372,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2646,Z6566,Z2646,Z2646⟩,⟨Z3310,Z7538,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z4761 u8 8),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u121 Z2106 121),(R Z5671 u100 100),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 Z2860 52),Z6906,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z343,Z3841,Z343,Z343⟩,⟨Z1351,(R Z5020 u100 100),Z1351,Z1351⟩,⟨(R u101 Z2311 101),Z5961,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z7094,Z3052,Z3052⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4180,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1504,(R Z5156 u100 100),Z1504,Z1504⟩,⟨Z2464,(R (R Z6308 u16 16) u80 80),Z2464,Z2464⟩,⟨Z3257,Z7383,Z3257,Z3257⟩⟩,⟨⟨Z768,Z4536,Z768,Z768⟩,⟨(R Z1654 u88 88),Z5403,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u52 Z2663 52),Z6717,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3352,Z7740,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R (R (R Z4803 u8 8) u86 86) u100 100),Z1148,Z1148⟩,⟨(R u108 Z2147 108),Z5751,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2917 57),(R (R Z6943 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1383 91),Z5075,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2351 u38 38),Z6026,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3143 121),Z7174,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,(R Z4276 u100 100),Z647,Z647⟩,⟨Z1524,Z5191,Z1524,Z1524⟩,⟨Z2541,(R (R Z6338 u16 16) u80 80),Z2541,Z2541⟩,⟨Z3274,(R (R Z7443 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z883,(R Z4588 u100 100),Z883,Z883⟩,⟨(R Z1734 u38 38),(R Z5431 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2732 101),Z6754,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3539,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z4668,Z933,Z933⟩,⟨(R u52 Z1828 52),(R Z5473 u86 86),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2784,Z6795,Z2784,Z2784⟩⟩,⟨⟨Z188,Z3752,Z188,Z188⟩,⟨(R u24 Z1210 24),(R (R Z4867 u8 8) u100 100),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u108 Z2203 108),(R Z5786 u100 100),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2947 57),Z7022,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,(R Z4032 u8 8),Z499,Z499⟩,⟨(R u91 Z1421 91),(R Z5101 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z6113,Z2392,Z2392⟩,⟨Z3188,Z7246,Z3188,Z3188⟩⟩,⟨⟨Z691,(R Z4384 u100 100),Z691,Z691⟩,⟨(R u27 Z1558 27),(R Z5318 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2591 u116 116),Z6384,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3298,(R (R Z7487 u16 16) u80 80),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1001 24),Z4728,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 Z2057 104),(R Z5506 u86 86),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2833,Z6854,Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z3818,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4976,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5863,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z2980 121),(R (R Z7071 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4116,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1475 85),Z5143,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2427,(R (R Z6234 u16 16) u80 80),Z2427,Z2427⟩,⟨Z3207,(R (R Z7301 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R Z721 u80 80),(R Z4476 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1596 91),(R Z5377 u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2651 52),Z6590,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3315,Z7564,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4766 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2122,(R Z5714 u100 100),Z2122,Z2122⟩,⟨(R u52 (R u24 Z2866 24) 52),Z6915,(R u52 (R u24 Z2866 24) 52),(R u52 (R u24 Z2866 24) 52)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3860,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1355,Z5051,Z1355,Z1355⟩,⟨(R u101 Z2320 101),(R (R Z5970 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u108 Z3097 108),Z7131,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z605,(R Z4216 u100 100),Z605,Z605⟩,⟨Z1508,Z5172,Z1508,Z1508⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z6312 u16 16) u80 80),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3262,(R (R Z7402 u16 16) u80 80),Z3262,Z3262⟩⟩,⟨⟨(R Z773 u80 80),Z4552,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5407,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u52 Z2667 52),Z6725,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3373,Z7761,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1157 24),(R (R Z4807 u8 8) u86 86),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u108 Z2154 108),(R Z5759 u100 100),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2931 121),Z6949,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),Z5079,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,(R (R Z6044 u16 16) u80 80),Z2356,Z2356⟩,⟨Z3155,Z7185,Z3155,Z3155⟩⟩,⟨⟨Z660,Z4292,Z660,Z660⟩,⟨Z1529,(R Z5213 u86 86),Z1529,Z1529⟩,⟨(R u52 Z2552 52),(R (R Z6342 u16 16) u80 80),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3278,(R (R Z7450 u16 16) u80 80),Z3278,Z3278⟩⟩,⟨⟨Z901,Z4604,Z901,Z901⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5443 u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u101 Z2740 101),Z6761,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4684,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R Z5480 u86 86),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6803,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z192 u100 100),Z3762,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 Z1219 24),(R Z4887 u8 8),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2252 108),Z5803,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2951 57),Z7034,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z506,(R Z4048 u8 8),Z506,Z506⟩,⟨(R u91 Z1425 91),Z5112,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2403,(R (R Z6173 u16 16) u80 80),Z2403,Z2403⟩,⟨Z3195,Z7255,Z3195,Z3195⟩⟩,⟨⟨Z703,Z4412,Z703,Z703⟩,⟨(R u27 Z1565 27),(R Z5326 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2600 52),Z6509,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3302,Z7516,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R (R Z4741 u8 8) u100 100),Z1018,Z1018⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),Z5587,(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,⟨Z2839,Z6872,Z2839,Z2839⟩⟩,⟨⟨Z317,Z3823,Z317,Z317⟩,⟨Z1324,(R Z4981 u100 100),Z1324,Z1324⟩,⟨(R u37 Z2278 37),Z5871,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7077 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4144,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1483,Z5147,Z1483,Z1483⟩,⟨(R Z2433 u103 103),Z6249,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3219,(R (R Z7306 u16 16) u80 80),Z3219,Z3219⟩⟩,⟨⟨Z740,Z4500,Z740,Z740⟩,⟨Z1606,(R Z5381 u100 100),Z1606,Z1606⟩,⟨(R u52 Z2655 52),Z6664,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3321,Z7694,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1109 24),(R Z4790 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2135,Z5735,Z2135,Z2135⟩,⟨(R u24 Z2874 24),Z6926,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u104 Z386 104),Z3866,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u27 Z1365 27),Z5057,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2332,Z5974,Z2332,Z2332⟩,⟨(R u57 Z3110 57),Z7139,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4232,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1512,Z5179,Z1512,Z1512⟩,⟨(R u57 Z2490 57),(R (R Z6325 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3266,(R (R Z7409 u16 16) u80 80),Z3266,Z3266⟩⟩,⟨⟨(R u1 Z833 1),(R Z4564 u100 100),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5411,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2673 52),Z6730,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3380,Z7794,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z161,Z3715,Z161,Z161⟩,⟨(R u85 Z1187 85),(R (R Z4811 u8 8) u86 86),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2158 108),(R Z5772 u100 100),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2935 121),Z6982,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z472,(R Z3980 u8 8),Z472,Z472⟩,⟨(R u91 Z1392 91),Z5083,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,Z6066,Z2367,Z2367⟩,⟨Z3172,(R (R Z7192 u16 16) u80 80),Z3172,Z3172⟩⟩,⟨⟨(R Z669 u69 69),Z4308,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1536,(R Z5221 u86 86),Z1536,Z1536⟩,⟨(R u52 Z2557 52),(R (R Z6346 u16 16) u80 80),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3282,(R (R Z7456 u16 16) u80 80),Z3282,Z3282⟩⟩,⟨⟨Z907,Z4620,Z907,Z907⟩,⟨Z1765,(R Z5452 u86 86),Z1765,Z1765⟩,⟨Z2753,Z6770,Z2753,Z2753⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z918,Z4640,Z918,Z918⟩,⟨Z1791,(R Z5463 u86 86),Z1791,Z1791⟩,⟨(R Z2774 u38 38),(R (R Z6783 u16 16) u80 80),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z167 u8 8),Z3724,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1194,(R Z4853 u8 8),Z1194,Z1194⟩,⟨Z2181,(R Z5778 u100 100),Z2181,Z2181⟩,⟨(R u121 Z2940 121),Z6996,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z485,(R Z4004 u8 8),Z485,Z485⟩,⟨(R u27 Z1397 27),(R Z5090 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2377 u102 102),Z6098,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3180,(R (R Z7200 u16 16) u80 80),Z3180,Z3180⟩⟩,⟨⟨Z678,(R Z4328 u86 86),Z678,Z678⟩,⟨(R Z1547 u86 86),Z5299,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2584,Z6362,Z2584,Z2584⟩,⟨Z3291,(R (R Z7476 u16 16) u80 80),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),Z4704,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z5490 u86 86),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2824,Z6843,Z2824,Z2824⟩⟩,⟨⟨Z247,Z3805,Z247,Z247⟩,⟨Z1254,(R Z4900 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2261 108),Z5848,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2973 121),Z7047,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z511,(R Z4084 u100 100),Z511,Z511⟩,⟨(R u91 Z1430 91),Z5127,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,Z6180,Z2411,Z2411⟩,⟨Z3200,Z7285,Z3200,Z3200⟩⟩,⟨⟨Z714,Z4448,Z714,Z714⟩,⟨(R u91 Z1580 91),Z5369,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2642 u116 116),Z6558,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3307,Z7529,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4757 u8 8),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u121 Z2096 121),(R Z5616 u100 100),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2856 u103 103),Z6895,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z331,Z3835,Z331,Z331⟩,⟨Z1345,Z5011,Z1345,Z1345⟩,⟨(R u101 Z2304 101),Z5930,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7089,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z579,Z4164,Z579,Z579⟩,⟨Z1501,(R Z5153 u100 100),Z1501,Z1501⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R Z6296 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3245,Z7356,Z3245,Z3245⟩⟩,⟨⟨Z764,Z4524,Z764,Z764⟩,⟨Z1636,Z5400,Z1636,Z1636⟩,⟨(R u52 Z2660 52),Z6714,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3339,Z7736,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z4798 u8 8),Z1114,Z1114⟩,⟨(R Z2143 u44 44),Z5748,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u104 Z2899 104),(R (R Z6937 u16 16) u80 80),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z411 1),Z3876,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1380 91),Z5072,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,Z6005,Z2345,Z2345⟩,⟨(R u121 Z3137 121),Z7161,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z643,(R Z4256 u86 86),Z643,Z643⟩,⟨Z1519,Z5187,Z1519,Z1519⟩,⟨(R u121 Z2525 121),(R (R Z6330 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3271,(R (R Z7439 u16 16) u80 80),Z3271,Z3271⟩⟩,⟨⟨(R u65 Z866 65),(R Z4584 u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨(R u37 Z2714 37),(R (R Z6749 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3388,Z7852,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z930 u86 86),Z4656,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1815 u100 100),(R (R Z5470 u86 86) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2779 u38 38),(R (R Z6790 u16 16) u80 80),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z178,Z3747,Z178,Z178⟩,⟨(R u24 Z1205 24),(R Z4857 u8 8),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u108 Z2197 108),(R Z5783 u100 100),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2944 121),Z7003,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z495,(R Z4020 u8 8),Z495,Z495⟩,⟨(R u27 Z1401 27),(R Z5098 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,(R (R Z6110 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3184,Z7212,Z3184,Z3184⟩⟩,⟨⟨Z688,(R Z4356 u86 86),Z688,Z688⟩,⟨(R Z1551 u86 86),(R Z5315 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2588 u116 116),Z6378,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3295,(R (R Z7481 u16 16) u80 80),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨(R u91 Z980 91),Z4716,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),(R Z5503 u86 86),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2829,Z6850,Z2829,Z2829⟩⟩,⟨⟨(R Z272 u38 38),Z3814,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4905,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5853,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z2977 121),(R (R Z7053 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4104,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1470,Z5139,Z1470,Z1470⟩,⟨Z2420,Z6222,Z2420,Z2420⟩,⟨Z3204,(R (R Z7296 u16 16) u80 80),Z3204,Z3204⟩⟩,⟨⟨(R Z718 u80 80),Z4464,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1590 91),(R Z5373 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2648 52),Z6568,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3311,Z7552,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4762 u8 8),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u121 Z2109 121),Z5696,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2861,Z6907,Z2861,Z2861⟩⟩,⟨⟨(R Z347 u69 69),Z3854,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1352,Z5025,Z1352,Z1352⟩,⟨(R u101 Z2313 101),Z5962,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3075 u44 44),Z7119,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z593,Z4184,Z593,Z593⟩,⟨Z1505,Z5159,Z1505,Z1505⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z6309 u16 16) u80 80),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3258,Z7395,Z3258,Z3258⟩⟩,⟨⟨Z770,Z4540,Z770,Z770⟩,⟨(R Z1655 u80 80),Z5404,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2664 52),Z6720,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3353,Z7754,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3666,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),(R (R Z4804 u8 8) u86 86),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2148,Z5752,Z2148,Z2148⟩,⟨(R u57 Z2924 57),(R (R Z6944 u16 16) u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1384 91),Z5076,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),Z6028,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3144 121),Z7177,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z648,Z4280,Z648,Z648⟩,⟨Z1525,(R Z5193 u86 86),Z1525,Z1525⟩,⟨(R u52 Z2542 52),(R (R Z6339 u16 16) u80 80),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3275,(R (R Z7444 u16 16) u80 80),Z3275,Z3275⟩⟩,⟨⟨Z894,Z4592,Z894,Z894⟩,⟨(R Z1735 u38 38),(R Z5432 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2734 101),Z6755,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z934 u86 86),Z4672,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u52 Z1834 52),(R Z5474 u86 86),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2790,Z6796,Z2790,Z2790⟩⟩,⟨⟨(R Z189 u100 100),Z3754,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z1212 24),(R Z4869 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u108 Z2205 108),(R Z5787 u100 100),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2948 57),Z7024,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z501,(R Z4036 u8 8),Z501,Z501⟩,⟨(R u91 Z1422 91),Z5104,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2395,Z6125,Z2395,Z2395⟩,⟨Z3192,Z7248,Z3192,Z3192⟩⟩,⟨⟨(R Z694 u16 16),Z4388,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1559 27),(R Z5321 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2592,Z6390,Z2592,Z2592⟩,⟨Z3299,(R (R Z7488 u16 16) u80 80),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 (R u24 Z1002 24) 52),Z4731,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),(R Z5507 u86 86),(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2058 u100 100) u102 102) u103 103) 104)⟩,⟨Z2834,Z6855,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),Z3820,(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4977,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5865,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z2981 121),(R (R Z7072 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4120,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1476,Z5144,Z1476,Z1476⟩,⟨(R Z2429 u103 103),(R (R Z6235 u16 16) u80 80),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3208,(R (R Z7302 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R Z723 u80 80),Z4480,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1597 91),(R Z5378 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2652 52),Z6600,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3316,Z7565,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1106 24),(R Z4767 u8 8),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2124,(R Z5715 u100 100),Z2124,Z2124⟩,⟨(R u24 Z2868 24),(R (R Z6917 u16 16) u80 80),(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3861,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1356,Z5052,Z1356,Z1356⟩,⟨(R u101 Z2322 101),(R (R Z5971 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3100 u116 116),Z7134,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u108 Z606 108),Z4220,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1509,Z5175,Z1509,Z1509⟩,⟨(R u108 Z2473 108),(R (R Z6313 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3263,(R (R Z7405 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R Z774 u80 80),(R Z4556 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5408,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2669 52),Z6726,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3375,Z7767,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1158 24),(R (R Z4808 u8 8) u86 86),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2155 108),(R Z5760 u100 100),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2932 121),Z6950,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z455,Z3887,Z455,Z455⟩,⟨(R u91 Z1389 91),Z5080,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z6046,Z2361,Z2361⟩,⟨Z3158,Z7186,Z3158,Z3158⟩⟩,⟨⟨(R Z665 u69 69),Z4296,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1530,(R Z5214 u86 86),Z1530,Z1530⟩,⟨(R u52 Z2553 52),(R (R Z6343 u16 16) u80 80),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3279,(R (R Z7451 u16 16) u80 80),Z3279,Z3279⟩⟩,⟨⟨Z904,Z4608,Z904,Z904⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5445 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6763,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4688,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5481 u86 86),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6804,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z193 u100 100),Z3763,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z4888 u8 8),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u108 Z2253 108),Z5805,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2952 57),Z7035,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z507,Z4052,Z507,Z507⟩,⟨(R u91 Z1426 91),Z5115,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2404,(R (R Z6174 u16 16) u80 80),Z2404,Z2404⟩,⟨Z3196,Z7259,Z3196,Z3196⟩⟩,⟨⟨Z704,Z4424,Z704,Z704⟩,⟨(R u27 Z1566 27),Z5361,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2620,Z6512,Z2620,Z2620⟩,⟨Z3303,Z7519,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3599,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,(R Z4752 u8 8),Z1029,Z1029⟩,⟨(R u104 (R (R Z2063 u100 100) u102 102) 104),Z5596,(R u104 (R (R Z2063 u100 100) u102 102) 104),(R u104 (R (R Z2063 u100 100) u102 102) 104)⟩,⟨Z2841,Z6875,Z2841,Z2841⟩⟩,⟨⟨(R Z322 u8 8),Z3824,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1329,Z5003,Z1329,Z1329⟩,⟨(R u37 Z2281 37),Z5872,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7079 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4148,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1487 85),(R Z5148 u100 100),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2434 u103 103),Z6254,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3232,Z7310,Z3232,Z3232⟩⟩,⟨⟨Z742,Z4504,Z742,Z742⟩,⟨(R u24 Z1608 24),Z5384,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u52 Z2656 52),Z6672,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3322,Z7695,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1110 24),(R Z4793 u8 8),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2136,Z5736,Z2136,Z2136⟩,⟨(R u52 (R u24 Z2877 24) 52),Z6927,(R u52 (R u24 Z2877 24) 52),(R u52 (R u24 Z2877 24) 52)⟩⟩,⟨⟨(R u104 Z392 104),Z3868,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u27 Z1372 27),Z5062,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2335,Z5985,Z2335,Z2335⟩,⟨(R u57 Z3112 57),Z7140,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,Z4240,Z618,Z618⟩,⟨Z1513,Z5180,Z1513,Z1513⟩,⟨(R u57 Z2493 57),(R (R Z6326 u16 16) u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3267,(R (R Z7410 u16 16) u80 80),Z3267,Z3267⟩⟩,⟨⟨(R u1 Z840 1),(R Z4568 u100 100),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5412,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2700,(R (R Z6733 u16 16) u80 80),Z2700,Z2700⟩,⟨Z3382,Z7795,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3716,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1188 85),(R (R Z4812 u8 8) u86 86),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2159 108),(R Z5773 u100 100),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2936 121),Z6983,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z475,(R Z3984 u8 8),Z475,Z475⟩,⟨(R u91 Z1393 91),Z5084,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,Z6068,Z2368,Z2368⟩,⟨Z3173,(R (R Z7193 u16 16) u80 80),Z3173,Z3173⟩⟩,⟨⟨(R Z670 u69 69),Z4312,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1538,Z5266,Z1538,Z1538⟩,⟨Z2560,(R (R Z6347 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3283,(R (R Z7458 u16 16) u80 80),Z3283,Z3283⟩⟩,⟨⟨Z908,Z4624,Z908,Z908⟩,⟨Z1773,(R Z5453 u86 86),Z1773,Z1773⟩,⟨Z2758,Z6776,Z2758,Z2758⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3483,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z4644,Z924,Z924⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5465 u86 86) u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2776 u38 38),(R (R Z6784 u16 16) u80 80),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z172,Z3742,Z172,Z172⟩,⟨(R Z1199 u88 88),(R Z4854 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2193 u44 44),(R Z5779 u100 100),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2941 121),Z6998,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z486,(R Z4008 u8 8),Z486,Z486⟩,⟨(R u27 Z1398 27),(R (R Z5092 u86 86) u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),Z6100,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3181,(R (R Z7201 u16 16) u80 80),Z3181,Z3181⟩⟩,⟨⟨Z679,(R (R Z4332 u86 86) u100 100),Z679,Z679⟩,⟨(R Z1548 u86 86),Z5301,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2585,Z6364,Z2585,Z2585⟩,⟨Z3292,(R (R Z7477 u16 16) u80 80),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z4705,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),(R Z5492 u86 86),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2826,Z6845,Z2826,Z2826⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3810,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4901 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),Z5850,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2974 121),Z7048,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4088,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1446,Z5134,Z1446,Z1446⟩,⟨Z2412,Z6189,Z2412,Z2412⟩,⟨Z3201,Z7290,Z3201,Z3201⟩⟩,⟨⟨Z715,Z4452,Z715,Z715⟩,⟨(R u91 Z1584 91),Z5370,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2644 u116 116),Z6560,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3308,Z7533,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R (R Z4758 u8 8) u100 100),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u121 Z2100 121),Z5621,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2858 u103 103),Z6901,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z332,Z3837,Z332,Z332⟩,⟨Z1347,(R Z5014 u100 100),Z1347,Z1347⟩,⟨(R u101 Z2307 101),Z5954,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7090,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4168,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1502,(R Z5154 u100 100),Z1502,Z1502⟩,⟨(R u108 Z2462 108),(R (R Z6305 u16 16) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3246,Z7359,Z3246,Z3246⟩⟩,⟨⟨Z765,Z4528,Z765,Z765⟩,⟨Z1645,Z5401,Z1645,Z1645⟩,⟨(R u52 Z2661 52),Z6715,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3341,Z7738,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,(R (R Z4801 u8 8) u86 86),Z1115,Z1115⟩,⟨(R u108 Z2144 108),Z5749,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6940 u16 16) u80 80),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1381 91),(R Z5073 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,Z6007,Z2348,Z2348⟩,⟨(R u121 Z3138 121),Z7171,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z644,Z4264,Z644,Z644⟩,⟨Z1520,Z5188,Z1520,Z1520⟩,⟨(R u121 Z2529 121),(R (R Z6332 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3272,(R (R Z7441 u16 16) u80 80),Z3272,Z3272⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4585 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1726,Z5417,Z1726,Z1726⟩,⟨(R Z2722 u21 21),Z6750,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z931 u86 86),Z4660,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u52 Z1821 52),(R (R Z5471 u86 86) u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2780,(R (R Z6791 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z181,Z3749,Z181,Z181⟩,⟨(R u24 Z1206 24),(R Z4858 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2198 108),(R Z5784 u100 100),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2945 121),Z7006,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z497,(R Z4024 u8 8),Z497,Z497⟩,⟨(R u27 Z1403 27),(R Z5099 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,(R (R Z6111 u16 16) u80 80),Z2388,Z2388⟩,⟨Z3186,Z7238,Z3186,Z3186⟩⟩,⟨⟨Z689,(R Z4360 u86 86),Z689,Z689⟩,⟨(R Z1552 u86 86),(R Z5316 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2589 u116 116),Z6380,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3296,(R (R Z7482 u16 16) u80 80),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z982 91),Z4720,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),(R Z5504 u86 86),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2830,Z6851,Z2830,Z2830⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3816,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4910,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5854,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 Z2978 121),Z7062,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4108,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1472 u21 21),Z5141,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2421,Z6224,Z2421,Z2421⟩,⟨Z3205,(R (R Z7297 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R Z719 u80 80),Z4468,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1591 91),(R Z5375 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2649 52),Z6577,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3313,Z7554,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z4763 u8 8),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨Z2112,(R Z5710 u100 100),Z2112,Z2112⟩,⟨(R u24 Z2863 24),Z6908,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3858,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1353,Z5040,Z1353,Z1353⟩,⟨(R u101 Z2316 101),Z5965,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u108 Z3090 108),Z7122,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4188,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1506,Z5165,Z1506,Z1506⟩,⟨(R u108 Z2467 108),(R (R Z6310 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3259,(R (R Z7400 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R Z771 u80 80),Z4544,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5405,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u52 Z2665 52),Z6721,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3359,Z7756,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),(R (R Z4805 u8 8) u86 86),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2150,(R Z5756 u100 100),Z2150,Z2150⟩,⟨(R u57 Z2929 57),(R (R Z6945 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),Z5077,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),Z6034,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3149 121),Z7178,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z654,Z4284,Z654,Z654⟩,⟨Z1526,Z5202,Z1526,Z1526⟩,⟨(R u52 Z2544 52),(R (R Z6340 u16 16) u80 80),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3276,(R (R Z7447 u16 16) u80 80),Z3276,Z3276⟩⟩,⟨⟨Z896,Z4596,Z896,Z896⟩,⟨(R Z1737 u38 38),(R Z5437 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6758,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z935 u86 86),Z4676,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5478 u86 86),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2800 u102 102),Z6800,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z190 u100 100),Z3756,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1214 24),(R Z4874 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2222,(R Z5788 u100 100),Z2222,Z2222⟩,⟨(R u57 Z2949 57),Z7025,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z504,(R Z4040 u8 8),Z504,Z504⟩,⟨(R u91 Z1423 91),(R Z5105 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,Z6129,Z2398,Z2398⟩,⟨Z3193,Z7251,Z3193,Z3193⟩⟩,⟨⟨(R Z697 u16 16),Z4400,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u27 Z1560 27),(R Z5323 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2593 u116 116),Z6494,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3300,Z7512,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z1005 52),Z4732,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104),(R Z5508 u86 86),(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u100 100) u102 102) u103 103) 104)⟩,⟨Z2836,Z6869,Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z3821,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨Z1307,Z4978,Z1307,Z1307⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5869,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z2982 121),(R (R Z7073 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4128,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1481 85),Z5145,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2430 u103 103),(R (R Z6236 u16 16) u80 80),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3210,(R (R Z7304 u16 16) u80 80),Z3210,Z3210⟩⟩,⟨⟨Z724,Z4488,Z724,Z724⟩,⟨(R u91 Z1598 91),(R Z5379 u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2653 52),Z6656,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3317,Z7688,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3637,Z87,Z87⟩,⟨(R u24 Z1107 24),(R (R Z4784 u8 8) u86 86),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2126,(R Z5716 u100 100),Z2126,Z2126⟩,⟨(R u52 Z2870 52),Z6921,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z380,Z3863,Z380,Z380⟩,⟨Z1357,Z5053,Z1357,Z1357⟩,⟨Z2325,(R (R Z5972 u16 16) u80 80),Z2325,Z2325⟩,⟨Z3105,Z7135,Z3105,Z3105⟩⟩,⟨⟨(R u108 Z607 108),Z4224,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1510,Z5176,Z1510,Z1510⟩,⟨(R u104 Z2475 104),(R (R Z6314 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3264,(R (R Z7406 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R Z775 u80 80),(R Z4560 u100 100),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5409,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2670 52),Z6728,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3376,Z7782,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨(R Z1174 u21 21),(R (R Z4809 u8 8) u86 86),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2156 108),(R Z5767 u100 100),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2933 121),Z6953,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z459,Z3888,Z459,Z459⟩,⟨(R u91 Z1390 91),Z5081,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,Z6062,Z2362,Z2362⟩,⟨Z3160,(R (R Z7188 u16 16) u80 80),Z3160,Z3160⟩⟩,⟨⟨(R Z666 u69 69),Z4300,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1532,(R Z5215 u86 86),Z1532,Z1532⟩,⟨(R u52 Z2554 52),(R (R Z6344 u16 16) u80 80),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3280,(R (R Z7452 u16 16) u80 80),Z3280,Z3280⟩⟩,⟨⟨Z905,Z4612,Z905,Z905⟩,⟨(R Z1762 u100 100),(R Z5450 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6764 u16 16) u80 80),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z4692,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),(R Z5485 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6805,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3784,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z4892 u8 8),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u108 Z2255 108),Z5811,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2953 57),Z7036,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z508,Z4060,Z508,Z508⟩,⟨(R u91 Z1427 91),Z5116,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2406,(R (R Z6175 u16 16) u80 80),Z2406,Z2406⟩,⟨Z3197,Z7262,Z3197,Z3197⟩⟩,⟨⟨Z705,Z4428,Z705,Z705⟩,⟨(R u27 Z1570 27),(R Z5363 u100 100),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,Z6534,Z2632,Z2632⟩,⟨Z3304,Z7525,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1036 u88 88),(R (R Z4753 u8 8) u86 86),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u57 Z2067 57),Z5599,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,Z6882,Z2847,Z2847⟩⟩,⟨⟨(R Z323 u8 8),Z3825,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1330,Z5005,Z1330,Z1330⟩,⟨(R u37 Z2285 37),Z5874,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7080 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z560,(R Z4152 u100 100),Z560,Z560⟩,⟨(R u85 Z1493 85),(R Z5150 u100 100),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2435,Z6272,Z2435,Z2435⟩,⟨Z3233,Z7343,Z3233,Z3233⟩⟩,⟨⟨(R Z747 u16 16),Z4512,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u24 Z1617 24),Z5386,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u52 Z2657 52),Z6702,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3326,Z7696,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),(R Z4795 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2137,Z5737,Z2137,Z2137⟩,⟨Z2887,(R (R Z6932 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3873,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u27 Z1377 27),Z5065,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2336,Z5986,Z2336,Z2336⟩,⟨(R u57 Z3118 57),Z7142,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,Z4244,Z621,Z621⟩,⟨Z1514,Z5181,Z1514,Z1514⟩,⟨(R u121 Z2516 121),(R (R Z6327 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3268,(R (R Z7434 u16 16) u80 80),Z3268,Z3268⟩⟩,⟨⟨(R Z852 u21 21),(R Z4572 u100 100),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5413,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2703 37),Z6742,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3384,Z7796,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3718,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1189 85),(R Z4844 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2160,(R Z5774 u100 100),Z2160,Z2160⟩,⟨(R u121 Z2937 121),Z6986,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z478,(R Z3988 u8 8),Z478,Z478⟩,⟨Z1394,Z5085,Z1394,Z1394⟩,⟨Z2371,Z6078,Z2371,Z2371⟩,⟨Z3174,(R (R Z7196 u16 16) u80 80),Z3174,Z3174⟩⟩,⟨⟨Z671,(R Z4316 u86 86),Z671,Z671⟩,⟨Z1539,(R Z5273 u100 100),Z1539,Z1539⟩,⟨Z2573,(R (R Z6348 u16 16) u80 80),Z2573,Z2573⟩,⟨Z3284,(R (R Z7459 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨Z909,Z4628,Z909,Z909⟩,⟨Z1786,(R Z5460 u86 86),Z1786,Z1786⟩,⟨Z2766,Z6778,Z2766,Z2766⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z925,Z4648,Z925,Z925⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5467 u86 86) u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2777 u38 38),(R (R Z6787 u16 16) u80 80),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z173,Z3743,Z173,Z173⟩,⟨(R u24 Z1202 24),(R Z4855 u8 8),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2194 u44 44),(R Z5780 u100 100),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2942 121),Z6999,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z488,(R (R Z4012 u8 8) u100 100),Z488,Z488⟩,⟨(R u27 Z1399 27),(R Z5093 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2380 u102 102),Z6105,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3182,Z7204,Z3182,Z3182⟩⟩,⟨⟨Z680,(R Z4348 u86 86),Z680,Z680⟩,⟨Z1549,Z5302,Z1549,Z1549⟩,⟨Z2586,Z6365,Z2586,Z2586⟩,⟨Z3293,(R (R Z7478 u16 16) u80 80),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),Z4708,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),(R Z5493 u86 86),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2827,Z6846,Z2827,Z2827⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3811,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4902 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2265 108),Z5851,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2975 121),Z7050,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4096,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,Z5136,Z1447,Z1447⟩,⟨Z2414,Z6194,Z2414,Z2414⟩,⟨Z3202,Z7292,Z3202,Z3202⟩⟩,⟨⟨Z716,Z4456,Z716,Z716⟩,⟨(R u91 Z1585 91),Z5371,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2645 u116 116),Z6562,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3309,Z7536,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1083 85),(R Z4759 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u121 Z2102 121),Z5661,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2859,(R (R Z6902 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z334,Z3839,Z334,Z334⟩,⟨Z1350,(R Z5017 u100 100),Z1350,Z1350⟩,⟨(R u101 Z2310 101),Z5956,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7092,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4176,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1503,(R Z5155 u100 100),Z1503,Z1503⟩,⟨(R u104 Z2463 104),(R (R Z6306 u16 16) u80 80),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3251,Z7367,Z3251,Z3251⟩⟩,⟨⟨Z766,Z4532,Z766,Z766⟩,⟨(R (R Z1653 u80 80) u88 88),Z5402,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u52 Z2662 52),(R (R Z6716 u16 16) u80 80),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3351,Z7739,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1120 u21 21),(R (R Z4802 u8 8) u86 86),(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u108 Z2145 108),Z5750,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2915 57),(R (R Z6941 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1382 91),Z5074,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2350 u38 38),Z6018,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3142 121),(R (R Z7173 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z645,Z4272,Z645,Z645⟩,⟨Z1521,Z5190,Z1521,Z1521⟩,⟨Z2537,(R (R Z6337 u16 16) u80 80),Z2537,Z2537⟩,⟨Z3273,(R (R Z7442 u16 16) u80 80),Z3273,Z3273⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4587 u100 100),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1733 u38 38),(R (R Z5421 u86 86) u100 100),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 Z2729 101),Z6753,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3527,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z932 u86 86),Z4664,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1822,(R (R Z5472 u86 86) u100 100),Z1822,Z1822⟩,⟨Z2781,(R (R Z6792 u16 16) u80 80),Z2781,Z2781⟩⟩,⟨⟨Z184,Z3750,Z184,Z184⟩,⟨(R u24 Z1208 24),(R (R Z4866 u8 8) u100 100),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 Z2201 108),(R Z5785 u100 100),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2946,Z7007,Z2946,Z2946⟩⟩,⟨⟨Z498,(R Z4028 u8 8),Z498,Z498⟩,⟨(R u27 Z1404 27),(R Z5100 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,(R (R Z6112 u16 16) u80 80),Z2389,Z2389⟩,⟨Z3187,Z7242,Z3187,Z3187⟩⟩,⟨⟨Z690,(R Z4364 u86 86),Z690,Z690⟩,⟨(R u27 Z1554 27),(R (R Z5317 u86 86) u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2590 u116 116),Z6382,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3297,(R (R Z7486 u16 16) u80 80),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z4724,Z989,Z989⟩,⟨(R u37 Z1974 37),(R Z5505 u86 86),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2831,Z6853,Z2831,Z2831⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3817,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4911 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2272 108),Z5857,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2979 121),(R (R Z7068 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4112,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1473 u21 21),Z5142,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2424,(R (R Z6233 u16 16) u80 80),Z2424,Z2424⟩,⟨Z3206,(R (R Z7298 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R Z720 u80 80),Z4472,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1592 91),(R Z5376 u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2650 52),Z6580,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3314,Z7556,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z4765 u8 8),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨Z2117,(R Z5713 u100 100),Z2117,Z2117⟩,⟨(R u52 Z2864 52),Z6911,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3859,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1354,Z5041,Z1354,Z1354⟩,⟨(R u101 Z2317 101),(R (R Z5969 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u108 Z3094 108),Z7128,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4204,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1507,Z5171,Z1507,Z1507⟩,⟨(R u104 Z2469 104),(R (R Z6311 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3260,(R (R Z7401 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z772 u80 80),Z4548,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5406,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u52 Z2666 52),Z6722,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3372,Z7757,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1156 24),(R (R Z4806 u8 8) u86 86),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2152,(R Z5757 u100 100),Z2152,Z2152⟩,⟨(R u121 Z2930 121),Z6948,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1387 91),(R Z5078 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),(R (R Z6042 u16 16) u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3150 121),Z7182,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z656,Z4288,Z656,Z656⟩,⟨Z1527,(R Z5211 u86 86),Z1527,Z1527⟩,⟨Z2548,(R (R Z6341 u16 16) u80 80),Z2548,Z2548⟩,⟨Z3277,(R (R Z7448 u16 16) u80 80),Z3277,Z3277⟩⟩,⟨⟨Z898,Z4600,Z898,Z898⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5441 u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u101 Z2738 101),Z6759,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z4680,Z936,Z936⟩,⟨(R u37 Z1880 37),(R Z5479 u86 86),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6801,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z191 u100 100),Z3757,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z1216 24),(R Z4886 u8 8),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u108 Z2250 108),Z5796,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2950 57),Z7026,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z505,(R Z4044 u8 8),Z505,Z505⟩,⟨(R u91 Z1424 91),Z5111,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z6158,Z2401,Z2401⟩,⟨Z3194,Z7254,Z3194,Z3194⟩⟩,⟨⟨Z702,Z4408,Z702,Z702⟩,⟨(R u27 Z1564 27),(R Z5325 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z6497,Z2594,Z2594⟩,⟨Z3301,Z7513,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R (R Z4736 u8 8) u86 86),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104),(R Z5550 u100 100),(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u100 100) u102 102) u103 103) 104)⟩,⟨Z2837,Z6871,Z2837,Z2837⟩⟩,⟨⟨Z300,Z3822,Z300,Z300⟩,⟨Z1319,Z4980,Z1319,Z1319⟩,⟨Z2276,Z5870,Z2276,Z2276⟩,⟨Z2998,(R (R Z7076 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z555 91),Z4140,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1482 85),Z5146,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2432 u103 103),Z6237,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3211,(R (R Z7305 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z739,Z4492,Z739,Z739⟩,⟨Z1603,(R Z5380 u100 100),Z1603,Z1603⟩,⟨(R u52 Z2654 52),Z6662,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3319,Z7691,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R u24 Z1108 24),(R Z4788 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2134,Z5734,Z2134,Z2134⟩,⟨(R u52 (R u24 Z2872 24) 52),Z6922,(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨(R u104 Z383 104),Z3864,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1358,Z5056,Z1358,Z1358⟩,⟨Z2329,Z5973,Z2329,Z2329⟩,⟨(R u57 Z3106 57),Z7136,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4228,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1511,Z5177,Z1511,Z1511⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z6316 u16 16) u80 80),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3265,(R (R Z7408 u16 16) u80 80),Z3265,Z3265⟩⟩,⟨⟨Z830,(R Z4563 u100 100),Z830,Z830⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5410,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2672 52),Z6729,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3378,Z7788,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨(R u85 Z1186 85),(R (R Z4810 u8 8) u86 86),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2157 108),(R Z5771 u100 100),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2934 121),Z6956,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z471,(R Z3976 u8 8),Z471,Z471⟩,⟨(R u91 Z1391 91),Z5082,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,Z6064,Z2365,Z2365⟩,⟨Z3166,(R (R Z7191 u16 16) u80 80),Z3166,Z3166⟩⟩,⟨⟨(R Z668 u69 69),Z4304,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1533,(R Z5219 u86 86),Z1533,Z1533⟩,⟨(R u52 Z2555 52),(R (R Z6345 u16 16) u80 80),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3281,(R (R Z7455 u16 16) u80 80),Z3281,Z3281⟩⟩,⟨⟨Z906,Z4616,Z906,Z906⟩,⟨(R Z1763 u102 102),(R Z5451 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6769,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z4696,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),(R Z5487 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,Z6830,Z2806,Z2806⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3789,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4894 u8 8),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2256 108),Z5841,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2955 57),Z7037,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z509,Z4072,Z509,Z509⟩,⟨(R u91 Z1428 91),(R Z5117 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2408,(R (R Z6176 u16 16) u80 80),Z2408,Z2408⟩,⟨Z3198,Z7264,Z3198,Z3198⟩⟩,⟨⟨Z706,(R Z4432 u100 100),Z706,Z706⟩,⟨(R u27 Z1571 27),Z5366,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,Z6546,Z2639,Z2639⟩,⟨Z3305,Z7526,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3603,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4754 u8 8),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z2086,Z5602,Z2086,Z2086⟩,⟨(R Z2853 u103 103),Z6883,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z324 u8 8),Z3830,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1331,Z5008,Z1331,Z1331⟩,⟨(R u37 Z2290 37),(R (R Z5894 u16 16) u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7081 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,⟨Z1496,(R Z5151 u100 100),Z1496,Z1496⟩,⟨Z2438,(R (R Z6293 u16 16) u80 80),Z2438,Z2438⟩,⟨Z3234,Z7347,Z3234,Z3234⟩⟩,⟨⟨(R Z749 u16 16),(R Z4516 u100 100),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u24 Z1621 24),Z5397,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u52 Z2658 52),Z6705,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3327,Z7699,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,(R Z4796 u8 8),Z1112,Z1112⟩,⟨(R Z2138 u44 44),Z5739,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u104 Z2888 104),(R (R Z6935 u16 16) u80 80),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,⟨(R u91 Z1378 91),Z5066,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,Z5990,Z2341,Z2341⟩,⟨(R u121 Z3132 121),Z7144,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z640,Z4252,Z640,Z640⟩,⟨Z1515,Z5183,Z1515,Z1515⟩,⟨(R u121 Z2519 121),(R (R Z6328 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3269,(R (R Z7435 u16 16) u80 80),Z3269,Z3269⟩⟩,⟨⟨(R u65 Z859 65),(R Z4576 u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5414,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2706 37),Z6747,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3385,Z7835,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1190 85),(R (R Z4849 u8 8) u100 100),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2168,(R Z5775 u100 100),Z2168,Z2168⟩,⟨(R u121 Z2938 121),Z6992,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z481,(R (R Z3992 u8 8) u86 86),Z481,Z481⟩,⟨(R u27 Z1395 27),Z5086,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,Z6080,Z2374,Z2374⟩,⟨Z3175,(R (R Z7197 u16 16) u80 80),Z3175,Z3175⟩⟩,⟨⟨Z676,(R Z4320 u86 86),Z676,Z676⟩,⟨Z1542,(R Z5276 u100 100),Z1542,Z1542⟩,⟨Z2574,Z6357,Z2574,Z2574⟩,⟨Z3285,(R (R Z7460 u16 16) u80 80),Z3285,Z3285⟩⟩,⟨⟨Z911,Z4632,Z911,Z911⟩,⟨Z1787,(R Z5461 u86 86),Z1787,Z1787⟩,⟨Z2768,(R (R Z6779 u16 16) u80 80),Z2768,Z2768⟩,Z3452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36308 ok36308)
