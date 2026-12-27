import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419248833) (lf 8707863110767084290118) (lf 57349)) (node (lf 97318121824393) (lf 1026919680415924276) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197728417) (lf 9298023798844391161900) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870067985174806694) (lf 9445426594857286320136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96767761850504) (lf 3391797) (lf 96767761850504) (lf 96767761850504)) (node (lf 1071961176731410598) (lf 756691608480841758) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 1144046260975550548) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007367613317292) (lf 87966299193356) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 50031738707987) (lf 3260781) (lf 50031738707987) (lf 50031738707987)) (node (lf 2023615) (lf 1144050654458658936) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 122052099334156) (lf 14967070931) (lf 14967070931)) (node (lf 16980549845) (lf 8781442897289941483546) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528777241) (lf 1008889888743620632) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665309) (lf 900822190659158046) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338081) (lf 1071960077420576828) (lf 6510338081) (lf 6510338081)) (node (lf 141304224653501) (lf 8117414165925346115632) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 106501) (lf 3293449) (lf 1071984262045827152) (lf 106501)) (node (lf 7181131823) (lf 1144019867797536832) (lf 7181131823) (lf 7181131823)) (node (lf 125358554317000) (lf 9150593962542034059310) (lf 125358554317000) (lf 125358554317000)) (node (lf 136904835915945) (lf 8707655911099364409352) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10537345171) (lf 3408193) (lf 10537345171) (lf 10537345171)) (node (lf 106114751783081) (lf 783720902826508332) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 1117024664419237990) (lf 14430150867) (lf 14430150867)) (node (lf 8855513644349823500462) (lf 891816085010481164) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51129237069837) (lf 3187075) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622761) (lf 7896161310237346398232) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 846775146571595802) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034793) (lf 1071941381092147226) (lf 8658034793) (lf 8658034793))) (node (node (lf 123708011454623) (lf 1134992877333479452) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401632412) (lf 8412499016312405999656) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345490593) (lf 135804450734160) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747998) (lf 1062946276331094064) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1188972292462395396) (lf 3408153) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7315234829) (lf 131956697292900) (lf 7315234829) (lf 7315234829)) (node (lf 1035945575865442438) (lf 1080987068354265146) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 990866690986868744) (lf 1925227) (lf 1925227))) (node (node (lf 10268893331) (lf 3178833) (lf 10268893331) (lf 10268893331)) (node (lf 7084346957107568115856) (lf 864790094165835828) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376054807) (lf 891811141637423112) (lf 6376054807) (lf 6376054807)) (node (lf 1153054011731837104) (lf 122052099571724) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 990895282853224602) (lf 85771235647516) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 855787295844221082) (lf 7084306414808068325404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690001951) (lf 846775148047990832) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 846764696245076000) (lf 16980599019) (lf 16980599019))) (node (node (lf 8265006124671490523280) (lf 1134993976845107230) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575583) (lf 900825489865179176) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 140754065293392) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 9445795912016963928112) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900812294115631238) (lf 3227941) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 15839232173) (lf 131951597060120) (lf 15839232173) (lf 15839232173)) (node (lf 1794255) (lf 131956429357152) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517228) (lf 8781695088973470040072) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10805780631) (lf 3244383) (lf 10805780631) (lf 10805780631)) (node (lf 11363716799950966136882) (lf 126457260146790) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120868889) (lf 96760446189580) (lf 8120868889) (lf 8120868889)) (node (lf 1859763) (lf 1153049056546455564) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326807) (lf 116557897359444) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977645) (lf 1080969474154692636) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612319) (lf 1071955129416925232) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889361469) (lf 1071944679627030560) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15503532199) (lf 864785695783780396) (lf 15503532199) (lf 15503532199)) (node (lf 70922862469153) (lf 1080990365681238056) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029942616135) (lf 990866690986311688) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002337) (lf 8781641074365243818044) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548871) (lf 9482770506746634698944) (lf 8781713137456840015942) (lf 548871)) (node (lf 128105521225897) (lf 1008908580441292858) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197630113) (lf 9150539918246993887276) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500754985) (lf 8117288043145546956808) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 96767761850504) (lf 3424567) (lf 96767761850504) (lf 96767761850504)) (node (lf 130854635823270) (lf 864777999537930270) (lf 130854635823270) (lf 130854635823270)) (node (lf 909391) (lf 1080990368768245846) (lf 909391) (lf 909391)) (node (lf 69826438324271) (lf 1062937480237678604) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10404369013426366930962) (lf 3244399) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9076653869361316282518) (lf 6641584554839210524696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 127550328561676) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 8117414153830718210074) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756950164884652056) (lf 711654512359882780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021021) (lf 9150593953745941037086) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321745) (lf 135802974240838) (lf 6510321745) (lf 6510321745)) (node (lf 139104664395965) (lf 8781496952580097933360) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 188423) (lf 3244301) (lf 1153052355081388112) (lf 188423)) (node (lf 163834346553388) (lf 136352864755832) (lf 163834346553388) (lf 163834346553388)) (node (lf 15302557900) (lf 1080966177230372916) (lf 15302557900) (lf 15302557900)) (node (lf 136904835899593) (lf 846751502105542664) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14295670937) (lf 3162439) (lf 14295670937) (lf 14295670937)) (node (lf 132504104607919) (lf 109962706681900) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241820755) (lf 12013461516) (lf 6241820755) (lf 6241820755)) (node (lf 132507192107241) (lf 1044938474622779404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 51131384602653) (lf 3416479) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526425) (lf 1080981568514342936) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928797) (lf 135800021450778) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 8707854079378573721626) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 106113677893777) (lf 810734803673841694) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592315) (lf 9371729708147047514152) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 135804584968272) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985967) (lf 8560280138883256778800) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 84122371432583) (lf 3277083) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350157) (lf 136355549110392) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012041) (lf 963880284305670208) (lf 15638012041) (lf 15638012041)) (node (lf 909419) (lf 1071931485487497224) (lf 909419) (lf 909419))) (node (node (lf 14429642899) (lf 3293521) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497287824) (lf 864793392700719162) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1108007568553951430) (lf 135798813491208) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023669) (lf 140746078945292) (lf 2023669) (lf 2023669))) (node (node (lf 2214846487) (lf 86871083409438) (lf 2214846487) (lf 2214846487)) (node (lf 1126004372998078618) (lf 6862963500321660567580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 891809491229130800) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 8781496943784004911136) (lf 17114816731) (lf 17114816731))) (node (node (lf 6778429481) (lf 837761898996252712) (lf 6778429481) (lf 6778429481)) (node (lf 17114325179) (lf 9298023796645367906344) (lf 17114325179) (lf 17114325179)) (node (lf 7852597349) (lf 1071977669606621276) (lf 7852597349) (lf 7852597349)) (node (lf 70927023808609) (lf 8191246184813662093372) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 24740957888517) (lf 3424553) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449485359) (lf 711654512695427100) (lf 7449485359) (lf 7449485359)) (node (lf 1794187) (lf 131956697792612) (lf 1794187) (lf 1794187)) (node (lf 139104127639781) (lf 846761396367736844) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 12416458905) (lf 3514795) (lf 12416458905) (lf 12416458905)) (node (lf 516153) (lf 131955757809750) (lf 516153) (lf 516153)) (node (lf 1549304248956272664) (lf 103366105989132) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389599349) (lf 6493974574551758274586) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843104918) (lf 125353990381668) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 1080981568782778396) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265145767599913156766) (lf 1153057306105086000) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419772) (lf 8707854082677108604960) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8486285992611741450374) (lf 131952939196460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288176160) (lf 9372080988917983051816) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 108203214782563847118569510) (lf 1071931485486940168) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358969537) (lf 8781695117560772362300) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1062970465587003472) (lf 1204359)) (node (lf 1044936280432255142) (lf 1116994971498381370) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 9445602264933595480224) (lf 9298167914032467279916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621361843598311464) (lf 8781370829800298774536) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622121) (lf 1134993977180651550) (lf 35737416622121) (lf 35737416622121)) (node (lf 130856783569094) (lf 1117024664016584800) (lf 130856783569094) (lf 130856783569094)) (node (lf 13503584176538449985582) (lf 891809487940616204) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8043618172539944263818) (lf 3482023) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639541) (lf 1080958478769815576) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057749) (lf 129749620252684) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 8117459189826991996954) (lf 974951) (lf 974951))) (node (node (lf 88521357631633) (lf 864776899690758172) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472877) (lf 7084324435803647606824) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555735073) (lf 1112511167039520838) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345000124) (lf 8191246178216592326704) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 9445732885811436437596) (lf 11208302727)) (node (lf 4094042157) (lf 1026938372113596502) (lf 4094042157) (lf 4094042157)) (node (lf 12027736546106338197510) (lf 9298023803242437673012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789159081) (lf 8781496930589865377800) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 116560313385106) (lf 3293511) (lf 116560313385106) (lf 116560313385106)) (node (lf 132503030833321) (lf 1116987275252531244) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745107) (lf 74774776741896) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 108857020432396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121506840682651) (lf 3383707) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 1080989265095852056) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 806241101060374560) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1121531563521933496) (lf 7305703374689027883040) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123705863905425) (lf 109961767116830) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228341807) (lf 9150395800859894513704) (lf 4228341807) (lf 4228341807)) (node (lf 7181492323) (lf 129754385449040) (lf 7181492323) (lf 7181492323)) (node (lf 141304358756543) (lf 8560289146082511536176) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 110511187370119) (lf 3490079) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315365933) (lf 1144050654123114616) (lf 7315365933) (lf 7315365933)) (node (lf 745539) (lf 1080987068756918336) (lf 745539) (lf 745539)) (node (lf 15906726115) (lf 8707854069482969071624) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3277145) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 1135009370343440442) (lf 417811) (lf 417811)) (node (lf 6510272597) (lf 1071955126732570632) (lf 6510272597) (lf 6510272597)) (node (lf 2007219) (lf 1071977664975962124) (lf 2007219) (lf 2007219))) (node (node (lf 4228112411) (lf 95667176431662) (lf 4228112411) (lf 4228112411)) (node (lf 35738222026781) (lf 1080958479038251036) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658223678075989245982) (lf 990888681219186736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 9372081034554964132026) (lf 8560181050895361425440) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1315106070263595012) (lf 1026913083346157608) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1581121) (lf 1035937876733116456) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 1071984266676387944) (lf 15906676963) (lf 15906676963)) (node (lf 70926889590849) (lf 999902477678149692) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 147337511141389) (lf 3260715) (lf 147337511141389) (lf 147337511141389)) (node (lf 385063) (lf 864776900026302492) (lf 385063) (lf 385063)) (node (lf 1941709) (lf 136355549610104) (lf 1941709) (lf 1941709)) (node (lf 139104396091565) (lf 999883785980035084) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 1135030261064368224) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 108859637678092) (lf 6241869907) (lf 6241869907)) (node (lf 8389566549) (lf 8707583863400931000346) (lf 8389566549) (lf 8389566549))) (node (node (lf 1318945) (lf 136349106659448) (lf 1318945) (lf 1318945)) (node (lf 68723570810909) (lf 1144046257217454108) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371950412022486253726) (lf 103362079621180) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768189) (lf 8707863089876363362336) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 3825606697) (lf 109962840858670) (lf 3825606697) (lf 3825606697)) (node (lf 106115691421857) (lf 900818893063749676) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777095) (lf 6936669400828223897608) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751841) (lf 1044943972181082182) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1335443) (lf 3178761) (lf 1062971565098647632) (lf 1335443)) (node (lf 1044936280432255112) (lf 131954281373760) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 680003) (lf 1144046258291195948) (lf 680003) (lf 680003)) (node (lf 128108608659657) (lf 792708306576998408) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1728659) (lf 3277117) (lf 1728659) (lf 1728659)) (node (lf 1369129474381430828) (lf 109962438246440) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184724396580942) (lf 9372063005305799114848) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 1044931877552914444) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143888236557) (lf 3375481) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825541145) (lf 963880281621315608) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 130853897093132) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023655) (lf 990876586591518746) (lf 2023655) (lf 2023655))) (node (node (lf 106113677910169) (lf 1008892087766876188) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905906333) (lf 9150359772062875484200) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838113) (lf 1153057307581481030) (lf 8657838113) (lf 8657838113)) (node (lf 2089087) (lf 9445624775231123537968) (lf 2089087) (lf 2089087)))) (node (node (node (lf 891803995751907463) (lf 3293455) (lf 9445795936206219739228) (lf 891803995751907463)) (node (lf 368653) (lf 1135030260728823904) (lf 368653) (lf 368653)) (node (lf 1035945575865450695) (lf 8265006138411358617658) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8855486620552901755048) (lf 8560181037701221892104) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2080579607) (lf 3244363) (lf 2080579607) (lf 2080579607)) (node (lf 106114751733905) (lf 1008901983707070510) (lf 106114751733905) (lf 106114751733905)) (node (lf 2007253) (lf 1112477078017802248) (lf 2007253) (lf 2007253)) (node (lf 141303419347121) (lf 1062958370958917644) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12684894365) (lf 3178881) (lf 12684894365) (lf 12684894365)) (node (lf 8254873627) (lf 900806797361922076) (lf 8254873627) (lf 8254873627)) (node (lf 9298154428528259072156) (lf 135800424103968) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615723) (lf 8707655924293503942688) (lf 8389615723) (lf 8389615723))) (node (node (lf 8264866511433774596240) (lf 1026907585788018718) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8523341871) (lf 8264979106917989695528) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 130853897093200) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106302) (lf 8707908134668730171440) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261177481) (lf 3244321) (lf 110512261177481) (lf 110512261177481)) (node (lf 12617908397) (lf 774702708455473176) (lf 12617908397) (lf 12617908397)) (node (lf 1695949) (lf 1144046259633373248) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 8707863076682223829000) (lf 1941613) (lf 1941613))) (node (node (lf 2214797321) (lf 3277149) (lf 2214797321) (lf 2214797321)) (node (lf 1466515) (lf 1135012668878323776) (lf 1466515) (lf 1466515)) (node (lf 6510272537) (lf 87964353036300) (lf 6510272537) (lf 6510272537)) (node (lf 2056419) (lf 1071978764487606284) (lf 2056419) (lf 2056419))) (node (node (lf 86441664369572614550798358) (lf 105562781081664) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 7084360458003596869660) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 999897535378866224) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727731888189) (lf 990879885126402080) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 6912598055) (lf 1134999473396146216) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567473) (lf 1080987067146305576) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443613413) (lf 792708304429219848) (lf 16443613413) (lf 16443613413)) (node (lf 14167680482238152835136) (lf 1153024867290447932) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 148439304617990) (lf 3211569) (lf 148439304617990) (lf 148439304617990)) (node (lf 7449600047) (lf 131951865495580) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 1080981572540874836) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368016167084) (lf 1153006175592333324) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 50031738724379) (lf 3309929) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466535) (lf 1117019161089736806) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 7986610188) (lf 14967087323) (lf 14967087323)) (node (lf 16712114405) (lf 8117360110635189665818) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342749209) (lf 711652313336627224) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187757) (lf 9297915704756752678942) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329693) (lf 999902477677985843) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719085) (lf 9445777888822361391136) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7046897705) (lf 131953072824366) (lf 7046897705) (lf 7046897705)) (node (lf 106115557171377) (lf 7084387488397454164012) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 8191047997842755108872) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224555201) (lf 8191345269503022563398) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171700960) (lf 8781650087062056714310) (lf 155653)) (node (lf 128104984289447) (lf 131953475477556) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115288670369) (lf 1008916279237279788) (lf 106115288670369) (lf 106115288670369)) (node (lf 1908841) (lf 6493974564656153624584) (lf 1908841) (lf 1908841))) (node (node (lf 10738606216) (lf 3424565) (lf 10738606216) (lf 10738606216)) (node (lf 130853696299174) (lf 774706006990356510) (lf 130853696299174) (lf 130853696299174)) (node (lf 647239) (lf 1080987070233313366) (lf 647239) (lf 647239)) (node (lf 1957999) (lf 990879885126008844) (lf 1957999) (lf 1957999))) (node (node (lf 10404224882845128286226) (lf 3309933) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1368215) (lf 6346382606463792283672) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 122057803939852) (lf 16846151899) (lf 16846151899)) (node (lf 16980549813) (lf 9445525683944693301274) (lf 16980549813) (lf 16980549813))) (node (node (lf 53330676293661) (lf 1026904287253135384) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021045) (lf 1008916278297755678) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329681) (lf 108857020432435) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224522429) (lf 8191201142220318539824) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1105927) (lf 3326217) (lf 1153049056546455632) (lf 1105927)) (node (lf 163831125229612) (lf 125357748478052) (lf 163831125229612) (lf 163831125229612)) (node (lf 14228750536) (lf 1135039059170656302) (lf 14228750536) (lf 14228750536)) (node (lf 136905372803301) (lf 8781442887394336833544) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12147957907) (lf 3440961) (lf 12147957907) (lf 12147957907)) (node (lf 97318524493969) (lf 810742500590780460) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430134419) (lf 1135043461646352504) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762365821102) (lf 103359462211596) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51131384569883) (lf 3219847) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622745) (lf 8265096191712208519192) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 84667764465690) (lf 139103322218715) (lf 139103322218715)) (node (lf 8121032761) (lf 1153006175592775706) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521223381137) (lf 1144000076588236828) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298010295745849426076) (lf 8486285992607378423848) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345474209) (lf 122052099571763) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747966) (lf 1071953475720052784) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740061028098481635332) (lf 3424537) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094042157) (lf 1117018061242564708) (lf 4094042157) (lf 4094042157)) (node (lf 15638012103) (lf 9150593969139103825978) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 999873890375827464) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671562903) (lf 3211601) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827497320616) (lf 109963243552820) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839052823) (lf 74772159815688) (lf 5839052823) (lf 5839052823)) (node (lf 1153054011731804336) (lf 127550328799244) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1302559) (lf 136348770959427) (lf 1302559) (lf 1302559)) (node (lf 1126004373065261234) (lf 9150341751067296202780) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701903) (lf 1112492473865175088) (lf 69825498701903) (lf 69825498701903)) (node (lf 16980599003) (lf 8117414157129253093408) (lf 16980599003) (lf 16980599003))) (node (node (lf 124256760676515) (lf 1144001176099864606) (lf 124256760676515) (lf 124256760676515)) (node (lf 17114341567) (lf 7822284270745919422504) (lf 17114341567) (lf 17114341567)) (node (lf 7047258211) (lf 999920075568562268) (lf 7047258211) (lf 7047258211)) (node (lf 70927023841401) (lf 9445804919216218685488) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 900812294652502150) (lf 3309861) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 129754989985965) (lf 1116976280136253464) (lf 129754989985965) (lf 129754989985965)) (node (lf 1925327) (lf 1117015866312949856) (lf 1925327) (lf 1925327)) (node (lf 13429788191944845590572) (lf 8781713103371979554824) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893321) (lf 3277151) (lf 10268893321) (lf 10268893321)) (node (lf 12685090997) (lf 16107765904) (lf 12685090997) (lf 12685090997)) (node (lf 8120967193) (lf 98418102239244) (lf 8120967193) (lf 8120967193)) (node (lf 1728691) (lf 1071986461069115404) (lf 1728691) (lf 1728691))) (node (node (lf 122608365609119) (lf 117657408987222) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221977629) (lf 1008916278163537948) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 1153018270220443696) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727329366109) (lf 1153009474127659040) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15503515811) (lf 109962706640940) (lf 15503515811) (lf 15503515811)) (node (lf 96716463925156082222497824) (lf 1117024660258488360) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 57731273252903) (lf 999873890375270408) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002305) (lf 8560289152679581302844) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 548883) (lf 9482770504547611443392) (lf 9445795924111591833670) (lf 548883)) (node (lf 128104984289417) (lf 1026922978950807610) (lf 128104984289417) (lf 128104984289417)) (node (lf 7121298999747529801888) (lf 1080981569856520236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500738601) (lf 8191075019440519381000) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 96767761850504) (lf 3473719) (lf 96767761850504) (lf 96767761850504)) (node (lf 1450033) (lf 1008893187614048286) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1117024663345496150) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 1071944679626637324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404369013426501148690) (lf 3285391) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515577) (lf 6862945483724127797272) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 127555362160652) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 8191201130125690634266) (lf 2023543) (lf 2023543))) (node (node (lf 10625756967207516225564) (lf 711654507528044572) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138605) (lf 6420241649148895789096) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838173) (lf 990900775847247923) (lf 8657838173) (lf 8657838173)) (node (lf 139104127525053) (lf 9445579739234849751088) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 319495) (lf 3260685) (lf 8560289170271767347292) (lf 319495)) (node (lf 163834346553390) (lf 138551888011388) (lf 163834346553390) (lf 163834346553390)) (node (lf 1630279) (lf 9297996781644673400884) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 8117414143935113560072) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14295670941) (lf 3211591) (lf 14295670941) (lf 14295670941)) (node (lf 132503030849681) (lf 963864887921655852) (lf 132503030849681) (lf 132503030849681)) (node (lf 7852499029) (lf 16576544819) (lf 7852499029) (lf 7852499029)) (node (lf 141303419363565) (lf 1062952873400696844) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51131384569869) (lf 3441021) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 9150548914451132366872) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218701) (lf 990890334647713818) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315284712) (lf 9445723842328297963546) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123705863938193) (lf 837756401438113822) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592303) (lf 6862999535715749363752) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668512) (lf 127555362160720) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358985951) (lf 8707854091473201627184) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 92918464454791) (lf 3293467) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477755949) (lf 136355548954691) (lf 59927477755949) (lf 59927477755949)) (node (lf 127556839325832) (lf 1008916280579457088) (lf 127556839325832) (lf 127556839325832)) (node (lf 876643) (lf 1152996279988125704) (lf 876643) (lf 876643))) (node (node (lf 10671546503) (lf 3342673) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827363070096) (lf 1008908580776837178) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1108007568553951382) (lf 990890333439754248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056437) (lf 999920069864292364) (lf 2056437) (lf 2056437))) (node (node (lf 4228128799) (lf 86871082819614) (lf 4228128799) (lf 4228128799)) (node (lf 1548349) (lf 7084324429206577840156) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186958) (lf 1112497971423395888) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816699) (lf 891800692518862880) (lf 17114816699) (lf 17114816699))) (node (node (lf 1315079681447624708) (lf 864783491928686632) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 12819226783) (lf 9371810772940340330536) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1044957171353976926) (lf 7852630117) (lf 7852630117)) (node (lf 70927023808577) (lf 8707755018878469062716) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1206988891270258692) (lf 3162411) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3288719399) (lf 756690508969213980) (lf 3288719399) (lf 3288719399)) (node (lf 1925259) (lf 1117018065336205412) (lf 1925259) (lf 1925259)) (node (lf 139104127639725) (lf 891797393312530444) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12416393353) (lf 3195235) (lf 12416393353) (lf 12416393353)) (node (lf 93696104730989123072213014) (lf 1117010364996714582) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549304248956256280) (lf 135802302988300) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8121131093) (lf 6936696432321592819738) (lf 8121131093) (lf 8121131093))) (node (node (lf 999903581619609754) (lf 126453502009446) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 68723839311901) (lf 1080987066340999196) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 891816085010481203) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658288700) (lf 8781641058972081029152) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 131952938606636) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268019740704) (lf 9150368781461153497132) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 108203214782563297027211302) (lf 1152996279987568648) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304358904033) (lf 8781713131959281877052) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1071977664975962192) (lf 1335431)) (node (lf 1044931881915957384) (lf 1135009370007896122) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9445602264933327044768) (lf 1080989266438029356) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361843598295080) (lf 9445453616455050592264) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 10109185075051814371347) (lf 3440955) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35737416605737) (lf 1144001176435408926) (lf 35737416605737) (lf 35737416605737)) (node (lf 184724396580942) (lf 1135039062526099552) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735787) (lf 96762392346636) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8043618171440365453450) (lf 3391859) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543145) (lf 9150359763266782461976) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 129754385448972) (lf 68725987057693) (lf 68725987057693)) (node (lf 974935) (lf 8191246166121964421146) (lf 974935) (lf 974935))) (node (node (lf 106113677910173) (lf 864776894858919964) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 900814494748737576) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 1044943977214443590) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513899808129212) (lf 8560181059691454447664) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355786375) (lf 3211535) (lf 8781695135152958406748) (lf 13355786375)) (node (lf 3288702989) (lf 1026943869671735392) (lf 3288702989) (lf 3288702989)) (node (lf 98531217821735768159698950) (lf 1080987067951611956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835670185) (lf 891787498379329544) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 116560313417874) (lf 3342663) (lf 116560313417874) (lf 116560313417874)) (node (lf 106114751766673) (lf 1135001673762045996) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443482325) (lf 135798812934152) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363505) (lf 990900775847247884) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12684861595) (lf 3408255) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 1117024659184746520) (lf 1531963) (lf 1531963)) (node (lf 8265136760400524181660) (lf 1112485875721568288) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315186360) (lf 792721500716531744) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 123708011454617) (lf 954849991749959710) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 9297969753449839362088) (lf 4228341791) (lf 4228341791)) (node (lf 13060772241828668530754) (lf 129750358917200) (lf 13060772241828668530754) (lf 13060772241828668530754)) (node (lf 140204578824415) (lf 8707863098672456384560) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110512261111943) (lf 3522847) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315234829) (lf 1144052853146370172) (lf 7315234829) (lf 7315234829)) (node (lf 876611) (lf 9298167925027583557696) (lf 876611) (lf 876611)) (node (lf 16846266603) (lf 8781641045777941495816) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3178845) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 1008911879311720512) (lf 1482931) (lf 1482931)) (node (lf 8120885333) (lf 1112519958971924488) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 1153042459476590604) (lf 2056439) (lf 2056439))) (node (node (lf 6375596059) (lf 95667175841838) (lf 6375596059) (lf 6375596059)) (node (lf 68723839311931) (lf 9297933718055750565916) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195735) (lf 990890336124108848) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072701) (lf 8707755003485306273824) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 131952670761000) (lf 1368103) (lf 1368103)) (node (lf 35738356162593) (lf 131954818482216) (lf 35738356162593) (lf 35738356162593)) (node (lf 134706081112293) (lf 1153051258992459884) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889394241) (lf 1044938474622943292) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1206988891270258692) (lf 3309867) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 516143) (lf 109961632940060) (lf 516143) (lf 516143)) (node (lf 15906611405) (lf 138554572865660) (lf 15906611405) (lf 15906611405)) (node (lf 132507057627309) (lf 1044919782924828684) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 17044376608787) (lf 3178857) (lf 17044376608787) (lf 17044376608787)) (node (lf 1515671) (lf 1144037460319125600) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 135802974158860) (lf 8255152219) (lf 8255152219)) (node (lf 8389566517) (lf 6936768489915630878746) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022470681) (lf 138548129915004) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899919622172) (lf 9298275991627431346204) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843297) (lf 135802303152188) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 8781650066171335786528) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3288670217) (lf 1008901983371526190) (lf 3288670217) (lf 3288670217)) (node (lf 106115691323553) (lf 8264952087519248678956) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 7305604282303086018568) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751809) (lf 1062958370958999622) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 89070240874630) (lf 3211529) (lf 1071978764487606352) (lf 89070240874630)) (node (lf 3959808045) (lf 131954280783936) (lf 3959808045) (lf 3959808045)) (node (lf 811075) (lf 131954818531374) (lf 811075) (lf 811075)) (node (lf 128108608659625) (lf 8117360100739585015816) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403111059) (lf 3309885) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381414440) (lf 963862688898400296) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 184724396580942) (lf 1080990369707769956) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452495) (lf 1062946276330831884) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 33537319477275) (lf 3408249) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 1008916277895102488) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 130849870561292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023639) (lf 999883785980477466) (lf 2023639) (lf 2023639))) (node (node (lf 123705863954585) (lf 1026906486276390940) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084401006900703232156) (lf 9297933724652820332584) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010214945) (lf 120952453726259) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023824991) (lf 990888681219424304) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 1122313) (lf 3326223) (lf 8781713150650979549278) (lf 1122313)) (node (lf 892973) (lf 1135030259721961539) (lf 892973) (lf 892973)) (node (lf 963883583378350214) (lf 1080969476167958586) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9150634525732254580904) (lf 8707754990291166740488) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1677910023) (lf 3260747) (lf 1677910023) (lf 1677910023)) (node (lf 132504104607913) (lf 1026916382216585262) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 806241099449761800) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 1071965570347876364) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14832378013) (lf 3211649) (lf 14832378013) (lf 14832378013)) (node (lf 94905178124558541550665754) (lf 6346436651858344083484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 1112510064977739808) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615675) (lf 8781442900588476366880) (lf 8389615675) (lf 8389615675))) (node (node (lf 8265006124671624773784) (lf 131951999672350) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 9150422822457658785832) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 130849870561360) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 8781695110963702595632) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261243017) (lf 3277089) (lf 110512261243017) (lf 110512261243017)) (node (lf 129754989985965) (lf 864774701003046936) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794253) (lf 1008923977697722454) (lf 1794253) (lf 1794253)) (node (lf 68726792478765) (lf 8781650052977196253192) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825475609) (lf 3342685) (lf 3825475609) (lf 3825475609)) (node (lf 1482805) (lf 1144019868133081152) (lf 1482805) (lf 1482805)) (node (lf 8120885273) (lf 98417028366348) (lf 8120885273) (lf 8120885273)) (node (lf 2056403) (lf 1153043558988234764) (lf 2056403) (lf 2056403))) (node (node (lf 88521357615255) (lf 105562780491840) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064438813) (lf 1080962877084827676) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862863) (lf 1044933531652653104) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889558109) (lf 999887084515360800) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 11342766243) (lf 783720902490964012) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567457) (lf 9150593959243499175976) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008067021611234) (lf 846751500762972168) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 14167680481138641207360) (lf 8191345264005464424508) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 148439304618014) (lf 3309873) (lf 148439304618014) (lf 148439304618014)) (node (lf 131403519221927) (lf 1116978479159509020) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747535) (lf 9150548947436481200212) (lf 7449747535) (lf 7449747535)) (node (lf 8855504637150434525356) (lf 792721498568917004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 32437673615379) (lf 3178861) (lf 32437673615379) (lf 32437673615379)) (node (lf 1466519) (lf 136355549151352) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 16576544780) (lf 14832853203) (lf 14832853203)) (node (lf 16712114389) (lf 8191147086930162090010) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528793625) (lf 756688309610414104) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187741) (lf 6862963501421172195358) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051105) (lf 999902479355985980) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719069) (lf 8781713116566119088160) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7046766601) (lf 1116988374428614702) (lf 7046766601) (lf 7046766601)) (node (lf 106115557171361) (lf 1080966176693501996) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394278) (lf 8559982879317617229832) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956250849) (lf 8560280150977884684358) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 548869) (lf 9482770506747171700928) (lf 9445732873716808532038) (lf 548869)) (node (lf 128104447402121) (lf 864793392365174842) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197695665) (lf 131954818514988) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755045) (lf 6936696422425988169736) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11812348040) (lf 3359031) (lf 11812348040) (lf 11812348040)) (node (lf 130854635831471) (lf 783713206245113886) (lf 130854635831471) (lf 130854635831471)) (node (lf 7449862223) (lf 9150593984532266614870) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324327) (lf 999887084514967564) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10404368998033204142098) (lf 3342701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023591) (lf 1080949682676662296) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 122053777408012) (lf 14967070875) (lf 14967070875)) (node (lf 16443547861) (lf 7305757414586021543962) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293657) (lf 1116976279800709144) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399599773) (lf 131954818400286) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332689952801) (lf 108863664291910) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104664527069) (lf 8560136023695180660784) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 73735) (lf 3178765) (lf 1071986461069115472) (lf 73735)) (node (lf 163834346455084) (lf 16107765899) (lf 163834346455084) (lf 163834346455084)) (node (lf 15302492360) (lf 7084387492795500675124) (lf 15302492360) (lf 15302492360)) (node (lf 132506789388489) (lf 9445525674049088651272) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12147990681) (lf 3522881) (lf 12147990681) (lf 12147990681)) (node (lf 132503030849705) (lf 837764098355052588) (lf 132503030849705) (lf 132503030849705)) (node (lf 981902380739747986) (lf 1144050660901109880) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372026984762097385646) (lf 990895278289027084) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537319477261) (lf 3375485) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 9150539907251877609496) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928845) (lf 98416626106394) (lf 123709890928845) (lf 123709890928845)) (node (lf 113643749955258445950943288) (lf 8191345245313766752282) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 106113677893785) (lf 774706006654812190) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 9150368779262130241576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589668572) (lf 122057803939920) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634616894) (lf 1153018270220681264) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1188972293469052934) (lf 3162395) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288702989) (lf 1135032459752079460) (lf 3288702989) (lf 3288702989)) (node (lf 13490512009) (lf 9298167921729048674362) (lf 13490512009) (lf 13490512009)) (node (lf 7315742819) (lf 1044909887320621064) (lf 7315742819) (lf 7315742819))) (node (node (lf 14429659287) (lf 3244369) (lf 14429659287) (lf 14429659287)) (node (lf 8855234388183685070992) (lf 1008905282241953844) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631495) (lf 98415418146824) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153054011597586608) (lf 129749620490252) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214846491) (lf 83572548526104) (lf 2214846491) (lf 2214846491)) (node (lf 9224227824150620029082) (lf 9297915703657241051164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 891809487940640816) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 8191201133424225517600) (lf 16980598971) (lf 16980598971))) (node (node (lf 3557138473) (lf 774711504212951080) (lf 3557138473) (lf 3557138473)) (node (lf 12819325103) (lf 8265006128515753967656) (lf 12819325103) (lf 12819325103)) (node (lf 7315693667) (lf 1062970470351863900) (lf 7315693667) (lf 7315693667)) (node (lf 70927023841377) (lf 891816085681651772) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 900812294652559497) (lf 3326245) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1433647) (lf 1134990678645768216) (lf 1433647) (lf 1433647)) (node (lf 1695883) (lf 1135030264822464608) (lf 1695883) (lf 1695883)) (node (lf 1639378441399468076) (lf 720660604922314764) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 88520954929289) (lf 3318163) (lf 88520954929289) (lf 88520954929289)) (node (lf 16443220149) (lf 136352864796792) (lf 16443220149) (lf 16443220149)) (node (lf 1549304248956272724) (lf 96765009592332) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9224480056518695862450) (lf 1153051255569743884) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 855771900802187414) (lf 123154967126112) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723839311925) (lf 131954818383900) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699514015) (lf 1153019922709741616) (lf 140202699514015) (lf 140202699514015)) (node (lf 68727329235005) (lf 8191345248612301635616) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15503581351) (lf 1008900883859898412) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 9298275998224501112872) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108203214782563847118798886) (lf 1044909887320064008) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969585) (lf 8707863105269526151228) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1161964988953313284) (lf 9482761497348356702400) (lf 999920069864292432) (lf 1161964988953313284)) (node (lf 128105521160329) (lf 131953878720570) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933595545776) (lf 8412724198492798189612) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361843598311524) (lf 8560009900915381501960) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 131951999713310) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 9150612004428334268512) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538450182222) (lf 1153009474127265804) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 6862900449933387776138) (lf 3309935) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 8264898033328603856920) (lf 4362543157) (lf 4362543157)) (node (lf 53332555816989) (lf 127551335628812) (lf 53332555816989) (lf 53332555816989)) (node (lf 991351) (lf 8707709964190497603610) (lf 991351) (lf 991351))) (node (node (lf 10625756967207516209176) (lf 783712106397941788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 6641602578033813061672) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321697) (lf 990900781685899334) (lf 6510321697) (lf 6510321697)) (node (lf 9445872513900345131228) (lf 891809488611885104) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 581639) (lf 3293453) (lf 8707863122861712195676) (lf 581639)) (node (lf 1417261) (lf 1026937272601968724) (lf 1417261) (lf 1417261)) (node (lf 12027736550504854511682) (lf 8265006135112823734324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803273) (lf 8191201120230085984264) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 98966516727954) (lf 3227975) (lf 98966516727954) (lf 98966516727954)) (node (lf 106114751766697) (lf 1008900884195442732) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804051) (lf 74770213339144) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 1071960072789655564) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (node (lf 12416524441) (lf 1080987066072563736) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 1044933530176258074) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 9445795899922336022554) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454621) (lf 837756396606275614) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592287) (lf 7084360464600666636328) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652128) (lf 135805256138832) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358887647) (lf 8781641067768174051376) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 110510650499207) (lf 3326235) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416781) (lf 138554572365948) (lf 59926672416781) (lf 59926672416781)) (node (lf 745551) (lf 131954818678848) (lf 745551) (lf 745551)) (node (lf 1007723) (lf 8191345235418162102280) (lf 1007723) (lf 1007723))) (node (node (lf 14429708439) (lf 3178841) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 131953878761530) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 1112510063367127048) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007267) (lf 1044956066809085964) (lf 2007267) (lf 2007267))) (node (node (lf 6375612447) (lf 92368641548328) (lf 6375612447) (lf 6375612447)) (node (lf 35738222026805) (lf 8264916049926136627228) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 98418102501424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16846250171) (lf 8117459193125526880288) (lf 16846250171) (lf 16846250171))) (node (node (lf 1315106070263595048) (lf 109962438205480) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 17114325167) (lf 1008916278968844328) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132963) (lf 1062971569863491678) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023611969) (lf 8781541995173441486908) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 147336437276676) (lf 3195179) (lf 147336437276676) (lf 147336437276676)) (node (lf 4228259887) (lf 774704907478728732) (lf 4228259887) (lf 4228259887)) (node (lf 1053962173398220938) (lf 131956832010342) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 139104396091621) (lf 84667764260876) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349897) (lf 3359079) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515699) (lf 131956428898400) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 108856349188108) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 720660608143589402) (lf 8121131061) (lf 8121131061))) (node (node (lf 999903581619609750) (lf 16107307147) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 33538661785629) (lf 1117024659453181980) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161129118) (lf 103359462211635) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792886373586534460) (lf 9445723845626832846880) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2751782921) (lf 1116987274916986924) (lf 2751782921) (lf 2751782921)) (node (lf 96718788228420168508112928) (lf 6862999537914772619308) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407277777123) (lf 5903651732698609958920) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358904001) (lf 990900775847329862) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 1153042459476590672) (lf 1204363)) (node (lf 1044936279962468488) (lf 1008911878976176192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9445602263833815416992) (lf 1117024660526923820) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789404901) (lf 6936768480020026228744) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1237139) (lf 3506491) (lf 1237139) (lf 1237139)) (node (lf 11215908654132681343016) (lf 774711504548495400) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 184724396580942) (lf 1144046261780856928) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735783) (lf 990888681219162124) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8043618172539877081226) (lf 3539315) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543129) (lf 9297933715856727310360) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 129750358917132) (lf 68725718556701) (lf 68725718556701)) (node (lf 2040055) (lf 8560181047596826542106) (lf 2040055) (lf 2040055))) (node (node (lf 123705863954589) (lf 109961632899100) (lf 123705863954589) (lf 123705863954589)) (node (lf 103915996946589) (lf 8264916056523206393896) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838161) (lf 1112516664597741638) (lf 8657838161) (lf 8657838161)) (node (lf 9335178535360133824700) (lf 8707755012281399296048) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3244303) (lf 9445777921807710224476) (lf 13355901063)) (node (lf 7315267629) (lf 131956428505155) (lf 7315267629) (lf 7315267629)) (node (lf 127008023060679) (lf 9298167918430513791028) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063176) (lf 8117459179931387346952) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 116560313417880) (lf 3162443) (lf 116560313417880) (lf 116560313417880)) (node (lf 132504104607917) (lf 810743600102408238) (lf 132504104607917) (lf 132504104607917)) (node (lf 1810645) (lf 806229004821676040) (lf 1810645) (lf 1810645)) (node (lf 141303419347177) (lf 999907975236206604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14832345243) (lf 3441023) (lf 14832345243) (lf 14832345243)) (node (lf 4094124059) (lf 1144046256949018648) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811344028) (lf 1112492472791433248) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056315) (lf 8117360113933724549152) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454609) (lf 963857191004717086) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523341883) (lf 9371756729744811786280) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 135805524607056) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 8781650074967428808752) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 92919001391241) (lf 3178785) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723149) (lf 711652313672171544) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 1117024661869101120) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 9445723832432693313544) (lf 16040943843) (lf 16040943843))) (node (node (lf 2214797335) (lf 3195229) (lf 2214797335) (lf 2214797335)) (node (lf 1532083) (lf 131954281414720) (lf 1532083) (lf 1532083)) (node (lf 5839167513) (lf 98416625664012) (lf 5839167513) (lf 5839167513)) (node (lf 2023651) (lf 1044957166320730124) (lf 2023651) (lf 2023651))) (node (node (lf 6375596055) (lf 98965711314996) (lf 6375596055) (lf 6375596055)) (node (lf 33539064504365) (lf 1080959578549895196) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862875) (lf 990888683031461936) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889607261) (lf 8781541979780278698016) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 3154452519) (lf 1116985075893731368) (lf 3154452519) (lf 3154452519)) (node (lf 35738222010401) (lf 1117002670025932840) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906709733) (lf 693629111150673928) (lf 15906709733) (lf 15906709733)) (node (lf 70926620958785) (lf 1062952873400860732) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 148437157003270) (lf 3326251) (lf 148437157003270) (lf 148437157003270)) (node (lf 909359) (lf 954848892573876252) (lf 909359) (lf 909359)) (node (lf 1695823) (lf 139654084493438) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1062934181702746124) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 32437673631771) (lf 3211625) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 131956697333860) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 5369126924) (lf 6241869851) (lf 6241869851)) (node (lf 7852433461) (lf 7305703371390492999706) (lf 7852433461) (lf 7852433461))) (node (node (lf 35736342749213) (lf 139647641542782) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714816837451367415836) (lf 6641584558137745408030) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510338141) (lf 990895284127760444) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180221) (lf 9445732852826087604256) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7046832169) (lf 1026916381881040942) (lf 7046832169) (lf 7046832169)) (node (lf 141300197744817) (lf 1080962878158569516) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526599) (lf 693629114774667272) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224686305) (lf 1071965570347958342) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 872488965) (lf 3227913) (lf 1153043558988234832) (lf 872488965)) (node (lf 7181033517) (lf 1116998270033264704) (lf 7181033517) (lf 7181033517)) (node (lf 15369674953) (lf 1080981569990737966) (lf 15369674953) (lf 15369674953)) (node (lf 132506789404841) (lf 8191147077034557440008) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161207443) (lf 3350935) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 131952670801960) (lf 97318524526761) (lf 97318524526761)) (node (lf 22549364817) (lf 1117024664285020260) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762366017742) (lf 1071953475719790604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129505521691) (lf 3424633) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639513) (lf 1117002668952191000) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 140749501890572) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2039929) (lf 1044919782925271066) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910161) (lf 131951864864796) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697964) (lf 9371720700947792756776) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345490653) (lf 120958292295760) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 999895880608383024) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9740061028098481635332) (lf 3391763) (lf 9445795937305731367006) (lf 9740061028098481635332)) (node (lf 4094009357) (lf 1144037459983581280) (lf 4094009357) (lf 4094009357)) (node (lf 1035941177416278150) (lf 9298023806540972556346) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9150666052579047833768) (lf 8781541966586139164680) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5838675991) (lf 3293515) (lf 5838675991) (lf 5838675991)) (node (lf 132503030800529) (lf 131953073455150) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839151175) (lf 846775145363636232) (lf 5839151175) (lf 5839151175)) (node (lf 1153054011731837160) (lf 1153030364848504844) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 121508719763613) (lf 3277185) (lf 121508719763613) (lf 121508719763613)) (node (lf 105016045559963) (lf 6641584557038233780252) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 1044923081459916832) (lf 1826911) (lf 1826911)) (node (lf 8523833403) (lf 9445525687243228184608) (lf 8523833403) (lf 8523833403))) (node (node (lf 8265006124671624773776) (lf 131951999082526) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575611) (lf 9297996775047603634216) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 135805658841168) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 9445777897618454413360) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 756688309946753158) (lf 3326241) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15839133869) (lf 109961364504600) (lf 15839133869) (lf 15839133869)) (node (lf 1925325) (lf 131955758268502) (lf 1925325) (lf 1925325)) (node (lf 1639378441399517284) (lf 9445732839631948070920) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3825410057) (lf 3162463) (lf 3825410057) (lf 3825410057)) (node (lf 4094107701) (lf 116561655496788) (lf 4094107701) (lf 4094107701)) (node (lf 8120967253) (lf 87968916439052) (lf 8120967253) (lf 8120967253)) (node (lf 2056371) (lf 1062977062656868364) (lf 2056371) (lf 2056371))) (node (node (lf 105014166282395) (lf 13422952587) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860077) (lf 7084387479601361141788) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 1062947930162167856) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 1044923081460154400) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11745435815) (lf 810742500255236140) (lf 11745435815) (lf 11745435815)) (node (lf 35737953509409) (lf 9298167911833444024360) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 891787497707765768) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 8560280145480326545468) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1216014783430770694) (lf 3326257) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 131404458762415) (lf 1134992877669023772) (lf 131404458762415) (lf 131404458762415)) (node (lf 663631) (lf 9150593983432754987092) (lf 663631) (lf 663631)) (node (lf 9298240007368015970476) (lf 846764694902669324) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 50029859659795) (lf 3195245) (lf 50029859659795) (lf 50029859659795)) (node (lf 1564839) (lf 138554572406908) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 120958292295692) (lf 16846135515) (lf 16846135515)) (node (lf 16712114357) (lf 8560081968405024210970) (lf 16712114357) (lf 16712114357))) (node (node (lf 53330676293663) (lf 774702708119928856) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472891) (lf 900814494077648926) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338129) (lf 1044938479656304700) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719037) (lf 7305757426680649449520) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 57727649128457) (lf 837768496066019380) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557105825) (lf 9297996777246626889772) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076843046387410583718) (lf 8707556831907562078216) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956250817) (lf 8707854103567829532742) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 8781695123058330501190) (lf 155655)) (node (lf 101716705222793) (lf 954865384912748602) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695649) (lf 1080980470344876076) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273498665) (lf 720650712538939400) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11812470929) (lf 3408183) (lf 11812470929) (lf 11812470929)) (node (lf 1071961176731410598) (lf 837756401773658142) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 778319) (lf 1080989269256601686) (lf 778319) (lf 778319)) (node (lf 61030076833839) (lf 1044923081459761164) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10404369013426501156891) (lf 3162479) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023575) (lf 9150287705672744402968) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 135804584968204) (lf 14698569883) (lf 14698569883)) (node (lf 16443547829) (lf 846761397710192666) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625612834976808796184) (lf 1134990678310223896) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021037) (lf 1080987066475216926) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329633) (lf 108859637760070) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527037) (lf 8707709976285125509168) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764803079) (lf 3195149) (lf 1153051255569743952) (lf 4764803079)) (node (lf 1342130966965370924) (lf 16107765827) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15302557896) (lf 8264979113515059462196) (lf 15302557896) (lf 15302557896)) (node (lf 132506789388457) (lf 7305757404690416893960) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14295474329) (lf 3547567) (lf 14295474329) (lf 14295474329)) (node (lf 106114751783057) (lf 864785696119324716) (lf 106114751783057) (lf 106114751783057)) (node (lf 1744981) (lf 1144052859924365436) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 999902477677985804) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129505521677) (lf 3391869) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 8265105198911463276568) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 84670381948954) (lf 139103322218709) (lf 139103322218709)) (node (lf 136905641238713) (lf 8560280126788628873242) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123705863938201) (lf 783713205909569566) (lf 123705863938201) (lf 123705863938201)) (node (lf 1564735) (lf 9297942731852075089960) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 122053777408080) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711701987074490430) (lf 8191345257408394657840) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1188972293469052932) (lf 3195163) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7315267629) (lf 1144039659006836836) (lf 7315267629) (lf 7315267629)) (node (lf 128106595147913) (lf 1135039059975962682) (lf 128106595147913) (lf 128106595147913)) (node (lf 893035) (lf 1062924286098538504) (lf 893035) (lf 893035))) (node (node (lf 10671546515) (lf 3260753) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320592) (lf 1135006071808557108) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976533143) (lf 74774777298952) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395718072385586) (lf 130849266335756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52229017165851) (lf 85771571781660) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126003273486450842) (lf 6641602571436743295004) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451359) (lf 891811144321777712) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816747) (lf 8707709967489032486944) (lf 17114816747) (lf 17114816747))) (node (node (lf 6778363945) (lf 810740296400142376) (lf 6778363945) (lf 6778363945)) (node (lf 12819325087) (lf 9150449844055423057960) (lf 12819325087) (lf 12819325087)) (node (lf 7315726437) (lf 1112518865097424988) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841345) (lf 8117459208518689669180) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1269899) (lf 3375401) (lf 1269899) (lf 1269899)) (node (lf 401455) (lf 1143997877900525592) (lf 401455) (lf 401455)) (node (lf 1925339) (lf 1035953272043389028) (lf 1925339) (lf 1925339)) (node (lf 139104396091627) (lf 792718200033984524) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805780617) (lf 3342687) (lf 10805780617) (lf 10805780617)) (node (lf 1098981675520925874) (lf 131955623592020) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549304248285167640) (lf 135801497583628) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2007157) (lf 1153052355081388044) (lf 2007157) (lf 2007157))) (node (node (lf 999887088878043286) (lf 123154966773827) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 35738221912093) (lf 8265096193911231774748) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194702) (lf 1153018270221000752) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 8560280130087163756576) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15503515783) (lf 1026915282369413164) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241696) (lf 9372062974519473537064) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108203214755541699262988326) (lf 1062924286097981448) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969569) (lf 8781650081564498575420) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1044956066809086032) (lf 1138823)) (node (lf 828759099802173576) (lf 131953878130746) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 9445602264933595545760) (lf 1080987067414741036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621353597059760168) (lf 8707583853505326350344) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 1116979578671136798) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 1080990369439334496) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 846773490995822604) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043492070650799079562) (lf 3342703) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639449) (lf 7822194189957278826520) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605853) (lf 135805256138764) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040503) (lf 891797393983979546) (lf 1040503) (lf 1040503))) (node (node (lf 88521357631641) (lf 837755301926486044) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 6862963506918730334248) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 990900777659367494) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131196) (lf 8117459201921619902512) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 8781650099156684619868) (lf 10134560903)) (node (lf 401453) (lf 1117009263874179139) (lf 401453) (lf 401453)) (node (lf 12027664488512300269574) (lf 1080969475765305396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803241) (lf 8707709954294892953608) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 116558702772370) (lf 3260743) (lf 116558702772370) (lf 116558702772370)) (node (lf 97318390276241) (lf 131952939237420) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832804051) (lf 98415417589768) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363561) (lf 1153024867290284044) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 103914654638235) (lf 3359103) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 9150593950447406153752) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 1062947928685772826) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 6936768493214165762080) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 106113677861009) (lf 864777999202385950) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523358271) (lf 8264952085320225423400) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 129749620490291) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 9445723854422925869104) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 92919001325703) (lf 3440927) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094009357) (lf 1135043454868357240) (lf 4094009357) (lf 4094009357)) (node (lf 876623) (lf 1117002671636545600) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 8560280116893024223240) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642887) (lf 3227993) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 1116994971833925690) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 1062947927477813256) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007251) (lf 1062970465587003404) (lf 2007251) (lf 2007251))) (node (node (lf 2080595991) (lf 94567664803884) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026797) (lf 8412490002516081475612) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664121374) (lf 135801497845808) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16846119099) (lf 8191246169420499304480) (lf 16846119099) (lf 16846119099))) (node (node (lf 1315106069726691332) (lf 963862688562855976) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 17114325151) (lf 1026930677478359080) (lf 17114325151) (lf 17114325151)) (node (lf 15638241507) (lf 1071984262045827123) (lf 15638241507) (lf 15638241507)) (node (lf 70926889590881) (lf 990895278289190972) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 147337511018500) (lf 3244331) (lf 147337511018500) (lf 147337511018500)) (node (lf 7449485359) (lf 837755302262030364) (lf 7449485359) (lf 7449485359)) (node (lf 1810637) (lf 1117019164847833190) (lf 1810637) (lf 1810637)) (node (lf 132507057823917) (lf 990876586591076364) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 828750302635278472) (lf 3457383) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 1117015862554853472) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 108863664209932) (lf 6376104027) (lf 6376104027)) (node (lf 8389566565) (lf 8117288053041151606810) (lf 8389566565) (lf 8389566565))) (node (node (lf 999903581552459926) (lf 16107307075) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570810925) (lf 1135039057962696732) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918370892693662) (lf 103366106153020) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768237) (lf 8560289137286418513952) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7046766631) (lf 837765197531136046) (lf 7046766631) (lf 7046766631)) (node (lf 106115691421873) (lf 7084360466799689891884) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 6493947543058389352456) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751857) (lf 999907975236288582) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1044957166320730192) (lf 1335435)) (node (lf 8560118009301034123400) (lf 1026926277485690944) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 581699) (lf 1135039059036438572) (lf 581699) (lf 581699)) (node (lf 136904835916005) (lf 7305703361494888349704) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269907) (lf 3522875) (lf 1269907) (lf 1269907)) (node (lf 1369121227842879528) (lf 783718703803252776) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 22549241934) (lf 9298276029010826690656) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735759) (lf 999895880608120844) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 8265006119719660945432) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 130849266098188) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2089207) (lf 8707755000186771390490) (lf 2089207) (lf 2089207))) (node (node (lf 88521357598865) (lf 963856091493089308) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905971885) (lf 1080958479843557416) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510223393) (lf 1062958375723958342) (lf 6510223393) (lf 6510223393)) (node (lf 9445872510601273245884) (lf 8781541988576371720240) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13356032135) (lf 3260687) (lf 8781713149551467921500) (lf 13356032135)) (node (lf 499757) (lf 1117015862219309152) (lf 499757) (lf 499757)) (node (lf 127008023044231) (lf 1135039059573309492) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579048063144) (lf 8191246156226359771144) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1237015) (lf 3195211) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 864786795630952494) (lf 132503030833297) (lf 132503030833297)) (node (lf 16443482325) (lf 1112473779482869768) (lf 16443482325) (lf 16443482325)) (node (lf 132507057856689) (lf 1044943972181000204) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 121508719730843) (lf 3539327) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341787) (lf 6862900449926877265948) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976811278492) (lf 98417028759584) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523849851) (lf 8191147090228696973344) (lf 8523849851) (lf 8523849851))) (node (node (lf 7084274890716363292816) (lf 1008893187278503966) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228243487) (lf 7084387486198430908456) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 130849266335795) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 9445732861622180626480) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110511187435657) (lf 3211553) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812916909) (lf 756688309945958424) (lf 130304812916909) (lf 130304812916909)) (node (lf 1486246157188972610) (lf 1135039060378615872) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846282987) (lf 8560289124092278980616) (lf 16846282987) (lf 16846282987))) (node (node (lf 1677910025) (lf 3244381) (lf 1677910025) (lf 1677910025)) (node (lf 1466531) (lf 1116998270368809024) (lf 1466531) (lf 1466531)) (node (lf 8120967255) (lf 135800021008396) (lf 8120967255) (lf 8120967255)) (node (lf 2023603) (lf 1062971565098647564) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 102264246198330) (lf 6375858207) (lf 6375858207)) (node (lf 33539064504349) (lf 6862999529118679597084) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 1112510066051481648) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727732019293) (lf 9445624766435030515744) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6912548903) (lf 1116985074618228776) (lf 6912548903) (lf 6912548903)) (node (lf 35738221944865) (lf 1080981569588084776) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443580645) (lf 720650709317550088) (lf 16443580645) (lf 16443580645)) (node (lf 14167680482238421467232) (lf 1071960072789819452) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 148439304486918) (lf 3178801) (lf 148439304486918) (lf 148439304486918)) (node (lf 7449468967) (lf 1008892088102420508) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 8265105231896812109908) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167116) (lf 1071941381091704844) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 50029859676187) (lf 3228009) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564851) (lf 131956831551590) (lf 1564851) (lf 1564851)) (node (lf 6376087579) (lf 12013142028) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 792718202181648410) (lf 16980582645) (lf 16980582645))) (node (node (lf 53328528793629) (lf 702645114081869848) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187765) (lf 9150341752166807830558) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051153) (lf 1112510066856788028) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067049149) (lf 8781695102167609573408) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3825541129) (lf 131953073414190) (lf 3825541129) (lf 3825541129)) (node (lf 141300197744801) (lf 9297969755648862617644) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526567) (lf 8117261021547782684680) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224686273) (lf 1153030364848586822) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 73733) (lf 3260681) (lf 1062977062656868432) (lf 73733)) (node (lf 7181131821) (lf 1135012668542779456) (lf 7181131821) (lf 7181131821)) (node (lf 15369674957) (lf 1080987067548958766) (lf 15369674957) (lf 15369674957)) (node (lf 136904835915977) (lf 8560081958509419560968) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161240211) (lf 3375425) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526737) (lf 1116985076229275688) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107586579) (lf 1135039062794535012) (lf 6107586579) (lf 6107586579)) (node (lf 9372026984762366017710) (lf 1153018270220419084) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 33537051025421) (lf 3449251) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526453) (lf 1135017067461705752) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 806241100657721370) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8121131113) (lf 1062934181703188506) (lf 8121131113) (lf 8121131113))) (node (node (lf 123705863954577) (lf 1116978478823964700) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401697948) (lf 6641611585233067819048) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025212065) (lf 120954265763920) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023595583) (lf 1044931877553176624) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1188963496369373188) (lf 3375385) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7315365933) (lf 1035953267949748324) (lf 7315365933) (lf 7315365933)) (node (lf 1035945575462789254) (lf 131954818629690) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052578913616040) (lf 9445624753240890982408) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5838725143) (lf 3342667) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607889) (lf 837768496401563700) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376054855) (lf 1112492471180820488) (lf 6376054855) (lf 6376054855)) (node (lf 1085498367919587504) (lf 120952453726220) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832607389) (lf 3309953) (lf 14832607389) (lf 14832607389)) (node (lf 138001394393243) (lf 6862945485923151052828) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 1044923082466983968) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 7305757417884556427296) (lf 17114833147) (lf 17114833147))) (node (node (lf 8265006124671624741008) (lf 1116979578335592478) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575599) (lf 9371783751342576058408) (lf 12953575599) (lf 12953575599)) (node (lf 1053968771944571042) (lf 140749501890640) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9408965512754617893054) (lf 8781713125362212110384) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 900803498022609030) (lf 3195173) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129754989985965) (lf 1008889889079164952) (lf 129754989985965) (lf 129754989985965)) (node (lf 1679499) (lf 1117010368754810966) (lf 1679499) (lf 1679499)) (node (lf 1639370194860933164) (lf 8707908112678497615880) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10330428900450345598984) (lf 3211615) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7852236853) (lf 123158725263456) (lf 7852236853) (lf 7852236853)) (node (lf 6510256153) (lf 135800423710732) (lf 6510256153) (lf 6510256153)) (node (lf 1859795) (lf 1071984262045827084) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326811) (lf 13422952515) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860061) (lf 1080966175619760156) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 1112518862144634928) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492541) (lf 1062937480238071840) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11342766215) (lf 837764098019508268) (lf 11342766215) (lf 11342766215)) (node (lf 70922862534689) (lf 1080989266169593896) (lf 70922862534689) (lf 70922862534689)) (node (lf 57731273482311) (lf 74772159496200) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304359002353) (lf 8707854098070271393852) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 97317584773257) (lf 3375413) (lf 97317584773257) (lf 97317584773257)) (node (lf 104465417232550) (lf 1144000076923781148) (lf 104465417232550) (lf 104465417232550)) (node (lf 6375989319) (lf 1117024663211278420) (lf 6375989319) (lf 6375989319)) (node (lf 9298226494919463764140) (lf 891800691847462924) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 50031738740763) (lf 3244397) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564823) (lf 139654084034686) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 135804450734092) (lf 14832853147) (lf 14832853147)) (node (lf 16980549861) (lf 8707655920994969059354) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342732825) (lf 963853892469833752) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399665325) (lf 8486285987109820284958) (lf 103916399665325) (lf 103916399665325)) (node (lf 8657838175) (lf 1062952878165819452) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653533) (lf 846773492338098224) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 89464347826477860678582280) (lf 963869285632622644) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197728433) (lf 1080969475228434476) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076870068535266164902) (lf 8781343808202534502408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 8781641079862801956934) (lf 141303956119745) (lf 141303956119745)))))))
set_option maxRecDepth 524288 in
private def p37793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449682a8824a24701ac6b48965128a138c26c84df12e2258c4b080cd09421bec266872b08862572595c633165544862718944a23f03344cb511d9282251a4cbc4a1099925060338f031d3e11a422f81190242250479e406b80ce3c0c74f8d69002a01ac4cb8117023e04640908f8b1e7a3ebc3c58789032e02b47e0839705c6090439789e513da138c4be49978286359c6b1808702e206740c8819712ee264418a8997124620cc892807700f600ac01490aca23711a422f90a6932f019c7818e9f08d2117c413884700da000c08284f51283429c7d74543879609fc18181648a7f22b448b883480d7448488d91231ace11a422f89a30a6e26644d087371f5e14fc06685430a7a01ac24487a1125e24c42c6889f1e7a06740cb899112ee0ebc18a83ea80d7446c89189a30a7e03342a1853d00ce3c0c22f84690a6e3ebc27a8e9f13421cdc4a081431ace359403584570c921e844978931113e265c4c78107078e21241a0816512160d2c0b8819d106e264403d83ab07d1265e88d89411d3e117c23485371f5e019c78184f500d6115c1998221223e416c03d454380ce3c0c22f84690a6e3ebc27a8e9f223626644a081431f6e05bc2a183c7079601ac4c7911d0442115a29fc999134611a42328567132e14fc7db511b80ce3c0c74f846908be045c88d5123a246449623e8fa4a247050c74f912512422094891800500d944960338f0308d2117c418884500ee001c082810309ea0cd47d78f8b0a6e04f404351239d3e019c781814300d60b8488f91218322021a035c8b5116e22ec490892312162094419884900f601dc000800700d6086c081511f80ce3c0c74f846908be14dc7d7812109ea01c44c7821f08ad44760338f031d3e11a422f898d223714dc88cc1211f5d445e46e8921118144561209113890600b4038905b00ed444645288a7125903060b88067002e003c232817d02ce158c1e78165018225940c2894482fb25240be8964a21f25240bc8944a21b01640424a39923e220a447c931111d261e51c8185130d27be1d483ab13dd442e0ee827f05de0842884c3cb04fd441e2968175928e05d44a4510580ce3a140a98e64a207019c880c383217537b60908deca1ff25644b887cb12e943f60f085fc9083210416650fb91420f8a150c3bf054143e62e686e4a1af435c16650cd8e2a0cbc86642a183ba0a8413f50f78e2a18ac39650f58e2a4332879c6ff0cda1e32878c62f21a528f636d8790942b0f3435048f591ea285451e50e193321f3c4d042e187924382166c2cd05c143be38b873f0f6d05d60ba8958a1db019c0b38e651ce205344a450cb8a5a06b403390caa1d70adc12e50e992622462526ca4d0fa22862873c9730fa22562872c41305e209fa871c0670aba059a870c06705aa1d2c1a450df856a096251eca210faa28f286ec8a3123b247c48e50db802a1cfc3c887010e0602c250ac7c90f96285286cc6990505431603382d52189435e440891a82d705ac51c87d1142905ae3e787d5143d059e0b382ff02d54356413892310ad24461e78910902b205445250c5877a0d02488c067019a4312477c91111dd434e38a86fd064a1cb2420c881108143462da85fca19f2284440c929110122163a587ba902f205c44282ea90d3228c48f886891db227c49888eca19b1bdc39650cb87260502864c73f0f1a095c3c850c781a20c22862c56302dd430e16a87170e961b924eec9dd038e071450049dd93ce07244ee42e785a60b9a528c23904763a6a527ca4f14a21f1c50e50c18fa6293a85fc2671c2d42f61208b138c8e1982142c73f0f710a0e14182fd05092c3e58984dd161d1e5e27f810e8f271e5c365879296832d045d68357176d42ee16a8745068d42e638d80c50942132a85bc7150df22c9285ac6ff0f2a42ce36c85daa1630b541a050ab8e2a42aa857c7010f2942b61d5906587d60bac832889ea13f1c5484f44158e32078c2de85fa882310541778410a1570cbc37d8730a1530bbc17e82149947315465187c71949429e09d84b50a6523e620283f50611204e40988f8842f0c9c10b90a585fa1032851c32b0e652cbe38a8b2b865e1cca47aca51146e1f3450e421991fa248c47a421384260bc410c4b25865e1cc2060c0c3018215a4234801a96472c8c5928b2b09a22cba850c3310e65427e198873096472c8459384d316452c8626b84dd164142760f285b50bf5426e37c872aa1330084122806f212f0a5c413892310f14256490886aa12720ac46cc90b11b142460fd81cea11f007c846c1fb0081422e4098872a113039c056486391ca218a843c5010dc921b6491886ca10b00b4841c26f00f1420603c9051a0a221b283fc50508d941f6010904d00dd41ee0f99079804e010283bc64904d2089283ac6f70e5d41ce1058060a0e30cb4108506f8652104a836c929122541ae49088a8a0d3248c40d50678c8e197a43fc2eb10fe41964988884a0c721ac4908824a0c300b403c5049879e1cfc824505f80f241762278224a0b7209482cc9211061415e0728308a0ab24844225053908e41464918832a09f240c472882ca09b073c4148861922e2182825c5c70cbd412638b855d0fc21eea050c0a10035411e24786a4a08b0f243a58344994332843038be2a08707842fd4209818a132a101c20904060c22820c30d069a0f9281fc5af0bc9) (ReplayFast.packedGroup 6 0x210c3ff87e391ea03040b887e307122642421c8f502fa11a422f8843134123d6375817d12e61f8437580c102e21fe43ffc89112911f8637580c102fa05c400a89790ffe1f840bb90f112e625942ce852708220e3405947ff92f21bac060817d0ffe05c41c4897307261f8c20847ff8dd603040be90cb12e51f864a386eb82e2021a1d3c9a7134a086c4d5438988d211942b687ff0acd03060be81710712030451587e0830b43a44974183906605d649188fc818303040b8817522320e24375808702e2019c234816708ca159c0668165078e0e9c29e896512b225d44ab8183030a1c3c39e8947128a1e9449b881522511bae3e0854311e90e260b8808702fa25cc1c4817500ce05c40b3855922320304375806b0fe224c64b8912b12891bae3e090ff0a871c5483a4389818225d40ba817100ce030c0b283c712ae1cf4387817d12e60e9c18081670a7a0e2403587a50b3a24bc8788931128e227c89443898f8244b487f418f80ce150a0bac0c102fa05d40c78389220e287a1c4c06b02fa05c42348465071225e42b889b302e21f2c043871b221e25c48968972871305c44e189c10f9626fc38a912d1301063e0ba806b018211a4232856d12f226dc4d787cd138505d6060846908ca05d42b6899082eb05c488d89850f8205f40b88067010e26440c7817512e616741d6814107121fc405380a50696255c4b8896112aa0c5c3759041130f433c166498582e22606043910e92ff26044c2897e8fc3261c50f40c182fa05c406090e3010e25cc3f09106945725cc8938a2a818305c404380c0a20f05c404391070b5944b61989074a24f015c04050db84ea3eea4c2c4d713091ffe03383c1019a0592288c9990f8a268a060c0c112b105f63ff8171010e25940be8511224e2512288d0db014e14424c8c17100ce059c4c8512782e2021c033817b031e0f040b280cd09b2258a86dc171010e1ffc3a9846908be251c421c53721e114463ff8171010e25943a9846908be14c44b085110b2e3e6a0bec7ff02e2021c4b289590fa603040be81850306251486d89468fff05c4421911b08d2449c0b887ff08260f0c180806b0ea6117c896811721e214e425b80870e5e44be4b887c312e944b68938171082216b409f8087128d1ffe893806b06560ca40b887ff12f2021c4b889450f8625d42ab912b89b6258a3ffc7ff031d43961df90e4a24f210c0b89127223543c603390f11cce049c77c5127900205c4043896c86770b3c07a833aa2470b3c19d47ff908605c403381670ab2448c043896312b20f043ff816512e2030c26d8944a24705c442188912237021c4ac511980ce250617982ef02c922460338940908705c4421806b0f8e224487189b3810e25d2448c9b3031d210e3e089b3108605c40338087031e438c0b3853d12ea1c3c39b8891075e1e944a2892f02fe0c544988947113e05041a583e4912325d439b870f00ce05c40b3853d018605941d383c712ae436c3d282cf06a6251c499892911220cec878c119023a3a5286dc067018605941d381670a7a25d4894870f0e6e1e947c5c89f143b24c449749b390860f440b8806702860eb44d987c1010e443c0ba814106960294053895512c20c3437a8a07859a433c1f249b3908605c42d6484382e2210c4d9859d010e01ac88787c70fa225b44ba89710e2e4284316895c9367210c4c8c979031f05c40c7497980ce05340a28efa908705c403390e302ce1674043806b0f8e25d23d3c16b14391e8627b81530209065639788f4817b06a4208406b832a01ac88d87a080d706540338f031d3e3ebc090806b22462662035cfaf032a01ac232846900ce3c0c3d381531f6e15b417080bd0f42068c0d481391f16436c19a8a13141228142888365140e02ac4fe47a7832a25e405e4195817a019c7818e9f002a06547d787a7022e046479e81b122391e9e0338f03032a3ebc3d380bd010e067c0d589888f4f05140a98f3d0b3e3eda0cac0bd00ce3c0c74f8121032a05c40cf81b1036a06ac4bb8991131202e418a83ad07d6228c48f8085108600ec06f4195810e02f66b38d6308d6019c23289b3129201ac88c895104e609c413a8fc3224e251c0ca90e302ce25d4351853d0ab21e9c4b1892f126a24c448f889f111244a44a280bd05d60c7418c830f12e225348788954a253019c06180a502ca25541e383c112ae41044ac51279366252403580671e063a7c00a81170232048479e8faf0336447625a80aea23326cc4a4806b00ce3c0c74f83cb04fe0c0c0b2816f032a167c88c8946936b41ac47d49b380ce3c0c0a98fb7028a3cf40a781511ace3a7c6b189b30b3e3ebc0908947034e06b44a28959062a0fac451889f123e24c4444892f05d6074c1388951050609fc34183cd0f4e25d24d9c0671e06054c7db81451e7a050c2348465223a15b41708957066a04e47c549b180c602124bcc06b136e26c40428d6900ae3e944bc858909c6136426f8faf137e26d44d986fb0e5e12bc39582f3088e1332891c5891f4926c603589b08f4301ac0338f031e7a05140c7c087129101ae033806b031e1e844ac89418782104c17981648f4301ac4a0818f1e7a251c03381670a7a359c781846908ca03044ba8567075e03340b283c70796255c4a88339066a09d410d87a11f16253c49783951262255444f9040831f01ac88e818f2245)) (q (ReplayFast.packedGroup 6 0xf3c18082e50f4d06560c7817d022e03041c48937132205ac30f80b7078e0e8412e83cf07960bf418082e50cde065435a86ab04221cc40be8807033e25444b8894d12d2182c86d419582fa063c08b80b701820e2449b899102d6187c1e7830105ca050c0ca497f8f961f4452940b7831e05f408b80c1071224dc4c8816b0c3e0b940a180b700d606844d1497d8e5e25ce5268a48816f063c0be811701820e2449b899102d6187c05b83a104ba0054033816f01c202bc181827f019a0c1c17282d308d6117c232897d12e619dc4bf86a10f5216d44c2c4b10dc925fe235818f02fa045c0608389126e26440b5861f016e0e8412e845f00ce05bc06680e1060609fc4be89730cee0054057830705ca17544bf49738fd61f94355897292fb063c0be811701820e2449b899102d6187c05b83a104ba019c0b780e1060609fc066830705ca1e9c35a86ab018226443988973033e24c23d3c17d08d6117c33b88051012067c398862912b902de0b580c1071224dc4c8818f02fa045c30f846b08be0dfc05b867d14a227a205bc17d022e063c0608389126e26440b5861f00ce0b840b7830705ca050c05b819580d606844c28194816f05f408b818f01820e2449b899102d6187c033837f002a05bc07080af060609fc0668307016e0b94235845f0f8225f46728ce10f4e294433f86b50d5625fe0608991083a1cc44b9819f12b925f606081211aaa354411c87a793c225f44ed831504e242b230fc067002a0e7c05683c701c205ba0b5c0c1071224dc4c8818f022e05f4033816302d61b4436582e506920e7a0b5c0c1071224dc4c8816102c605f43d38197033e187c0b5806b101a201c86c89110f5a25ce4bf897302423a4c74e858904ea27ca4b9cfad04ea27ec27189f28c3f005408b80ad05a61c54184872f0e2a05f43988085002e003c10280630c5a187c40481e90f5a0a0a3d3c0c1071224dc4c88143022e05f43d387150e5e16840e080d301ce25cc4b285131d2a386c7cd8025003a11f44d9c077007e2686418892110311e9e0608389126e26440a1817d0f4e268403589a3930a05aa4d0c17d0b42203440390d90f5a268474e47a781820e244c8817d02421e9c03585a1101a201c86c87ad1f5a268613a89508f4f05f44d0816b8f4e05ac8608a36934305f44c249919cf6048479a4937822e05f4060846908be14dc29c84b71322167c2ce855d1a6601ac04389369323117c23481170a7212dc29b814302fa019c0b385a3033e01ac4c8816f06020f3c49b499180d605f4183872f1309263e17982ef02dd26164c0819f21ce25c24c0c9af13821f444df49798b3e14da4bbc02512eb01bc4138923103600fa49bc72f21fd0e260338e6704720e2477b892f88fa22fe0378843905e227446584968fff20bc323889d0fc722fc22b438980ce0084733418f822e11a422f818f07121f8625a85388a2301bc1a0c495036720bc44e88ca831f03040c78e7b023e3cba0c7c45f08d2045c28885390a6e05f400a859f0b4601ac0c781b31a863e0c0a984b721ce25244b8819b0e5e0c9405641b382fa019c08f8ce31d2e0cd40a981b306d627040cc8a128367019c4d78a0503330f1c1a0418f8a22117c08b84690a6e167c0be819f031e047c74b8153135e0dac4e0418f88be11a429b81b1033e168c035859f0a7205f400a8d431f06054c05684b7135e27043e889bf064a1cba0bec46908be05f40c781b5035214dc0cc81b307121446288812302423a3a288ce95023e3e021c4c0670fc106ce0cc90c502fa063c0ce81af035206d44cc8977131e06cc03583890fd2138c4cf438993122664234806708ca15b44d185451f060cd477d41b393421f043ff851106560f0c206419982fa063c0da81a9035e005420083fb00d60664870899f03421bec05741a18e2a1cba0ccc19902fa1004035845f031e06d423481a90a6e06740d781a10b16019c00a8e951df202b41c5823913be03d44d241a180ce00544db8a0901ea399c056838b047227920ccc17d031e06a40d78388831f05f44b98199035a06cc0d0818f1292251c03380150712255c07a8e67015a0e2c3754389802a24ba0ccc973071201ac0be846908be019c00a896510861f14195897512da0b841e190d912ae10344a889370a6e251c2898ef904361f8c4a78199071602b249bc38f0436253a497c377015923d638a8b2a912301bc4148041103b245c40e484392e21f3c4b247ffa1c2267a399c7150e651f867798e6702563be21c4c17d080243144b98957031e1f840c9838906ba09644a74389929210040c7846900ce1194779838902a625c47c187e90ad91f864b2897308d2117c29b89470a260d7c7c043898802063c4b290c512ae03d44a381a52241063e862895700ce06b40d0894712920d7c07a8ef282fb11ac232818f010e0e243f0880102fa0a0c1df827f03ca1a720bec0c108d61194351817c8fc3021c06080671dd201ac448841121ca1f8420983bd0fc725244a8895701ea086c4a3838f129d1f860c7808707120cac897897287130b8487187e11291063e04380c100ce3ba40c781531e6e0e2417087e18182019c7748e7b12ae0cd407a8f2f128e0e3c375c239129d063e06080671292059c448818f07121eb40bec95104ea3cea060c17d0dd625cc3f080c102e20e4c3f184108fc31f8437580c102e2) (q (ReplayFast.packedGroup 6 0x38a42248fd31062465e010806c906300b420b882f104a227449088b3106210bc2188077097612fc2f081431fa246547eb4a75805a105c00e806d105e209c44e89231166206c217803f09aa04ec25a8a74a32700b420b849711822484454842f231e464a8cac48f09f2167c2b4519388de12fc753919189f2167c853518f892e230c4918827231b0904038518b802201728c4c4d5007d461e00e9184904722744115185908601b28c1c20b00c9460637f878ea2ff1d9c28d517d804e27ca8b4c02722d141b617586c720da221a8adc4fb0dc9450e8a1847f0902406a106c20d06113d0e7a1812522b53d0e740811f1dd9212e845884a911b0bac453888c90b70cd456548479246211a40fc81f10b53c267758e7d1cd204747524eeb9dd604640938f089dd73d0c0908eeaa2f707f40225179903645de49188269aeb35d46bb83089a67019c699504585aa41128bac4f90a6545ce26f851ca2e31d240c7516f8ece1982502c01d140924ee49d87daa28b0f5c8a2434585aa0f1c1a2516d803a45ae4138923103645a606c803e9ddf3bbc092811b025239ba777ceef0256048c7324eef9d06047c7774901889e11343b3890095b72b6c56987c915ad459e2c9851aa2cb0b541a25163866a2fea8b0c3d7053126be24189aea1d30f44874515f81ce06e243ec89d10f9457625086e49203240433048739096239443982289227244c36348e9866a37d2428c8e910a1456e08d8e6ca2b3112439751578b82197a40fc90b103d455606c8044935f26bc23e8fc4a2a7127428c915191aa230a47ec8fd1246230a890c80922421a8a595c591024e2caa023ca5300dd011602380010089453e25984ad1a85453625a8530a29720ac86d818ca23f1c6c88f434385aa0d0a422c845124221524bcc4f912f1217644e885ca28f350c23649978e36265a802d0b10ea1350e32b86550dc926be4d78d4308fa3fcc3b38fec9a8726bc6a1846f2296451c3a9847920021d7c80285a3027612d429d514b8ea613e42cf813b0a6d452623e9147890e3fba6a1d0f108fa3ac47a58d4307ae20b443dc8e510f644ba8a2c25f154d450e8a08ff5090a3fba8a0c47b08f2400a4d7c47d135e3f1289fc26700e944f611a8660a21f019c23649af88fa443c4d750ff8b16145a834d06911f927862d089e0935f43fc23e89aea2771ed42b6513984ce2a8289bc7ad0d4544d612f8b50935f113c7f98eb1135e26dc08f84871fda3c3c7f784ff2267167c898c46f214d441e3a28342a1ff08c4883826707ae11f4227829910f2248c47e90fea25f099c14c512b977a0d345d94fa7889e3e9a894d09511f5449e073805ea24309941e88298935f113c7f989af1d61446e253851ca21f092c7f9510788fa3d2a87fc6611fe522664858898a1e3092c1248eb8a1d30cd41b950e7913a20ba871c11f00e1438635787a90d45436e485885a90d721ac490887691ab248c46a50cf8246162428d50cb83d60172266c71b0999430646190758b2e1272480c90111b2146a7d3c335044d3cde27c87ad0b3a15b277dc58f09393be6094851a9443166c5104ee980ce025c3cb4d55918635462ca849c9a8704940384d33812e14140874b2b80e2294e417889d11961272527c01d00dd293624e829b1457220c4644a219186127250fc71b0e2e15c2509c71b0e2e159a508c2f90dc217ea502c06d104a209c4908923108a206c0828007008127ee09e81c08e4f1c9c37249f3803a0102424c90b1091279635986a293c31eb42b649db8ee21df437249c38066111421e49c184fe1a9a4ddc1f5213126064c0806e936f1d9c12a812b135f1984827807093530fdc20383089347117c4c8c2d905ae006a4c0d04f0cc125fe2c485971ec925f62c48eca926f16247d349038be2110c21e48a580de221641688e510e60892441c8e510f51eee46588db092a113428c47a78f4e1eec2be858920611eee3d390150aea40723d3c57f0b2a162c806476d841a03ac031472f88de12d4211471d8b22127230fd04f0cbd15be47289028ad715bc230856a87db1d2438b87eb0aaa1eda1c4c6970d2611b21bfc0c90995066638b83c91109063e38b87ba82d7019c16a8198816f05f4060846908be005408b818f071202dc171839f015a0b8407480eb0662264488c8081032a14dc035872f129102de05b816b06fe187c4df83ed0ff626ea1f6c17d016e03041c4811708d2117c1f6461f82d602dc1c4811702fa0304234845f0e5e0fb629b8991037606f4073808486ff05ac05b838902fa1c7430f837f135e03d439783ed1409187e0b580b7071205f44e080f50e5e284c1f6c2e1100d0dfe0b587c1031e0d2c060831707da2294453892d1146247c441871d016e0e240be86e9059a187c17088070e5e26a44e1837f0e6e26943b4865914a11cbe060872f1322054c2ce8f368e5f16842d1872f0242054c7d3472f82a63a5a30fc16b0f8202dc1c4818f0696045c0be80c10742097432c876d0ed2142c09085130e76264450489ab02a6168474b416b816e0e240be806b02d6260407a819505c228141e5ca130fa228420caca4f12fe287c3e18a2082d7063c08b80150e2a1cbc17286fb016502de1c4818f022e05f40608937132205ac30f82e5016e0c040ca83cb12fa01aa1e5c195031e05f408b80c1071224dc4c8816b0c3e02dc1e383a104ba) (ReplayFast.packedGroup 6 0x264c03780710002001408b80791a6620cc7e884ef1115264e137824d0c8620b441291b70ade220c48690590cc20a5c14c913b0d1e01e403d875d0eae075c1d683130f4a00a441e893482af3f547eb80691f9e457c8da8157231a048478380970482293c714807f01ce06dc05780ad0806262e38482e682af0a2c32181711ada35c441688250ade422c120865f0cc21bbc3ae87571fb210242d08fd109de221c20d84190d8e20540ab81211e0e025c8fc810c82af262c4c9815707d1480682a84f5021247fe0058886a36b3f5408b91b5231947f62f08430a3df10c434791d1921a22c28dac1171faa3f5c32180691f9e20b4412856f20aa46d4330875d1fb216847e884ef110e002c3d091eea2bf01a47e78fd523a2457c7eb8643105a20a42b7881d048219843ae8fd9081206f40dd807f01a638a400e91fb804a00fa8e8cfd5022e46347eb8fd50c8601a47e7882d104a15bc8da86610eba3f6420491d100fe039c0df51f9866608a28e8d05923a134ce0908d331e0d47de78391f5812e043a417c3f3105d47ce71491f1803a01b28f7c12d1e0d47b625d856aa3d7039c02e51e988de12d4214406980d2121c8e08fd0a3cf12fc81f51e58c8e221a8f1c4430e5d47868dd8f7ea3bf12348eec5f10d41476e71491d9804a01da8ebc07f036e20bc02e51d5849a293a8afc241149e457c71440e181c203a418451d3891a10ea8afc07f22bd474671491cf804a473613a8078a393009403c51c78c8e0892034d1b52386471c0a18069104a41648dd51c7a36a471c8e08fd1236a04ec8e48a4f00de38a4000807702a647328e4d1c11fa201a409d8fd5236e3f5c13391c8a39b039c25a8f072397025c05751c99fa235cc03c906100f6008c0128fc502a638a42468f070f2e0dfc222843aa38f20cc8e2d1772387008403751c18b3e46fe27c9130a37b01bc0008078a377099c03d51b98c8e089e1338226a36f209482c882d121a190c137913b00f201ec2a38009110d46be3a583c90685461e1379060a287054c3d09141800e01da07fc0ff110d44ee321826f0d21441e2cf84f9091e15b2870c5f1087941061008207061140fe016842e9e6f0094412905900f12c86237842493c3416449fc26720c124f61338078925311dc8c3492788ee125a491c65721c1248624789e0923f123c89d4917845e294248ac4e31641244e388903e8bcf1c442f345e98e2217a22f5c7110bd5179638885e48e4b1c3439247a58e1e1e923d1c70f0f4510ce20b8432885b105c2164431882e10c2485c60518e110be20b842e920f0ea4820490385aa441a47bd14308ee4502453c48d120522762478f36912f229c44b4853914e214a41ec91f107921d644e887490cb2274432484d913a213241dc89d107516ce49185b29117248c445400d9246003242fc92310bd23ae4948912812724a404948e59252249a46ec8e5127d226e472889a91a3242c49e48cf9216234245ec91711ed22ee48b88ce915b245c45648879242221a407c921101d22e64908906916f248446e46c7922a1b1a2d9c8eb0b65115e45d8456916b22e422b488b916e115a444c8bd08ad221e45a845685d7222c175483d91120baa408c88705d5024e41e8092801b2044006480f901e0032830c48320c144b638a912ca21b0af488650fd8e3243f21bfc4a306fd0a1638b8284a1ef0cbc87b50d18e3243423cbc0670f2d428638a90a0a1371c5484d50a38e2a428a592c7151649427638c909c8223019c088410d80ce0432089c0670225045603381148f6f1c5c3db434985aa0d221a3c2d5068d1efe38b87be8f731c5c3dc410f80ce043a398c7150e611cb638a872c8e571c5439547bd8e2e1ef22fec7190bf9180638c8600a0871c6482145fb8e3217ea2ffc7190bfd070e16b81c284131c6c10444c98e361322265c71b0995133e38d84ce94231b5c50850b78c5642da034c0691d45238e48588e280d301a47e28f7f234646ba8dac2411fa946ce2f786e4a363466c40d51af80d23f14714801d004a3f5439784431fa6094c0fd8890a35b123423651ab8f3a32928adc4fd22b546a63908afaa34f081c100815d234b056c18451a380fe468601980e7088a017a8cfc73f0dfe173c372406980d23a8a8cec4491fa5464625f8457085e22dc49188aaa31711642308532921b239448650cb8b9e175c37250a788961092466c79d0d2101a60348f7f1faa23345b3c5a3081201fc479c13b01ce0702466c46f0b46467425f8fd109f2429a454c0e716cd20be2019174904f206c419803f00ee139e0698143037101a67ea882f1efe3a8c8c8919d0e5e01fc751919108de045c7ec802d082e11242178fd3115622a439089231242209c46688f3219615cc2738069233d432e08b84e909ca034c25384290b8202bc30980112195139e7ec8fd30e4201fc6b98d6f09ce034c0e083f30806428c8ba805d055a0aec60a5175805e462a273c4e909ce15fc25391751fa1467e8cc8fd4a33b00b420b8e29003a10bc455919b9246209c8ccc25300dd464623784bf23223f428c9c3f304fa0b228c7c02100e520be417872ea31700c41844b67a31602ba417c82f1efe463c7474a758bc21832418c24100e520be8c98ea3005a105c418807f1c520074036882f104e227449188b3103610bc01f84bf09b2135409d84b51fa2167c5b3483194ea)))) (q (q (ReplayFast.packedGroup 6 0x3f1403484711fa615046b78d73091e3f4425f842f115e233c95292a3094e10a429c80e70ba217643b980af01321b92952cfc51fa212fc03484711fa6150429b85330f0a1dfc256872b1fb21324390857f19094a8e2b985a309ca1c847ec52a1a2b61b94329846ca53f17548f4529d9116237a94dc47108d949fe324888aa44b489494b927ea533121c8e4529780d24a5623885d508494776327848d0d524772949c4f909fe3f447839277890e49da948c32503414a3e04c84a4a51b10c429f9060a44b4894221927ea51709140f99289949e45e44f95287a2ee4a16119806ea50708e4037528188e217442ec841d22b614e4334846ca4ff3f4c7518e29003a00940fd8041103645dc7148239149d49f628386e4a4f745e4037527988e619dc3c2915b08d949d61e28902a44b48947515271a2f2293a912c0691f8a120c714802724ea3f5c327844b0d5208e4527882520b241ac830842f04ca12fc9129270a4ef054c03b52759c5249ce11c8a4f104a49ae82c91ce93c32784412526389b21462826d05b20c12216820805c8a833a8c2a0924b022e01a44428fc524c63dfc935904d1fad49be239926d8efe19da826c03308e2111445384251fa6170401081f5209a01ca935c02100e6418c83b5263a3461502442cea32496045c92c88851efd496649f9257906645dc038488580d200b424184171d46492c08b8021110a3f5c32786ad02763f3c039882d104a422c82c905520d6203c0968f0709ea221c92b82650442041c0a98fd1091e49ba92bc02d0906088c07d807ca3b7203c84648858c9209d4925811700422212846c82500e515062a092591c523a8c00e924b022e01a493580731fae20b441288292116416440e908c86330c64930508d9d4609643278025003a1ab4931848d0d4217c48468fd28a8349b47eb8fc500d2193c7148ea3003a492c08b848300e620b4412882b10c6416483588d920c224fc8ed82651efe1ab423892570cee1d4c2a09271890638a4013926f8d4217742184541a0d601a4327811708ca123c7e881531e0e04c47e792270a82146a936c117249638a4751926b803a473c82d8072a4d32034405873f0f7d499e1e4874b0f7d43e62e990f8a4cb16d42fd526384ca417682e91c88fbb1f743c851cf8912473a930c8ef05d5497e1328296a4b338a4751801d2496045c92c8f7f03e601cc92ec82d1106496e1338296a4b33a8c03484711c5200749258117027604b47e78f0709ea01cc416882b10c6236492b8429094e147428c87530b161a0435c8fd8910b221403952578b8217540e781fb1fa5495625084caa4a7193c356867aa4a3193c354867aa49f13bc28c505781da415a914c4ef24514936873806ca49708e475152498a9a238c457524788e2176433f87010851184630881c70c1949163808790a48741ac40c524188e21adc2ea867a80d301a4751523f888a00cc02f520b8d5e24843d6920a8acf1e4c55940cb8f5a159a063c0c70196006a91ed05900ed48ee424883700ed48e60128e28a46f1d4c331523580fa4144112523390be073a918c175245f1d74332522d804a485a915c5f1087148a62ba8518a0ff123c83f522789da13bc2369225891e3f42911c42324431c142ed521f894e10a290ec75d0cc1486e85c843aa43317040e75217848e099c90b883300f1485e43692158c8e099c1125213903241ac2175211910e23ea906d20d0449483e8ba805ca41b21d43f1520b88ce1a72904c12100e1481e03f8409036d1506012848f091a3f447e28541085d48162218426a3ff3c1c8f0c12d23e9448613a822491db23b41f349bd904a01c20abc6a70ad6177425d843280d301a47e78fd502ae113422784890906121c7eb8fc51fa209044de8f7f2242050c0af8f07024201c4412905920aa0414003913ea243121c7e88241224201c408b8d32a243113c2448fd709063f142438fd1137a3dfc1208475105a15bc44186610cbe1d4c3ae8fd90b4224843d6846722421abc6b8c5c71fa526f612089bd0cc224148738a4f234638a24dec75d137a16847ec41579faa09040ab91c3028601a47ea882520b235c48f051b789ea041a6b8c14320b2476c7e78d7102423c1c32391b69ae3050c82c91db0c8e47fa6b6c4090d660b220abcfd50482055c8e14b1388aa146a1d6c12d2395055e1d68f7f1faa0934416856f16263f5432381568a1f141449041a38346018a0abc0691f9e055c7ea875d1fb2143c1d68f7f104a416487387e3001224f21d6c15700d23f3c7ea82410c8e0eb250dc6f90c2e16d42ed49bd8ea61d747ec84090d66264e3d688088c6b039482043e98bba18d21d6c28b105a15bc87381711ada35c432f86610dde1d743ab8fd908121acc28787e3083610644de8a1b0d8e0eb440a83e88a1f13b427789211fa1055e0348fcf1faa3f5c32181570286264c9028f7f049a09bc037807100f6001441981751116143c33052059326190c6b78d73240a0484783815d02b609045278e2900fe46dc073904111f6019432f85c7233948164c9918ca40709d4486868ea3ff050c8af91b71e0d264e0a186431ada35c4412899320b23dfc8ed91b71e0e04848af51b780fe35bc6b9815f02ba056c7e8904109de221c20b8fc5236b00cc2228060a2bf415427a91ff0209055e7ea8fd70c8601a47e78d6d1ae2055c7bf824d04de) (ReplayFast.packedGroup 6 0x124a999c01f255e4cc6493932f9046232a049c09310214cb611c907ca6571dfc2985329915a2312993c1b300d94c968a8851ea6470074990c65f209e01ba98fc01d263b249c0d9806ea63713d44455319852e01ec98bd05910ed4c562dc85b5003610fc21e848b06fd4c4e2f98308a623122c21e530fa0b24bea986c01100c54c2e282816ca613193c351530790761f8a982c70705cd4c0e00f8fcea4ff120493f5301802202c2919d23310354bfe0fd8044a5fb140c28092e4a5f700b42418076916b22b445a48e78b020534243802d097e153447392f990764ada95ec0d925794bde323888aa52b112494a52f58a9a12ec21d52f384de01ea978c647046a0892977c113221e043a841c48921054bb61888724a5d709d4830474b828604121e4c74b07921ee2974c3c702254b9e284850725cb17442ec86e4a5c712ec3d68570a5c313cc83652df9fae4adc41d88daa5bb44848289060a5b7134421752d9828a476295ec02525794b5e25f8c5c8b7b078c2de81c2a5ab111439752d3896a47a405780b30e0e03ac17352d189da221a964c1eb0b8241f2963c14323e9493e06684ce841b081410652138dfe176a8fec4f723e7121444348e1823213dc0a3854d11be238442388ad020a001c217519d846641da8b6c4d50311438625184cc9faf15ec9274fd3826a025c0894fd19e8245a27e7d169004e11fc25f92129f8b11b4089874d06853d0640d917723e13c1e04c84c509493a8e120865e9c53225c3634d738c9208926b8c48123f935be913846c80d33a8c0108e291ae23a8c0348f4121c23f3c093806d105623648b68fd31f8a00cc0348f410b1a35bc6b98471084a108c2ec84a7245214647e884ed09ea122c783843b00ce1314913929a9fa745b47eb92951fa545b60348f411f9e049c8ce916d1f8946767eb919c9fab46bc2b84d719d4600846b8484589ea05140828845031135c69638fc51c5200cc8708fcf00d23d042c68ea3024e3f548b6806d1056436c8f980972592050c0c480d300be018c04381eb04a6082c6b8907ca5933f3c0348f410b1a049c8b692c90b4e3f440a68b82a593141496451f39056236486d882520aa43847e780691e82163475181271e0e050427a8145020a14640c4808d094e034c0574e29a1c23f3c0348f411d46049c71491f3259f00748b5c02522d54b1e7ea8ea300424b1a966c4f5028a48ec08252c79d4601a47a090e11f9e049c0168483256a01b4783882520b201dc95b81431fa2141404b81151d4601a47a090e11f9e049c9634867902e219c0ff52cb8d46185435352c9822a4b1e19990638c8e0904114906300e13f5e016848300d23d047e78127256a01b4783882520b241ac03b92b7085e10c40a18fd1097617842828fd7091e4b162b8856925871eb42d652c1a0a201ea95fc14300ed4af60a68581256e4aee0c490db106d472e09a91caa57300dc18452b7890e053403b52b5805a120c0a28119256701dc958d05b00d947de321865ea1c31cbc75191f721c112de2398785096e14e294bc64f20ff019c83f51f7a3ee01a47a0929722d947de08b916ca21f0f1c48150e1a21e3f1475190e11faa00b424184731ade35cc25a91e923ee17442ec883522b622b429c842f0ee612ec949d28f0dc9443e75190e11faa3f14887882525254abe0fd9078a527045c8cb510f805a120c23980691e8241648308077252609d40a2814d1fae3c1c7e8864f091e443a870c0691e8243847e2916d022e4a5e08c8f0709fe47d404b9239888a12d405780b301860c8c077523781b247ea8b6c445247201a47a084451c5245b48f950e1a1c2120c20b8647048211bc94b883302ea222c27684b523d214e42e09236a52f00b424191f780d23d049498077028605148fb50e1822e00b424180691e820904038882520b201dc0a281351e0d417e24690e08673099c82f4337866e0ce483652258c9e46b2034c069244a4a5a948c6fd2521460e03f9182a44b01a42249224a49712fc9254f7f864e08422a0c0ad0e1202ba150c745068901a691280e71d4601a4150922508e210942ec85c11fa615047bf807f00ca017c103801105ce02b27bfcf7f255b09140fa907c91af12fc91488d724954aae2d18536a5470c84173524b8902178421652278ca647fe32886e4a3af02b44c580ae9a6710c413285dd0d410a869128ea3088a3f1495182a11efe3f3c01684830a82099c8308833106a45dc456842f097e3f441198d3300e10a868ff8ea325463f3c91284451f8a01a42388fd30a82008407391d71fae193c356823905422094469807302423c1c0338097244e41fc0578fd1094e10742ba86770ea6145a150c0690d5a193c03f802d090615046b78d7320b241ac2178431097e17747e8869d0d421ed413282a100f9475e91284451f8a00b424185e1086222ac436924b22410a860a191d7054206da954c86d224147fe7e99225088a4a8c7e7846508c611847e2802d090601a423892a9244e123c7e884bf0aea10bc45788e30a9a050c0a991fea5533a8c912844500423f1401684830a823f5c24885e1086222ac8bb924b1a6601ca46bc8ad11ad34ce0908d3302be3c1a952c4bf085d4a8e912844500d215046b78d7325464a92953c2392243192489052a5a3d2039c25a9281002a02ba951d2251f8a00b42418461254644cc24852a388c2)) (q (ReplayFast.packedGroup 6 0x12ec9e05437804e10c2a1ac7530cb950ce0f98040a8630934037542f8ba21764a16d15b0a613f460938fd0a857146c92688daa853027c252542787f20b0aa12c7810cf14cae27c859d26554eee9dd8070a5730074a0d4035806a4ae2a11d1431049126e2ca849aa843047c8a1541fa2ee4db61278070a4570d040364859a6da2162207c48d24550ca6194840ea83b0bfc17780eea837009423e9133a26600fa4bac025003a25d2a0cd0950445505e1598410a82b165c24a53018b0a125202ed30100b9504e3188212a82311bc214540f89765036241903ea81711f424a503da04e40f4796847d2813054c8ec5407849e01baa02c13f01691c0629387010f19500e2ab87eb0b554c462669311099539a6386831d017220f25a5c4cb16452d261b3836d06b630925a3cb4917de2d1c1a68b4a97df2d241a8835717dd2ff60128e6900812fe62be849497db0b4c5fe940317ee0d7c5a34b4996922fb41b18bf8a8072ff41ac835716a52ff616a82d317fa2fb41b88b48a7eb0b5416993f4a7e3500c62fd3f118bd500ea008241047e3a3aa00d3e31d354f2e9e58e90a7ff04f41d04c01a7fe30045fb834d17f94ffe9ff8bf906b22fba9ffc35306ca2fb29fec13b096a02ca9fdc47d00f14fe609e93f78f0614d29fac13d08021e0c1cf53f383ea2f7a9f8c24d27c54fbe4608496a287415482c848722854fb6355938c8b9b17348ad53eb805a4e3a9f4c0c900354f9e2fa8440a7cb119c23087190e2e1a9a9f1c245049e3e1a62fc24704863aaa62dc77b0e0a14d258ec02500e92c6e39b8c6b0ed624ce472893283ff0eac14881d503fd2c6658c8c5b1636135c58e4c5b89b613646314b1998b62c642718c5ea7c30a440ea90aca7bf11f403d53dd805a120c03e53db8afa4f6623c849aa7af11f424b53d588ce116c3558676a5db1bb497653d388ce11849e8c7190e2e1a72642c01f18fb00940204c7b806a10f261fc03913212e1661f8b6501ea2e123d0d0530f412c8e591891518ef31dc26c84d518f931de63d84df19092456270891509b631da9e7d17500c54f365e98c690c1631c29e5c4bf1d2d4f26412806ea78f190c23d8886a78b190c4db49e58f5a27929a0d34109314f0e1268660a783050c2b453bf904a46629ded14102094eee8498518a77311e49da93b791864eba9dac4ef08f2222a9d9c47d23b14ec601684308a7709bc34745358a6a116c29d53af8b1212529d6c86d25e14eae14c887910ee45dc82c806f000201d29d4c119049a01c29cbd17720b24e5c03653a780be01840ee9070a74b1e742a7432d865a0852163c3fd058d4e8e0b1816120811e5e0988796a743415c442539f81d2100c0e043f381ce0fcc1fe840323ae45d404a8884a73b03ac9cdc2e30159221603f8884a73320b441c806f272f000403b53958c8e08a2434c027085d07fe18981fe8f47196412e4681a2a21262319c633164919e633c845d0d010fae282811083ff07fc43483ea8e831d043a1846c87730ee43d15393888e00cc82f539188de11b2855d0b72156109a990c80b10121bdc5924c6f8042171c99046f18e7a448a28ac6f10a2a1daa635c7370f45319e378831506ca0b325eac3af07cd2f461c487b8979f319c5ea8bd10c0a2f3a633cc6b0c1618246334c6b98de181c635538f88fa125c9a18078a71b193c33e538b8e7e063a9c4c4f9091e11b29c3c02123314e1623d8496a707094c9c0c5c720f94cde20b9336a08f1eb4823537fa6f635c29bec81311614dee9948926a64f049c993933a8f7f0f3c3df53738b1e124a9b1c88711f61982974d2e923e932fe034844b197e4dcc713841708ee165c9b18ddaa6f316740655363892a230c8bb93631be24de47158127232d4de604b91e9026a17548fc8e2ea6ef045c28d5375a68612524c2c4b913094dce0348cbf26e3165c00f936f88fa1254462936d903a48da9b5d36703664cea9b4d0e70f754d9e00e9365824e01b291ec4770b2e1254462801f103a45a28e1c59722d244ce99784948197123c0654e69a47a206265fc06908fa112c7348ddb1c4e38547028417226632f465f8495118645dc9b18df1025a025c8fc8e2f0baa1adc21484b9096247fc11691c2a3f321b43238241111613b48fc8112a6c723549af8e2f0baa47a42148e2b094e048427a8518a6bf21b48bb86470482222c03880f9045144ce2b985890afa38ac8df8e2c9cd301a423e8e691d423cfc00e913326bb12549adc8c322ee4a0a899c5730b1215f47e391bf1f9139a6013806908fa112c9ad8e7d26ba125420b88c120d610bc25f8ea71cd2221c9af8647094e3aac2ea84289cd313b48998e6926c304b40af91f4a6bf230c46a88c1082e221c93f86410c8e3ab475586a90baa19dc8f487530a2e3a92899c4ed09ea44cc752535d8ae616242be8ea5237e3a9a9adc06926b311f400e934f25054d5e38a8636a3ff1a0433d874123fd476e11c91daa4a3175492853558efe168c29b84670ced4d3e8bb934f118612529a9c6530ca212cc9a8c4ad0dc94d3e0138825105241ac40e803f09b210ba9a6c40905954d2e2b7865ea6934cec0a2923d11814d1e2c88145268b11f499f8494a68720ec4655341910e230299fc8c120b2476299cc23b26714cf60a28076a677164424a53398c8e171c32f81cf10cb219448253379ae2190c45a53359182) (q (ReplayFast.packedGroup 6 0x25a41a5828f142e505c05e90c5036a06bc4cd8a0b1466260c1ab8a0125224442147c34b016e02041858a012522533c521828f13a10c2e1a694de851f0d2c12f8a410ce229141a987d1141601aca61829113e902de1478968810325a405b830b01010a3e15b8a4081030e1450580b700ce279c04090c52176530c50b8a4513ea0da4147832507033a3c1208f86864b25a487583851416019c04083470d9642c417782e681030e1450580b712d20204592910b070a282c1c0899b06961f041708a472206291439b8969016e020414583ff142e0ebca8489d106260f9445088e50a2a28b4384889f143a53a429e8c6b13ea0b0c34586bb147e0c9452188070dd21dac2858a230b4e067c03f89b90896152421a8a30aa130ec44b4510b870a282c4b480b7010243ae0c083b1857a29020c0c9dd13a102064f394e3010227441498a170802021a040c9e729c643ac50b837b0802266c1d8808100aa260c5208181100228ca875c28f148227d414186af22150e161c28a17016e25a487582b304b943ae1c28a17016e25a44f390eb2a120ffc043550b9482205640a89d0aa13279c9f894fd054e27d2875c40908024fc2319c6fb0c650ec6a7c89e6870b0e144f380b712d20ec44e8829321d62942888c4e3148543ae10d89f5164b0aac52043b1870a0ec240ad10d14450ec61d889e712d2021415186fd843627d21d8c96900b2288a1c2c0b712d20c2e8758a40859b1bcc16640b794821f044b486b90d56021c141817113ea02dc521830b070a282c1d88a170dcf06d40d78a3309c6260a1d8c3b10cb21b9c522867129f91b9e18b86e906a61cec1f391110ed10e16521896900ce0b8486290b1068e42ec40382ff0db606c42d089830996136c518430b8d721aac14189f502e21ad432c87c106961e04a298a45142e1ba418b83ab07ce228447287690e761cdc50582e1148d02de35c86ab050627d44b4808702e21ad432c87c108d6117c3fe87e50fde285c5238a450cfe0eac387873704b20d2c3738b25061627445058291070a02da373c6e70dfa1da4500892d061a20541f3430b859e0ccc50b817112d21cc41928b25213e0c2c1cf89d1130606449f080b91371541e3178b2eaa0b0c7ca81c70305cd54063f9832b0a8553fe88c94fea9bf0d9450594df148953fe06180eea9fb086c4f354fb86d20d3c5229103141553e611c823b1d1153de09e94d8a9eb1bdc39554f394720b32a78c0671baa0cd46ed54c380ce530aa77c23b1dc953b639d9122a9d70f343de54e98f8e1e9639b87a4a9cf0f141a454e589ba138c51680a91305538e528825d13cd53861e286a2816f02dc4cd488582c2058c44254df80ce0e1c85d54dd93be0a7c4ab491b8ed6239448d52c189124b048905477891251daa6dc59f0375515e24c88c3118245dc82c91bca24b13d4a2b912500e153663c18536a9af005488e54d5856e021aa69c73d0f493d0600e80251e8201022a2c73d0a8a1e92a68c6fd064900ae014802b107941764129059105a422c82e444d832206ac2b64325864a1cc205dc0bb0899527619286fd05cd22662418d3286eb047c19a807306ea2264415444d817252742268076a99f11ac22f832104b2098417382b10e0e1c0c33b54cd8efe097a1bbc3772189532e235845f29931ae43c0867ca98f00849ae54c591fa1982a61c3c5216153063c5867ca97f08cc133807b01ea088aa5ec00900f149661199258a9771c8457754b98df6427aa5bc1e5050d52d63d881630ad952ce016853f8a7e35c2a58c2ff099552be81f88c0a62f01ec98b8298a95b1264a55c8c322ee5282a54c12700e1529e14b83130531529641294a0a94709240958070a94300849425287924e4a1c461549f8f121b92a4ec08f01720412a22c2432889526e82c93eea813121ca04549988fa24f2a4bc267292b24f498b8296a927350c9c4513f804a44fa01ec03d052201d2a32c02728ca249aa48c01f03e6519aa47c68f121e0892a3bd47700f152360198060a917230482c92eaa91300b46b85201866a1924900548788f6163ca42c76126e6520e8a8851aa8f751ec24b54818052052403b547f8286034c0dd547d893a51ee4619177248551e6459883b25d551de41c890d0d2151d6009841508794abe00f92ae99331e7464c490f90ea243aa39c033087951c6010946f88fa51b69ad8496a8d7007c02154698286034c0db546788fa009424b9465a65e0102a31c4f5028a041a921c0212505473640c9059239941e60139079248635c2a30c26f212e01c2a2fc40113f704e40e0487387fa27ea229c15d036d1146228800b08a6517419a8872a8bb0cd40918108a8b705140c5885710aa211c82c807b00ea113400381048137026c0ad810ea8b3025407180b0a8af04840825455a12601c29ecc57727b1514e20083fd0d85179e16783b3111916be0eb85af0bcd51461c88792a89f05345fe544d88f61262a25c0670a1211b281fc483207d4dbe2cb936ea893193c239938922e211b249ac9350f4934ce016905920d634cc03c54478c8e08fc19a88899112422c9ca544587ae0a6a97cd1e7005a4be44595443804e12fc924842ea88313d408e8104a87f04a42bd84ef22fd50f60928072a87708d43239439893223f432f53c18892109297ac4ef116e41642bd92b7029a008c97a503fa0d64164016903f00ee) (ReplayFast.packedGroup 6 0x4be624192f897df121ca274b4996922fbaa74c47726754d56239935498df094c63754e588f64dca905c48f2415517627a945ca8c70474a3154b58b4252d28f3c48323cd50f600e943ca1c70954871491581a624522d9c41b0b6546e611a91b8a763120c9d854d3876a534aa65c257299516be30385aea7cf12349f353f98b464fe2378c3b50de1143e0af850ea9c70e34a8254df8fe244b2a6ac0c5132d0dfe38d837ea1ef1be487b54cf8c9208a2829d0530215530623994c0a82f01fc1fe82caa807160c24c53f1822e4b1a9d6c4ff026214da1dfc3bf050d4e6e3c590eaa6c313bc2a6511789de15dc34493d9222e153a99fc23924194ce62539214905f025c89380e7025a01fc03180ad06420842229d12701ce04b431a882f08a5485607383ac942b285434e4db7a42a36da99bd17500bd4c062da861b20854bd6070939aa54b13e4942c59f0a65461623e9184a42b485411c8d16a42b345c8e2d1c513cd4626010911193de4a12886c8c126753ba609a8ee8a2171114212510389fa4b9287dc477286d43ae27f81370a714396097833d02ba043231ad0e500be18d403050e5806200bc82b904100c942160af8505025e043a7ecc14304ca01f229fc02d090614fc8424eaf9d5e3f6286cd33b036652a2839c44920e543164618f089d5f3abc4f3409b81360c22757d17724863aba784c47d275d39a68bb919698d7165c633d4ab09392c96245846c948f230c522c86d046a4852521d189085d290624a92f71185209e01288268147028c00d4a3f8a4611b2519c479260128c601292b6945b23ec84a912093a3007c4e84a23803e07cca324a1784ea2a5a505c6fb0e55280644c88188a4312b4290914693eb09a484c49efa2ee279e46193d693bb105c277847f110d27460fd9338937314149b049b188e210a24cdd2450ced260e013829292d3009c412906b052524ce277851c8d03146423c8680925711f4440c12123e221068bb93b6902b04849dd476b890e4bd23b4c44508451c960fd801f28cd1bf623e933f267515160f9822f004a007c2a246e784ce11f424b93ad11851a9604b81148d3f121c03b45458082145640c9059103621b419c4435805a4cda1f2c4a109910ec627791f2870b20b4431837b839e0de62e091e886ef09140394325870e49d218dc6a508c61a7a185c09702190a4e23f92a4851f1ef40cc83c307410a1639d876a8303019c0beceef1e1102f618d8724816f0ed42a2408192d202f404083b113a1020605b89e7010211ac22f818102fa19ec11c94ee82fb02dc4ee818102fa290c18d80bd0516279c040896908d6117c15f82ab142e27d41d594fb07ca228c44f891d143a0a1450582e12206291c522867f0dd231ac39286830c061af2142c0bd12d20aac4fa80b729f9060605b817d14860c6c05e89e7010225a4235845f051e494c33d867f057e0aac50b89f50faa1f2c1d581d51466291c82482e1050a26e450582ef059e0d3c0c085ad0f16540c4ee428f82fa290c18d80bd016e279c040896914820afc1558a1713ea1f443ea87cb075607545228a33148e4124170873f1372282c38082cf069e28b40c0940309a628c20c0c17d148602f4145896902e206c41f189831cd2228a0beca4101024a4405e80b712d20af40c040bd816e02044b4846b08be003c05e867b0cfe05f452195070dee44b4395862d136105f60be8a0108be11ac05b80bd0cf6279c0408969010e1b9c50b8361051e28cc3ea806b14460a4c88689d0851f05c418886ed033e06c404289b9130600ec05c884101bd05f605b846b08be02f433f89e7010225a49488a4302fa285c043828f146606c4042898309b613845118a31145a016429389d10b4a0a4c2ab806b0f96291a147c08125225394521417d81024a4452180b708d6117c05e867f12d20e343738410817b05f452180bd142e02dc4f3808112d20a3c1bb8a0b0dce439437e428f82fa290c05e8a17010225a414789f50dce4392147c0b713ce4fc405e8a1712d20a3c1c98087002a06bc056428f817a285ca7180b713ce0a344e8832714024fc41a5817d148602044b48067051e0dec1de834908261cd40da8324851f02dc4f3821b141505f605e8a17016e279c04089692a020cac948817d03421b2c9f8830b13ea0a34147430b80ce43941df81a906920e8a05ec0b713ce020405e8a4329c60a4c147c9d12a0e290205ec0b713ce02f43e58a41148e0b8486c86fd141502f605b89e7010225a403582932a1502de05b825d010202dc1858a43051e285c1bc8a450fa201ac37480bd12d211ac22f86590cee0e144fa829110290e1614190d90d06291c1d7873718d624cc3b44379816e09743388a40861702dc040801525220964185912d073202b2185c28f142e02049488a01061a02f405b896900ce2914185950713a209741bc872b21421ccc36586fb1306535417882ef145a05c41a4827f18ce27bc4fa8881052243ea1bcc9d1001e180c31686a90506021c04289f502e200ec03181ff03621f4c519430b816e11ac22f867704b90a3e05b808106160a3c521832b03421bec12c8015071e02ca147c30b140202f405b8969051e0e441bc838f148a282c39d8325036a021a192c99b148a1bb41888a330f9e144c3b594f312550a3e040828f12d10c2e040896925220e2c521828f8dce505a05ec0b70102))))) (q (q (q (ReplayFast.packedGroup 6 0x591611b8ea0ac8708dc67456418b2215dc742563f88f611e476c5621824e5882294c529016128f63678a3cac0b10242d181c0a93f095c35c9604870f0e1c08947778eee527aa89c5912a2558f62c9900cac7712bc04c80ae9bdb37b409381191bed56866388c6d0c122f4a083c10708aa08a2a20d441023e04ac79454419e1a04847ef529380de209482a9059105a422c9494ef1ab423c340928ef0a2034c2c0894395872a02c219ec595220104460ae833d022145060a2914128813da6b1d812502563da2b1dcf47024e3f7ab1cc8ad10dd2fc60e48bf0ac630bc4b1842c584ca07ac1625637847a01a2b1ad5fd23cd58ce0909142ac630bbc14442c5858606d41625293866a0514b189141020512de23984b70a721dcc9495631889e08a2b17d55901660b64184562d84ae19e43c391fea50b13e409d9284ac570ccc352562982720ff40e0534f88ee4d3aa12c2572849589e2338538915301fc4545415918650528b5d16b00d958963b0851eac47121c4d9562182323ca2b0fc0972c3b04b4056561b9ed204847785619828a5102b0bc38301655856223843aac27048478f5611827229e26f6cded1c11583e82c88c1093558360a1930ea74b122427b81532749549635b9524ac17053497d54938bba524a699c483091e34cab00c27b2c01582609991f4ac0f0fbc8ba463d8e321c5431e560587fe0b2ab01c14325f5580613e8308a21f3ba47e9910f2a7957fe41191fa82f701bc8bb88c3104a416423e897723b205eca0555fda0d62092afcc6bb2bf1435686a806cabf70cd49ca55f987fe0b0aafbc241125d57d623e88c3118223148bb9059103a47c48ec817323f557ce2cb8e1095b71e6456d87cb0f9a2bbaaf8c12b023e3c62af7c753073957b64649384abd717c42078c7b0d3a285426586db031d57a63ae9564abcf050c1f555e5806610faaf1c035098e1102af0caf1035a2b62aefc6430cb926ce01289b2abbb1c5c18d55db89de145aaecc5dd2b15575e23e93d7268601eaaeac4550a2d22a609d88a8aba726e478c518381ce460aae8c4770925573e46181752ac9573638a87171015572e1208a4eab8f571c0e055c5ab8a14d2ae4d15f1049571e06181bcab8b52e440655c38f32202282fc6bb091a17c482f8c7b2b62080aae0d06b23cd417e35d905ea38f01bc416908b238d56fe22c8568ab7b20d445691e6ab77240c8d78808ab73050c9ee548d888e5232adbc7bf037556d60908f40ab6717c4823505f891a17c482f863d18f600dc39483092b6309f43d7831aab5f098416155ad866a047ca0c908cab57049c8b3c75d22cd1a3638787110d19290e0138a42aa7b04d4a9e54598a4e0e7a8b6c4c90d9e1284aac945902720b9a268c4d122d956a608c8188ab4f0cd4a0c55a5827e14d2ad1c06f218345dc86055a1823e04647a353f7827e4fda088c1310221567e200812f037556761de837d1205566e09d8534ab3307942ff559789fe045284bd0972861562e23d958aab2b0d4c14c54aba956249aac9c61d0d7d4f4e9e98a1eab23097c602558f8b3e13e448f558d8ea60e7aac5c6430d1d562646093d8ab0f162499a558588f64cd2ac1d3db26520a4aac0c8fd092555d61259574aaff083482b8064a6ef1d9c9bb557d8ece048c28d557b918a4f6aabcc783101955de9ed8ed6aaeb1d9c3238662a9e753cc4495573a0d6260aab8c3c30f79524e132831a8ef71deca49474d8e9a0d1aab7c5f90881545e08d83352a2d45568aa9074aadb0e5c05a5155918a20740f99154a27b191c89e556b846241daab4c5771c15559e12587672acb190c330556392461b92ab0c7b30ea1321e3cc86a696632cc464e84db190d557e46093daaabb0b6416980b0aab7000ca204a2b892e28ac14b555981c6025405742e381d60b8ca02453b8bc214eaaabcee91ce95556132954eaaa73ba473355518266044a8b0c24b22c10346071809501a1553e323823b0449553627a9446a5e344a4978554b8b0a25fa989c4470eda4c4c21e453b8c9214eaaa4c3332729551e2b79542aa8b092c8b75543846a419aa9fc4f52a7d550632381cf10ca198a9b1c64326c554fe08e8518aa7b13fc29c553b82ea21e2088c4ff02211a9628286a4aa730f042055537917221da7e9c4ff1fa53bbe2c983db03153bae7778eeaaa6b04940958f58aa671a940a0553189ea048428d552f87fa0e92a96c45b08ce19f2a95c47b093554a623d84771c7939762bb858f1cb9549e23b84791c6d54963c586789eeb15dc2c78f74aa471c64220552184ae5302950c47325413f5e0938fd6aa3f11cc33b84670a61547623c951b89ee221a8f9c4ef0c9247caa8cc4f509de3c6aa8bc4f7028e041aa8ac2d905aa044aa89c5850b3640c2a88c133258d49f6284927caa1f45dca84550d88f64ceaa85c45b08ce19faa84c8c327b10d062c284790681440639084ea8e071d1438191011dd21e42a82c875119553f61ce812f069153ee38d80cd06114d5e38c9356a89f04e407081b6a7c311cc3c5813d12f1233624288cca22f113c88b445380fe114a31ac07f0c6910d6240843486eb08f41ba52018246480298ac31327c11b5636a9314a3b700848ed52cd823a4b32422c11d1089238623f88e0a47348e43974515845e1452147d0ef051d46f623e91bca58309d4960512582424492a21c47f2885) (ReplayFast.packedGroup 6 0xe8e1d1893e96fb09fc5be436386c62eaa695ca47124d2b66828954e956f099c55b4ac995822b241ac8ad899a307cc6684b8183e633025bec267152d2ce61b2835318512cde13393ea843b115428e40ef99b603bc10e4a878482269600e88be843b11f410e933f134926b64619397118126964d6821d2182269403881170df926b611c821c82f700740bd49a5a70e34ba4c4c2d505b2565a4a5c47d0daf090486c421d843a0b5466a8d591fa6019c23e8cfd0b224dd423e8d2a843b11f410e8cfd0a5336341d3c8c10e390e8e82c88c120e90e7682c910c843b0bdc17d80f102ca051416a8d13043a33a44d2833501062a1a10ec2f705f603c40b2814508fa0b5409f821d073a020c657894b150e476407c92f710650e7617c82f705da1b5c16984b52c5d087609f82f705f603c40b28145131229a40418a21167103be66d80ef05ee0bec16a82d30a5203c40b291c308fa0514987821d134a095c3c583a3073a045c1e883ff1a3a166ca2d818b04ca21541d390591a5526966748335170108760a2847d01e20b5467e8591023a13d4a2c821d135a0cd46748257134a2df24d6cb7b166e095c0a0421d89ea051416a9643299a518c4d68849106e115c10e807aa99b08b427a811d028a0b54169821f0436457ca2d88d307a257bc28d545985aa252c4a48a8714d205044c3825719de2a0c97d821f260d4c3e8e1814508fa0bdc17d82f901e2059416a8083195e252c54391d9066a20ec67482571506087c10d8a850512193c35694c119fa13d43f1530b896a55728e1c119004243040364b8185aa26ac5438a2117012df65108b7c9b1b416482a91408a5314a466d4d5982860b5416c8cd5029a04542828d029a5701dc01189908dfb0bdc17d82d505b2043498595148a530be417b82ed05f60b5416982d90a523f4cb2384b50166045c09f8d2121824db2294c6fd1ab2370c6658d2b00ce261c6c6907525f22304b0685289b871c7409396869ab311f416a8cd519fa019c38e89911182008c82c92b700ee340c6a0c1430d491bf637e8cfd003a4dba37ec47d05aa1bf49b58cd5028605343528d028a530b5416c8d2b0a52370a698d0592b0d336ea388cda988b27bc9c3442188e2110c2104c3988ee470a569c5630635299e239922494cb4bdc4554a61847e511a379c2d51fa503be69880c1132234c40778d590de615cc01192b714b74164426c8c1281503be698884d197603bc6a9847d26d6338a426cd31018221346a3898780662642426c47701de354c698933b11960b5416c884c920f0c341a68987120d213641d884d22824bec68f81430a53141408a40ef8de60bdc17682d305b216742098d6501de296c06985290159296e37985731a620b547e98d1f14b635041ed811b19c6063442b91772ca9296e17c82f705da1b5c16a82d3027e5164b1740ef85da1bcc2ce86d10342359417b841309f234c406086dd05f632ec07780d90116296c53187d10f9629945338ad314c130d609b8c2c97a311dc24a930f11812b4e2958bd0944301344c846f39a62021c510859715a50a16379828495a70bdc176840b19c634c4569838f18892b4e53b81270232354c6168d1e944334c46718087186a35045698a211aa616440938a7718722bc41cc8c4584722ab261cc2d3158a0c3416a8acb1aa61b7436882f705da30e448387c10eba1f443e38d5d15da2bbc579872d0d521ee261cc6f3130d2886698808719c630d46a082d505a6165c5108753027e0e7a510caf10f061e2c6b28d5d144205d485e4ad38b2e2b4a61acd31010e0b54169834b186a2b245608ad306aa0d642cd8591154e2b646b294cd1aa530d669880870b2e0b541698acb069a2b12616c4ff2a29309e16a82d3185a309c622834d1869309e16a82d306a60d946134c2d85aa0b4c6168c3906b2314a191c0af064602caae7c47b2b9d5a4e9c3904fa09e47da5a5c0b529a22d2ab48c009278d30364168c0d23d14e4625a91e908de04fc27c8f07272214e42db8776aaa317042538426867f025c19f9550acbf04a4b2f568fa02a15ec80e568d8ece08fcab2568b80424c72849d0930a3d5a2699d96879cd2230ab42d3852d07230c8bb93868ba7008499345cd8ba61732b40c4710baa1adc21484b12c5959fe238813f0f161cbc25a91e9250259f62308538acf711c485348d18fb6234446355cf847e16443b395cf092559e63cc8802acef1d4c28f51c3803a470ab3ac77f2a3d59ce11b8ddaace307ac31b557987fe55e2a1ac5c1286959bea7288fd2bd1440e27d9102a6974d2c4c1566da69e01bab35d15b08de16742988809095a1eac372566986660452210c5d50841549612b85d52a49599ea968538a0f3007c83c5665812e554283cc1fb20f122d620b84ef116a260a8d8c01f2361598e3ae95deacc335c44da865eacbf1d9c28f51b1a36245a2b2ec02126b64f6ab2dc597287308eca1c565988b2108aa1cc6470b8e50e2b2bc4610229511e27a8451288d480690088c0acab047c9b6533f8b2e008408c922a9213192499f46118d1e184445e8908aca73af4b28c721192155ee9a5924aa82b5054037548f8c92523a9a5c8ad2af530362e0934a97e7008445f478f8db61e3a5cacbf3172a0724606564f897e320ab26c0c5099d50568bb9414ac9723f48fb56498476073aafdc23f2bf5591e66b8cd50611)) (q (ReplayFast.packedGroup 6 0x15bc46c921d08aa56aa65fd10b24421da2613c12123e12e4e23d93ae970311cc9954b7f828a4bea5aec071105a20ac2b788d916272c4c3314b59827e025cb0b8fd296af12d44544b49890e12fc924940c968f45b426746238c46426a57ccb4716922be45ab834f16b12be61b0835516b92bde32885be95c34b948854acb89f2032c88f889c8ab711bc9c445558ab615542364ac588e61dfc9f64ac1824201b255dc47726d51a7e012869e954b1bec0d0487590ea08a254dd37b21f52a5e85e88fb212a4e5207fc647000a03fc9ca488988fa28844198647048246640388001000a01dc07a80f7111129be8bb847d048246640388005022e47e2510d177233200149af49ff804257dc07949fd8042094c637844f117d0416423810493ab04b408649c985a60b64073961c932f11f48e449598a0a0b5416c8b7e92ab123c89b4931a9164e12448d34312791bae0988c2c834f193c239938881f72ad424b40f381de0b4c16c847d112203cc6ae826727fa371407d8ccf004a34c403c40fb912203cc6ae80ef05a60b6407380ad0272344c6bf8249126103ce07782d305b24ff44488dc501de0b4c16c858901e602b468980d301ce4ae466740f3912237142c480fb01e603bc36e86d1022e04e46898d7f0f2a1bac0d3923f2aba333c253936923e11bae16a82d315962b141ac8af081f7224407786dd0da21bac6e280fb035206ac09c8d7f0f2a162461346eb81de0e6e16982d927f903ee44880ef1a2601fc66780fb1a5e0b4c16c812109ea47c441588d90166129c2c4851881f703ec09680ee81f7224403382d705b2006c011847d01de0b540868c2d0286057c6e280771b9a41642bb933481e7224407782f905ae0bec16982d9073603cc4aa801b007203ec697908905a60b5455f86dd0da204bc0988d7f1b8a1e5456383530ec22b042048dd281f72244689889107360b4c16a80f3157e365c016841708fa008407d8825250503ee82c807701ea03ec8ed439b9122365c077807f199e4d6468940f39122365c016841708fa03bc17c82d705f60b5416c86eb003600e41cd822d12b2344c010806f104a416440780770286263469780fb01e604e4537498d85aa0b6455d49599122344c1cd822d1263224407782d305b24ff4073955d015a04b46e29441094e34bc27a858927750e6e44880ef0dba1b4416a82d305b2344c1cd82391afe2a941ac8ab327fa1e521cdc2d505a60e6a375c8911b2e344c37588911a2608b4b45489185f20bec16a82d308e224c44ea828b1442175461a842500722644235924104ae32fc44882af055a255c4aa834d12b122464988471144230d44ea828b0baa109417c82fb00722644235924104ae32fc116808100ce10a44cb898d05aa0b4c4488cd5066a27f40e489c89123007c01282d300de25dc44891770392230c4ff84d928152886498898d003e11f4510946d1a152886498898d004a07ec5108a5784724a22510c47d131a0094847881d118a03bc16982d927fa4ebc67e49d5931a009423e82f905da083c04289d50472293c412882920b220748478a21127a356a510cc351701275617c82f704fe338c1338a96939f0074497498d81de0b4c16c8caf004208e4037917711864ff47848cca92f701c408b908892634a54238847d01de1b8417c82d705aa0b644988d0b004225ec03f823900de20b4412908b20b24a9c6e8864f0d5a273c6be898d1a5a019c00d8987004617f403c807704ca050cb2b86a0931b047c4c69143091e372a4e7c3fd04ae0b2c964867a931b008437082f905aa0cd4ad6895704ca261c2fe86a092f74a544988d5b05f20bb4108847d01de0bdca50882d104a422c82c893f1b26261c019806704fe34b413394bf131a11140d18060926311f4570893128f60be417692950422111437182fb099a1b443988ce303ea295c510805713aa273c26d897a94af111437182fb099a1b4494a82ed0e620b5c16c894d15362a7c00d805109b6295a498cae1088a1b8c17d84cd0da24a5417687310dc20be42fe80ef00fe51c4677893115f21c8468e86b915ee182454e4af995f2178468c86ad15f524c6029805b12622642570cb9328e24a54077807f0dc20be44ae89870bfa33bc57085e11a321ab45714b9388e2109494a82f905da0844a388ce303ea2f4c337822f172530d62388c34970308e4944931f1701336e11c968a97032e046a3439b87fa04e41cd4c358baa110c2124a9783e62a5a5bfc15f02292aee097810c956f07cc8be49a784ba2a52077c0ef04ce269a55ac8c3118245dc82c91bc934f269c0778ab5046a08cc6894a4788fa291c24c4ab581de0a2c4d3808705f20bdc13f8a8584ba2a824d3c0ef05160b4c6ac91c3134e20b4441808704ce0a5c55e8aa1156a19bc0e48aba809f013c00d49a7934e528407749a781de470c17b82ed0516269c2098cdb1a3a0f841458087156d269e4d391c301de0a2c13380871579269e6ac8cdb01de1aac68c847b04d2269c67e933b118621b46b949a79b1a03bc3558d1904d2470c66d828b186a165c35a8d0b0d56284468c89a70b3a021c55c49a799aa0bdc17d8d0302d2051c37182fb16fe269c54285e10116288426595e519dd470e17c80ef05160bdc13f510d88e2175433b50c1a2a24cea6c6c0ef051609640778d5905160be417b808704fe44e26acc22f01dd) (q (ReplayFast.packedGroup 6 0x3182612c6591f5e049c2228f991f4a11dc99d88c322ee3094038406b9d3e3e940358fc11aca27f47de4d6580d63f046e88fb723823cf439791e308923e648d88e2480d701ac6e88fb71f4a35946b481a72cfe3f0c757847b00424c4e12788be9ba33e946e88faf1d3e4ba6a879242a5a711c43b450dda5ca10926e8cfa51ba23e6486e92d51c49437686e927f8afa4d1286ec14302a6437291cc0971dd204d491c51bda78e5612899cfc5118543767748f029ba311fc6e88fa4a1af4a048f45065a9662dfa7e5d64b2899359e6a1855a9ac740fc2338898994f08ec890484b8a12141c8654319a36e212c11141518b12009c20b8d671ac64ebc46188c1118a4164835881d21f610bc4c184c31f6e26e478184f5111616c403b93fb02a21a1c0ec8027003e4abc899804106321792612c2411f810dbe388831303ae41921aec36f06ba3092615c6ed21ae4bb24e9d0dd25d90d8629e87a6851b27a44e9828d13ed0d3e1a7836906c230aa651cfcb1946329c62c513b8476279a870c9e7048e0e02862c033088a48fc03090b92602579283dd2b7268628ca7f5c01f20f52b862388ae09fbf111401980629f971e648de4dd388de374a6e6c4731b990a161ac82849eeb05c4aa54c778b223dd248ac91518ed3f1620b927e9e8f122489d4f0d845e41da783c09725d13bc62808f069d571ae4a124e6982c6563a6d8c48f27a5034601780d0819303248704d3781de34da292c0f31b61055e24781568a431494290433780ce3f12167c2cf066d38be409882094a716349dd49e780d2279c7348e2f088a1cbc7558e691c5e294c77891971fbe45dc4618a530e3a3d1a734ca5326e23d1a529ceab1e1a38bc00e8e691fbe294c36384791f0f4d6c9d74f0d9d56279c22280331cd23f7c52986c70aee11e4893807f1f0e3c347f5826f0932470c55a4f0d93ce00cc2228e691fbe294c363857701ce018c2469393087a078424e882f11823c34a20914294a739a47ef858913723aac786802114a62b02448c891275d39a673491c10d8d39a6734955e97f323045fc4f6980fe41ca734c57d20b23aac23c846f13ce1254461917729423e1c7348e2f28124a347864e698066111403f907312ba447a4f3c9e71d550e760a984f70afa2d2210fc477073a461a084c06d00e213d4001888b043e042261cd34f23e1279e61c8e6913cd30e661c8e2f1f963bc608b8ef125a63da27e5cfcb08ee4c4ca20846f096a4a1486253139f9611dc4dc90c59ba21b1a61ccfcb08ee30e47a390c5251a3f7c9d789b9118255cc363528d89fe12d4774913103360eb2862cc391e8e510423784b5250a4d2c3634fe3804a3f6e13a93fa9de3025c7784fc9805a1eb42478f838d461a7413285dd25192246012847d11213d1623e8dd09e17121c82c888700124ada753c033262538b60908489028a457c41293650002000c96649e5891e27925a5c071164745dc86246c79d4e00845918fdb00d21624753940b118645dc9b2806d1e8a2c8c7ed8ea71c5a01a408b81210d8d2c8e7168b2322b23f8a591ce2d00d2180c59185730b2e3d1425a91310276039c27d955916952c8e25a846f1c5a10a42e093ed022e01a49f58fc91d4e502c460906b281a12ec82c92fb0286232440988c322ee180c7748f0b02323d1407380b529a22c8c2d18eaf0e42184c0f58b5729423e0a9f6c0691d4e5a1ca0553eba5aa38b2363c6c71e154f8e13a8ab4a437442c213845924354f0e11988be9afb230c6be88c0a72f007ca19537b8bea2bda9bac6b90efe54b46e65369909e0562642c1f319094d7e13a938ea65f125c99791faa0bf110c82f492f849a24ba99ad38524d749ac4604e2d9c5a08e47534e2d9c5a3a9c4e78068a467007c9198c7ca26711dc899532b8dbe176a0c1c183230d4c7e50a827ea61f1a7450a9170a5e70f8475752138c864f0a7f3c26f1375118e23186769fcb20b484592a69af7426c50584289af312249794977803a09044bb4c7ba8f25222429c66d24251ce663d92548d8f3c24460906b20b2230c46a9215094e025c0738541015a11f44dc8d791af61624951930f082e418497d93b1281a09940a183b70bba02fc25e91e102b2118423384ed10a6145c44587390d0e16c43638fe70ec61d6c3508fe50d563aba951c033088a4a8c031530f9f9226e479f52df81ce04e40db52c98e4231c2955c12b26d949263cc854aa3a352248e885e10c861204347522189ea15d48fcc153169147260a191e0a38f26e473946998272098a1e6c699079a1ee28e1c25327c5413682694a0a37b328c8de8ca78f96329a8dec7c318ad329e3e88ca68dc70bec37184caa3772ffc60b87c7183145b641991baa29f13fc09a85329faf3f5c09392df11b600048739364867f142419f511fa216111401986d5197d43ae8ad84b69ba7025c09a84b525a62d665ac90ea9ba315f424a932923cd37363bf92aa8d0315dc27786809b971414b044dc5884a108c38285b70bb5365e24786a70d421eb43624d93849a099c8e34d8d8ca6118c019876915c2128421d43ebaa660faa592c50500ce2c926bfd051045535f64239059228135ce2458d59806610f498080609a63220c14c4d2f8dca12c4252479782be1e5a566c3351599264e2d089929a5b1d7485e4d13a29e156a66ac78127d9333e2d68ade99970934a54882d1056) (ReplayFast.packedGroup 6 0x19c2e08d1f0c8e187c44454c184ce550ca9d8296a97f11e445f54b38c8e31baa4cc6590d5a51ee0798d4ca8f3342c68e85952871273e3708cbf08be261a4bdc6b10d5225ec35789ce9a5741649fd49cf8a4a273c6a68cf715a233124e7c9cf1a3a338c657802529324164660c8c11aa1273e66089cf19753306a3c8cc1003a24ba660cd2b198151e6453802308fa485a568c01d1b252b1e563834d15a125ee9c986a90a4a1ac44bd8d4d265e36124bdd34913de25eaa36c59500d54d262928ce319de4cbe1338ad9127d25ee07782d305b225ea826cd4d19ee41346c252a38886103c22e86570846109425090caa32f0edc05c8816820321b497b800d02024e5242cc5d910b12bc65778af10f862bca880c2fd0402104a870c5052cc9431657294c09f1308e47634e9f9d3e1d7474d4f858eba2d4a528c23514a13e0640086c49efb5884b0d4f2f88fa4cba792c245048e3b3a779c145135911ae235801a9d1f117c23485389c2b0afc0434acf9bb207ec74c4a7b94f62b3c07a8a8e9aef3d9476581191e490cee1d9833a8ff31fe42084d7394fa29fc3e18a7a830b0614a694881910231a26b8c4592cf934ee22f84690a6525fe2be897e9a6b37dc6f0811f1c5533ae02e812b0246399a2b6c45908b615b2650ceaf0d8e160c0344c6d847a56b2597c037091a55ba572c45d2c4d2b767a180689553116421e4415abca10ec246841494bf1c5438b8802830306044ca490b8782182c0b24881921631b2305d10102190ef63058ca119390ee65e9860718d90e0612a876716b90d0e1a18cdf19fe04a46754343868635dc0928d3a8687049c0958d3483bf0ef41a141db803a14420dcc1df03b5029639e8a1d04d20ee202ec06911021b1c0528f2f03723e049468ef300ba49fc70a41b980ba38547478069003a220436384790aea1254461917715823bcc036811711824164288822d0a1602947979197004a506c03b80d3028606e40db91e10b4a20043fc952d070129760a99344910301a423e805d1c2a029479789b91de647047c088811d1d01760348add00ba3e0405291c11e5d017652e8e8f014a3cbc56e805d27ae230483588c311aa465c2c480e71372297c77984f50242146426a8445281a3df252ece8f014a3cbc56e93d7118645dc2cf92a31f0101760528f2f15ba01748cb93d7155223042d0906b01ce449c0328a5d0066541c7be8ae509b65032554ce8f27ae230c8bb8aa9270e279a554cadd232e2b7c2c48f810b2a3abc25a8b8080bb465c571806915523e140528f2f15ba465c6b885a11d5e1c8457d80e729a22cbc505805c9ae32b745548f85232e4f5c57688c10b1241ac7c084f9088a3df4a44903f091e3e22554c449252a465c13190e115512b7656e80690d8e11147a28f7c95bb2b740528f2f232e449a56ec0331efa1b1c7a2806894e735cc86240a580d2165c5398f7d08ee12544609059014a3e045bf934925f529ce7478069014a3e0483a92d51c2a281e00e95f4814b0294034471d829a15ec2778b48814b029438e88c322ee3a3c9b393651c2a00042228449140e3df2052c47d014a38549b58e8e814b465c052805f247e008c7be946d140f03047c2871d02a241ec46188c11de61b1c8bb906b0a0a35c47478f89295235a48e140a588fa16442858171232e034c74781270e3a2b7c53988cb135a16b405380a510ba052c3e08add15860634255830d140d51b6747929508fa164487091cb804214428cbd1cb1f0251b4461917700d2021c74791971efa3d1436392a393723bcc0108ac0a32f51b446191771d1e465c043808523963e0474780e7022e04847799215012e12e495180aca8db01a48e58f091f0145ce27a91732a61516e2c5875d2a6151669ec9441918a50ce40e908ea84b4b948f453ed803e07ec7cc51cba3963a3a93fc15324fd4fae13a868ea39701a439784b5010a111402b8f7d239611dc77993eb267e3cba9f5d1c11e8a1b1a9e9c14d2c454f1e016937ea6b7416c95b40cb890650347e484bb08ce032a9a4c1431dd23bca7c1c02d09063e0a992c72b21361bdc33b514ba6ce049c8a552cf88fa4d221d3c07720b20e9a537c09714dd076e0ed801aa49f1d1c3db524d897e15fc272522d8b461dfc29a51858b224c9499d504fa09e01c2859c6cb2165070e2dc81c2a12315649274b1391aa05d45894fc3803e424243ac64710ea198a45ac64708fe22d264dc0c30aba05a25f0d0a905912f7e99082c88c17182c5ef860517c1182e3058609193510de1bf801b086e033c2674fc1a1620d0c04b8509066d3ebe17e82ef041d3e96243922c9f33054c5fe487590ea24126b7d64910ca550a42cd2fd1add211608e8845028a000c42c81889e7b3c24712c8c5103a309600f852983f631f20a8c47d0a5101ae7e18f991d3e01ac7d78c251f4a05440b885911576021c7128449199d05460a88e25252a3edc7e041519e7a120c0a84fc3984a30d47e0806b1f5e3a7c7d28fb788fa16240108dd184a61442612c06b1f5e3a7c6128dd11e793c0e0fd8f409ba33e946e88fb713723c0c0108fbd824246126b4c64f091e4a6a612c06b1f5e3a7c0938c251f8235a42c68fa51f7a11147cc84772d113ef62388423094e008492687ba9ad33a7c0358d691f5d30967d78c251ad338946b2d2cf26cd30966128faf02e2163432c86c50b5a)))) (q (q (ReplayFast.packedGroup 6 0x1afcac986270c5e18c4027820e816f0e640e0404f81e602dc32187c10c06196417c82f705ae0b4c16c93c116420a1c22c845f134651cc027804b04ba4d245508a5915462ac4133830f185626dc6a940b7816e008468c40b79ac203cc4978d18805711ec321868d20b209bc7a3908300f60a64a538737075e5a442a3802b1269029605b80a501fe05dc6dc81f3198a061412d948d1fbe039c043425b84de41320c2c1f51b5505de05b80a501fe03bc07986590d8205dc09d80ef01fe03cc32c86c1014a02dc0bb93f501de064c07f80f30cb21b0405b80a505aa0b4c131825b15f21fdc5f6417781de0be417b82ed05f605dc0c28117027235d45a58ce8830b05dc0778193030a33420c9c2d305b242220c2c0f301de096c0c987532aca24148738185294233f212dc1f31979064e16a82d308020e7a0c2c56f11922e4a0bbc17701e6372468c8647136d05de36e86d101e619641a5879501de0b54169817719fa061408b904f04c6072460081a91545061636e86d106961e541318bec82ef03cc321954501f315bcaf640b781fe35846a680f30cb2190c36080b702ee15bc46480f882ef198432f87670b8247a46a940f9a70a353205bcd4d01de017420081391ac2353407982d505a60e7c3a9956511f642548908d60814b03fc16a82d30ce202946b08d4d01de03cc05b805d080203e41cf8753145a559207cc05d027203ba05bc0ff014a353407986590d7e180c338834b016e3534079865904bd029633880ff02ee03cc32c86bf0c06029407c834b04c602de16a82d3171e2e341a683591722102c05b40f981de03e409c82691b0103e6079865905f20bdc140825d1715029630180f301f2191c05240f985aa0b4c1a88b410ffa02dc07c835906be2cf207cc2d505a62eac1b88b3e814b180c3e082d505a603e40528bb717562cfc3f687fd0fee20045df8bbb177a2ee439b86ed25da144c48d40a581f2180c07980ef0f8203fc18b83dd030a064c05282e9076a30ac5e387ed17cd06163e087530fee1f7c3f7866113962f2c5e388fb0de24bb4a8e8184814b03e407f80ef062e0f7430180f30cb21f0416a82d303260a149768919014a0d8c5c840a58f8203fc20087ed1b02029412d8b9c814b0294786886b05290a163e080ff178e275c1d48be508021fb4492873b1b022f9c50e80a522461e9414a91fd10ed064e3e087fd0fca1fec5e58bc5050a064c49243dd8c061f044498897123a24b4976828507532f1c3fb83a8850b1f043fe87fb08162f142c4828487531f045e38b4317ca2004142851317b50c5e1698bad08020ea207cc0ef02e203fc16a82d307a203e45d58317073e0ea66c082f905ee0b4c1348281173d0c5e1d487c10fea1f7c3f78baf176a2ec418b83e7113e064e50e857d29a503e61e8860301de05c407987c1061a064c1d483e71146227c4508a39123a223c50e88e525da03e43a987df0fde19844eb8be711f61bc4a8e94d281f303cc3e080ff05f20bdc17682fb05aa0b4c1cf8d8108f60f746ba8285185a27645a28d2101f24d8a1eec2cd13b22d145f293630ff614345ee419385aa2e3c1e882d501de05c4301819301e6196416a82d306c70e7c1314193861a1f043ef87ef121505de33887c101fe0b541698db90c0a149435f86430c0605dc1e884dd032605c41ee835100d24fd41cf8d9d0fbe1fbc33088fb06c60c34316890b977e2eec4e98bd48c5b0c341d483e71146227c48e8a1d25da275c5f383b129a50d8e16a82d3138e2eac5d88bb507620c5c5ea8f8b29a50d4616a82d30c5a0d441b1462d85aa0b4c59e834d167d0f7636e86d1027201a45d0813b0f29064e0bb8d3707ae01a41ee83d101fe181435f86031b7219c43e082d505a6064c1cf87830fea1fbc6ce858d175e30ac5ed44dd82ee0f4407f8db905aa0b4c3a98a1100d20e7c0c9c11728c233da0bbc0ff0c0a1afc338819302ee18b43fe8bc082ef180c03487c105a62c243e082fb05aa0b4c16c8401100234dc26e8b8d175e0e3c59e817712162dd226ec2fb05aa0b6426e8b9917b60e3c5a1817712162dda584cbad178e13761888c2a832719c4584819308171ff43f78bc8832719c430280ff0d7e2c241a586030dba1b4416a82d3016e2d045e48bc70fea1e545e2852f09ba2f0a05bc34b0f820bdc17682d505a61fb43fb880108162fa45de8bb317ca2f741ab92ed168a24640c98a1d016e2de2584c34b05ee0bb45d187fd1002102c16a82d316162eac5d78bb106be2cf427181a516112c2e1ac837117722eec59f81a509c62c2a5d1c2d505a62eb41ac8bb68c0b03fc6dc86710d6a18146d54ba185aa0b4c8958a1185aa0b4c1a983651755181607f86b514221b4417c82f705da09a41408b8b174619bc5d086050e622e92338c0ff0dba0bdc3dc86c10cb203cc6dc8d4d1b7e03fc17c82f704d23c341408b8b175242543388877174e1f1c14a497b8e422a7a30fc26703ea525207fc0ff12f6187c68f826701e6191c6c98001044a51e682893fa9a3f36ac444c2671375187e67b86e701e503fe07f94990a4a25ec30f8caf13a2342a30fc52513fe52cc6d540ffa93214944bd80ff0d66187c2928cf708fa51e230fc5250c8e25ec29289ff18de36aa07fcd4d19c603bc23e861f1a8e249c98e88c3118221b482c92fb139203fc68f461f806611144c389a3084a) (q (ReplayFast.packedGroup 6 0x4b9433b491b8ea6484a485d47f00ed2396356938c918f1e2c8624395872a02ba451c46f096a2d62450d2fd1ad1225e27c859d159614c244ac22d117d224e323823b0cbd223e22a865c8dbb08bc36e486f83e6007c368485184724b021d9c3b3224605644288894873f0d241cf486b89f253da1d3c47d074d1ff6282810e8fc709d411d92dc8fbf1ac4105807f2326017a3d2c24d23ee23ec482905921ce420c00094308f4713bca1547378a9e09943cc86a28dfb00cc22380628de7091c02e46f1a6a649ba375d2a323bd1b860a9940909ee414a082c105106500de01b85f908791b76134948e8da3009463e89a121051a369c28685918619c64368f0c8c7720b48458f0c8c631624288462f8b1250e2316ce6528e23bb2302c647047e45ba300c0251182151e82c8fda8a570ffc4024521803a51ba289c64f0d5a5482286c02124f64aba26ec6432cc1102e4b495ca87cf12cc29043dda54e21bc4569488876b009c500804087531ffc8cc439b88e22b84258876886e311c44d88ef110b10d8e2c48c6686bf193c2d385ad06a3123c3559136862f14ac51f431186561cb2174c3c322e106e60dc8062819f033c9f442d989424c4216bd24f21de19f2102c237299d018625f8455089e15f403088e30a961a149ed93290859018646393da80bf017c018802f2afd017e02f8061040a415a16ac40913250b4e27785750a350a260fd8bee81ff190c24487e28143008411c88a480eb22644124051809601d401cc03913fe00e4010805101423492028c0511b3a0bdc17d82d505b2019c4e4860b130e34dc08b8d8526ca209482c80ff25f635046d240a1807208e401080511b3a013c0908073105a218c0508987088a117c21284230b82073c0f58b65014e3f7a050c0390042013c16a8d85256a34dc0c9807f02722b340344051809e0b5c16982d90e5e12d498580b300ae01444b680a081ff41648a192b71a4a008c033899080eb012c144807500720be417d82e900ce0c446628dab01fe149461a8c3e81ff25646d2801d05aa0b6407f806f104a416434f814313a90c464ff803885d3012c144803913fe01d401c804f0dba1b446628dab1a4a00741cd8d9d158204844129059228636941748471239e08e482e8db904ca4944327825713ca1e4488642e9807200746ce8ac1105a226c09086dd0da2149407f82e900d21e543b390e90a4a01a407f82d505a6098460042e980720074560882b11b2048427a82d505a60b641fe8139073e02cc15ac753223501d601c80ef010634dc6628dab056a045c1748d2500ea0c4441291f0862341645bf91e31b0901d669b80ef1a4a051408b8025003a013c6ce936709ea4ad4412882b1b0a41648a188d9186a01d496c8da50a4a099424495ab1b7256cc6df42e981de33140128d37009e0bdc17d82e9028605b43798d9d26ce209482c807525f601dc1328d850912110c6dc840f0be22b4a144c28900950ba601282d505b2262408a8d9d0a0a4d9c9ad8da4856b03bc69b82f705f61bf46928165023205145344289807227fc6628287804a0a1611c9271211d083e7e288aa810312fc645403999ee00e4677820f010232ba107c0f30cb203bc03f8286810303bc16982d90102230ca058589041d020607782d305b20204107d3fd19f902062c482ed05ee0bec17c80812c8e13d4012847d195203cc02786d105aa0b4c9a28143029e1254460905900f2083c39892f704e2292c20d8419141e280c3768311059d083e17682f705f60be40409647007233bc0778443009e0b545718c6103562e12040c02508fa03bc375895919fa340c04088d5041e050c03b90592b11083e07786eb19fa256468184ef0aee03cc16a82d9131a04349bb8ce8810303bc4ac8d030dd6542467e4039885603cc32c804f0dc21b4417c82ed05f6020401c82850bfa176c68585c718d2014c107428581de04062249182810300b423b841701e603bc17c82f705da0bec4c880672c8e08ec0408d0b1ed232bc00f84970202230a040c6590dc21b4430185c70bb602020d0d42300dd012e6a6804b0f4603ca025c04b1ab606846ae85c70da21b842ed804f0476304a107c7310779012e0d08ce31aba0b4c1298021050a01bc416856f20ce2fc46ae8253009e0be41768aaf13d22e5c107804b13210a166a684430892351cb368cba83431964a3d404f809e068432c80f3047233da0d0c04f0476149207fc25319ed03e607c9564809f068467b8285254e422c416804f270e1492027c2b503420a1413a804f05ee03fc17c82890da20bb435b86b91b561cb46df872117d50ad60d08285009e0ba413a92a7212a23ec845882d0912523c2ee80210da20bb415a82b1062e149435b86b90cde36ac39685e1179e11146c2431785aa0b4c32c8831217a098408b958c85d306841428cc524e633da14acf37149d06864ff82850342013c65787251a161aec68e92a91aa90686079865901de0a14027807f050e27fc67781a11a16171ca4489b523ed068602780f30cb203bc03f828701fe0be43708601050a1b4417686bb041611240d08d1d0c7654ac2e0964a850f00cc83989ce850b03fc12dcdb913fe34620c2c57b26c105de14c87c71e8d029613784892929013e0278d4d01fe36e405281eb04de1224a4a8297000221e48bb806f19ed013e05280ff05f20bb407986590d82) (ReplayFast.packedGroup 6 0x41ac83092fb21f621a4a3282770d0e09e405f81f711160ec461f483d8e4a3dda2d8d3af02b3007c0138477082e230c46088c520b241ac40e906125f643ec434804103b20edc05f81f7107a223442788f10bca16c444593b509ea056261fc83d09ea4da2616d34f29f2293a615c02720b241ac9fd949321f5304e23b93ae98134d3c9c34bed89f24de2501ca030b8a4d6473d429b87b20a6a501ca230b891eee2d68aec8b8b17143928f508ddf04ac8bf45c59cfe30242e286ef1ea64e1c412917720b2230c6a88f5727b63d3c44e814327651bbe94f85c59cfe007c7a685890b8a280c7a945c59cfe3d345f68c090b1211c45c885d5085208b412b84a7149e3cfc873812b0f7507b63b3866112025602006c02508fa007ca338f2f092e4e3c0f681f7118623040ba886d20b201dc05c83b7102208ec32393950cc2197c39d86ef0b8a23ac20c800d093e4bda604d3351ea92fc613a947922412fb62a28f3097d719940e6836505352fa62e090a697cf125c5f2c8c302ea18125eec08314d904c623781310a712f5604b801a979f04b41854bcb85a2203a30dc1e10c3643425e4c5730cb203cc35c877f0ba2176452f847322b645325e3d22308492f1601692ce97871acc2de831a9783054c243812125651946328929a8e0b1c148ae4bbf8b4e2bb25ded1510a2d2eee7f685751fdd135e6278c4b09ae31225dcc02d09064b3400192b4976f11145c28b24976b11cc9cd910e83bf0c2c8f0850903bd079e190930483c7078c0f3801a9767185c8684bb1882e13bc8c84baf83ea39825d6c11924ae2dfa0f4c03103d1268e4d1880c9757100440640f98ae6472a015c0f911922304441890d00550ed600e83b48de709443794ba9824a09540384ba788ee40fc9f74b3f824e2cfa5d2d48b1e112e8e016852e974304e4a4e47dd8e7e1bdc3ee4b9f9f3e3e342f08fa2973b279c121940096f31c5438b880487e7064c1f942fb85f62de24e7c13d139d0b5635982d49733095ca64486b8b3a21aa20ac2f122010da6019841486bb0da41ae4b9188e24942339c6f70ce500de2468036971f120c7e44b8d89164e425c5c48d2bd52e1622e8d8c96f30bccaf14acb8b3a2b2a4e4c1291ddd114e4e4845296ef054c316433ba9e60cea5bac3cf0336326a5acc647242244f25a5cab509392d1619785429687048492c4b4185e2429259fc14d25652cf6241893c961f503425d8fd4961721b4afd49c1803e26ca182c71906020c1438b89c0961322644604ad3803a4a1a4f0c9e129412b3611d954090b311c442c4aa3806600bc2664aa180665852534c585147f5134460905910ff09d49ef484395b24fea3f9c7e31da11fb622e8dc48f73019c27f8a668f1f1b3c3c747478b3e23ca34bd18726864e12349c4f5285507960f290d10d3919ce3f983108bff305460c87c9181d16ee45084710849031601995e528e6031416c96588acb17f42ff85bb0f6a123c35143b9877231a22afc27d13c914be24392168903260caff88b288270934052826f0002425a207c443081d10360ba88d50b1e1d741e6d5d524390f0e24091ee871f2c3c26f84e318110e2e17782f105da0bd417993a0871303140618570863f14bc85742bfa1ee19e20b4c84300e1034615f83c30fda28fc0b4838905d2157c3a487b90d2a013c38b90df1c2a0fec1e6838f036a0c7c04280ad22ea034400c830903d2103410690a316310e2615f8085057e0f0c3f6831f21be0e3c70a8a3f0716514c3628673059a0e221c5c2bf252a0972166c0150159063e43f82cc82d30e2c0ce83c3057e1fb4209911905e605a40c785610aca0e220b4c6970d261ecc3a3816887170f0c3f6838b0f711d1ea2585658ce609721c5c7470e9206741e182bf0fda104c88c95710aca0e2a525c711149529661958aa4949707648cb4a3f835e41ba206c05928250e2e23686730d810c7e18f838b081928e64a0953883cb1a740f286a2945b0084a034a1d88e24372433c47108450c4e1d581d50626219a508c64f0d521a722c9c5932c4924f612682671b26191c000822520a224f2507c58f2b0248ba291c5231be927fe3238980938f13f43a085388a47045c291862d1bda04946f889ff1bfa271c3974a0384a6011a4ffccb7196a1e2c25a8e8f2cfd271e01089fd1bf6110c6f9859708ee3742291c0210472148c6fb89b58b12011a291c11713fe271c5018def196e32d423985231c02168c2048dcd26ea1ae49aa8c5b0efe118423384f909fa456c2da95c5136a1a8414f81c08a4712d45018def0b2a11cc65b8cb5250a37e49ed88c911ba148c7478d7121ae1cba291cdfb0e421f0423987530f0a1f5c395879d1bfe1ab43278c711922292422585232359280e11991c11bf2280623c8bf293ff4a7c6fe91e323820904a938df913b315f48e549d788f2500a4eac143036d274e6488c930fa231424e3c9c71be9273e2d194d893971edc8d549c79bfa27f46fd49699b9a1ad44b449b58b462024ae295b6930f06ec4c787308dab4f9c2ed446988de1da425684b3221600cc222846108d213f421c89870daa1b924d1c695100d268684d8a0b282126362008992931311bc22493c10846173c2eb84ad22b61ddc29b49698b9a4d524acd0590c86221c0049082926b1c84926492faa1614da496c267213110e638d871908712496881950a923b))) (q (ReplayFast.packedGroup 6 0x379a667d2951dbd32de11d91569897211c43681068fe7193c93645939b1a01ac1ed805c844b243c466421f81fa164c10f87f3199e371411285a7247a16440168cb725f20e9c6f18d051a02052411d8ed50516082c2248bcd15be300c18982b31895089601692cf1b8a37e4282848f196e099473287ad13ca1904359823b044939962d694af1e1132de65b90609bf339cc35892f91e1239c4460848f20b241ac44c90612762119c13285dd207e4b0c18d4dc5810e00b4967859104ba29446e28aad1e12169c2d68e65074d37169978e66999f03f410f8ccf0fe52c4e128876702522c4a667c02d259e333c6e28f090476191c1d388c3028621b4b1582289b8b1f8c3238dc51db135863ae94c52675333e3f18e768fe703f43f992f920ea3b2c460848f20b241ac5bf92fb281a39bc0a184bb0a0a35842b84ad995b241823f9c7f3043f00b42c980fd1d9e3b7491e8de70892087c74d8bc50d624be47848151074e3b5c4608e750286123c282889908ba4f046fc8422978b3b3c5d28ee2843f03f4767923d1bce11242c8802d0516087c0438ee3178a39d497c8f09199e0e9c76b8e6591821eb40a1848f0a0a41aca0785709c2b034c0314e0ba3ca234a704c8c3118221b482c939525f60cccaf34be597ca4cea6fdd0c1287d37e62e780ef20fe123c32b8a1f0e0a4b126e4c4b1067e432a112cf09044a23026e2c4771b27105c27793072c1535d63b38ef8866f025c78383368f77129ca9f46b58c9a222a2c9c0fd0f76164c94a8471174a37e476f459381fa1eec35a85931bca009ca7488c11b263b7c32786ad20f622642478ed48b271ad43dd847701fa35d4327923d08e217545c8921f04ae164c6ed4d7588ee48f46ba8de89b2711dc6bad48b26751eee35a80fd1d9a1adc01687bb1b263b423ddc64f1b8a41ec4608ecb2ba231a42cd8ed28e83123c3a08d748d6b03f435a8dc90f764a542388df9a5f2054476a92971ce51eee3dd923d1bc91eee04585910c9e1aa48868df90f021eea6fcc259172137266e480fc94b7296c5bf46b581fa37242c886b5252a3b7c74c8ded8d0a127235acdc908ee48f499d8dd90d0a37a22c9d33b118623540948593230a37ac3a986b5221937267668e95252a45546f04af78bda2bda6e2c02d20f622646dfc48f1d95364e2cb948b2ba136361eb92f29aeb123c9e8908708d9357694b8efc9aab399c27a8fc49a8f11f47c340fd81fa51c473f4d3d88924f04213863908b212c425c85ed2ac52c2601093c28de31ab46ae43c3883a1bc21cec02d0785071e0108253263903f607e8d47038e336c6aa8e871aea193c3568b092a4239f43278b091ba634f4316839d1d0a123c2ad8f8305c22832584ce831e8a3c245848e849aeb249c46181751d1253e4323904a9abb095c3ba938c9aab336c74593c71d0d071e07e8d47038e375c7068d5d13fa112c70786ad01062b8a07ecd4701fa35546c68d749613123c5844d8d8d624a546c6823922b200849c3917711863c247a28d811ec936367a280211ee253e46c0c48f08ee01bc28888250ae6358a6aac1c71aea008407e8477047201bc6aa8511104a15cc2be8e0b091e13e481f4d759a8e071c6eb80fd0d624a5474494f90c8e45647a28e85091e11dc20b8e831e12230c460888b044a13b46b0c7ad0b5a40fa6adc3331ae903f66ae8d6101fa4a547bd802d1ab503f60168477082e08e40109387105a2094323908b20b2203c114888725f6023407e833309da050c6bac1150c5935864988e8a9abb071c708802d038e375c6adc23917e1055e0a1826502ad355623b8e090b12472a07dc26f01f5351e66d8d468c7718eca504d479cf61b9c6a34d538c8e553c894904a9a9b1eb42d34d479d1239ec0e38dd7252a3a1c69fc1f508ee08bc01694969a7b0ccc19a8fd30c59348643692a69a3f31dc7b64d1da70a230c68cc86d23390f0e13a86490785181e2ee860724be1a82685c2372241340e3568cef8c9e34ca4f7c12b13de4db2112d09520d60894a4993b099d309944f247a18f4249da671c47d17cd337627b91f88c3f08bc30f4cd98b12291a668d1af063532f69c288c310da55aa65dc93f196f416465ac8c11e1132be2c491529953450c4604c698c9e31a264dc7610b1e520ca054c698d562e3a228c4f508a24832627d23b236d0c6619a831897d7171c0fa8bea8e9f1d3c1a34c09a11657b22e2c6b524dd071e0e3801f0b8a302466e8cd90019312657a93ae985b1e0c44b4c1398262bd600f8027082e23045e58a0391820564835871121f51a6e38c95dc838f171434d81c7140617149ac84771d0e4abc83c88191d1641ac32786ad10d2226424784bf1d09071e00f85c5038e30b474441c7a53e17140e3869b1406171457a864f0d5a1c9434184771a7e34f47b38159092a4f642c78f6f171e3de257ac5c515ea41e49398e8695eb4d6474541c78b8a071c34dce89003e30b20e3c6031406171401386b70baa071c3418b910c9e08b412b910d15ea31246278a4f251220940f58c2b11321a6c3ee8636989f590474141c794061714013803b0106071c1168bf10c063dac2c48c48838f175435b81c69893007c23b85112816337466c81591d052bd623b848f171e226441288c1149e1254741858f1d19071e00f9465155e071c57a4c3f846e2fc2427c01f08ee105c46188c120b2) (q (ReplayFast.packedGroup 6 0x30fc76f86ad0c9e2e3c0d38ee10b2a2592149cf451da902a63ef8cdb00aa02a46f386b7052637847848f451182223c82c92eb19de37a2149ccdb052502a602a8cdb085604dc3ef80a908924a541f48bc481531f7c2158cdb026e0154224929507d211bc0168ee301522fc23efc42b19b604dc23b84170fbe3d1476a88271d9a3c2446186472636471a413ccdb104d1f968e081368fbf10ac66d81370fbe3d146f187e5238237823f2cf451bc611dc20b8f091186191c98d89b91ba91f7e22480550856336c8c181368e8f4e748ba46f382760fcc3a342c784ae0b1a34bc18d01a64f3a2f2c4b527f102a603f820b08922a640328423038a02a4561455b89fe273a1f4c6b105160144105863d0fbd01862e083e880bf2fb444e813b2c760584266405588ee10ac02f805519b604dc74e8e990ab63a5403093af1d2e230c4dc8d548ab717946ec80270ab517962378ce71d3a012c94a93c11d3617049c288c302ea3d148fb8e970de6167c09e898889af094c31843e7922e14421d8c13b1b9908762f289130c8a197a02ad4ab00a903463b3821d136d015602a805f0d1a03420ffc4bf15d1034676f8a231bf10156215813700be015434b8ed080ab11dc2c4849511862314436881d1fd6015478683e680c30184068405588ee162424a88c120b201548c38ede80ab091c23b8589092a231440e8feb118621b4786805481a311dc2c484951182105c1d840558b1211dc6f48449081a3b9c6f48477092a2304835905902e200b47a2807925f6503476c8143097616842b58adf18c2300c3f280d11632135c02a81ff179919c63388832909700847c3455bab06071e8e08e9682b312ec924405f80be0564425842b038e27847dc8f450c9e3ec42ad80c111bf470407e484b82b2017c413c42b026e3d148e08ed482b3017c8ac81588b8b13e4247859f174d05660ac85c5038e008411c966d1c421aa47a28d808b8b27840acc05f02b237642e28e9b0c9e1aa45c8910d0f1609622e2cce519c200320acc42b026e017c373815905274a7c6f341598dce0214016847703e63fac00f8bfd1032050c8358869097646540ac864f0d5217548868c2b0b8a4e2c7d78a9c82b30a4c76b405f80be209c0ac89e11f510566413805f02b24a544258c451f55212e94a8f252389209e02f84771976209c0108f451f62162478485111186094c8bb8fb9158211c46ae48279976017c0ac8f4508564a547db8fb31e120084461917715824d9479b8efe86a3193c1a84701848a00842c780468acf1124213884b2852432a280c25d1809017e0ac802d08ee10ac09b856700963a6474a8ce7252a112474d8f451d2e123c2c48f0911862324460817511ba4164835807925f64ec413281430bba482c74f806b0e021a9c28087b50f66017c0bd81b1207d1c063208a510cc1140683593b10bba503425d848f08924a5444c86a70f321ecc3eb817b09b640fc2808701163d159e0ac8cbb1d9a4a549978ece886722ac46f843282af00b482c906b00f2055c97d440d8b1e12644618a0f2aa21032219c4330a9617746c645018892109c8658627261a12920bdc45b0a02432c9e041598ace05640bd88271c36387c7108b91004208b44da482793c205ee0ac85671bce379432786a908ee125c460906b1132123c8f38de282b3056400e817b022e30e20bdc159003a159c042868308ee10ac4138ad31f563ea45c8822d02f5209e7848abb15e905662b3868308ee10ac09b8171104e3a6c74a8ce119ca056424a93d90b1e3cfc74b48278ace209c7678ecd0c9e1aa4642881920d622648f38dbe904f10ac09b81710d06304a2b3c93f104e159c4948fb71c3524a649f88270ace045c23b824d02d1159e042842b026e379409c8dd9048e378432c82631bb62abc3b386af0acd209e08b89290d0610ac09b81711ead05ee527817b0a2245dc41380fc927f021449f8c451ed136066c08e1c9ed34cbc6ec493f885624fc0b8813704a605ea49fc477085603f449f86831eaf288c6098e94927f007412993870a2245dc413487b927e21ec41c4f5589de15dca4193d89ea7191c11d904a9ea31934325906c9e9f22849294f4d8b2203f2654cca927b11e8601687a09e7f31a40354f37937203f2797c11b028a2dfc77ec335189620ca77cc145066a046c08349698efe297c4b44eef8d5601aa776c1f528893a3622d84590f6a058c2b84d7589ea1d9c8674ccf8ece5754aa24a1f891e287a65bc50308d9209e2b9882697a3213c7844a5b8d66411a50fc5030cae11b24aec93f1d39223e76a8ed7252a378a1f3cee3199e37a210fc767111e35d209bc47701fa03bc10f8bd10b2e296c24a88c3118205d482c81371a1e11bc97c8b7f1daa39cc27c848f207e019c83f83e70c8232dc214413781fa087c5e88a5b026e48f48ac8e8c826f03f42cb8477092a230482c84f9091e11bc91e813708924f04211895d2c06287a4aec4ad0bae173c24780ef1a261b946a1895d0f664b2c04382ab14493826183830102ca287a09bc8c120b219640418b7f265e08ec6ea8dd91c121ac409b8261155d36363cc831a94b7165c6c68edd08e64be476a929714b639ca746d2f91bc539fe94f8ed69b1b48f494f8d8c9cfb08ec9ca4e6584ba303a6fcd1591bd12f4610f80fd0b2e41d45e888c10286051482c92eb1b8b3ba473b4d8da2b2) (ReplayFast.packedGroup 6 0x24a60938a52924f169456f41818282060246ec06717a9227e0208ec31d2608bc0fa802d0906525a447d31f0d41213e03392e708d91f9e020842b1bbe3b0c0fd92af003e206c42f81cf0b8259ea3f2c7e50fce391240bc09925c91fce2c680d9162d1fa612b80688fcf1f940fa8e188fcb07cc0fd8f9e8fb307cc56747d785fa434450a4755930a4a3a084c84722ee048408447238a46048469a471f8242148a389c01d23351c4623381568c1b04ac02e411588c2099408a405f81ce017a2d9c60d0b660cf235ac143028a555a31ac5051ad114ee486853a8ae3193c355869c89e7112c0458ae289d711cc35587f289871aac38844ab8e42322a254c7b31f0511de2bb95da862b46bc5e742bb89ea55f2110c9b91d2d071e2ca8ed282f3194c65b41738c8e197205fc4ab095223aa020c041266611dc05f81c70b121254460905920d61f9411081730c9e1ab47a292fb20c250349d8889904ca0edc38984c3097a11642478178812b1ebc03f86351ada081c10080532082025441341798bba1ab418d80410bc6177c32785890a16180c21582bb01fa0d7c5df8c6100b2015c5ec8b2d0c1205e46488c510fd24c9215dccdb1a021ab402084770b121254461850b082e01fc57685a50fce0c5419e8afa82e701040e384770b121254460906b2912336c7a28ed9085602fc3f2822120b24bec83083b7281a130c25e93b10bbe178c15d80fd1afa39dc28284711b6e230c20b83151a36050c2c48495118a22ec4648813067a13cc3ef881111d612ac2758173230a58243b28eac89e70cf42e085c9085223ac25383cb9022036c275433d8e461c7c836431589e61ad215dc07f02e211c468d81431db236dc2c48495118a22ec46488130c060f2c7738721057607e440b883f01be039c6bd8a62857701fc30187210c2617042e48429094e282c19e8a9f15f6034c15d81b715ae045c18a92e1195d0f2e35c85a115d9088605f87550c9e01040e384770b121254460906b20b2232446e88c319b6180c20b8f4525f64184a0693b10286099425d85dd08e22cdc74b929718d215c4733806b0f321ed43d9931b0e421f643eb83491af61d4c11083cb0aaa310a3aac041038e11dc2c48495118241ac82c8cdb0ea91f960e384770b12125446080bf19b61f945d28de90c9e1ab47a28d331bc51f960208cdb0856180c2258dd9042607d43adc08515310e8e09c939c838f02fc66d80410c0610ac0e38de1089624c46f48f451bc6069c6348deb13421c8451441c7817e071c66d8b371d2a24c476886ad0c9e00b466d95831d9631a42478ed3113233020e3c1c707461ab4327842b00821964079802d19b6560c3ad80fd0b2e1274460905911322dfc2478dd31ce11d6e356860300fe2b8c4b681a71a0e1c444d091a91db51c46239877f0fe6168c38843a3838e336c020842b074603f42cb849d1182416483592fb16fe52242e2c1431b890e8e0169583074619640798cdb0082180c03f859f0b8a26843ad89311dcd1d6e2ca94ba8b8b1ae43bf8b8115c6297c1e143a3805a336c020937f1db1071e0168cdb0856560c0e385c501fa0e8c74b80c1034d1716016958319b62cdc2e28e96838f336c020842b038e03f42cb849d118241648358755a91225720e3c02d2b06336c02081c71a7e3a720e3c53f038d1c462ec85d1083a50b21efc33513bd02fe66d804108561f943888de7109e00b49bf8ee31e123d144608ed720b241ac97d9061281a4ec40a180bf04ca0edc25d84bd0bba177c2f185710f321eb477287211e12232446e85891a2a34443eb87d90eb61d54475881107be03f403f888e8ae3123c2b884670d4d223e0a185890fae1f643b083d125be279a427ccdb166e3a6a3f2ccdb0e22379c7678cdb12623b8c66d802d2b063b5c24784f90856249c5d388c10b3e416407e8b7f1ba639d2388c71100811f7e0fc87230c251c4649386f38b8e1b764618175112517862f086dc822b1774b048cd102291a1e03f86f28b631e2c23886b907fe2e644638b7926a50f8e25692e50f52200c40483af880e1cc21b7d321269904de2ec85d121d502a6095816880ab249429c404188ee10ac66d813702e202a40208d0900aa0dbc76693af137239cc27a91331405041608292fa86df0ebc02ac0410152336c9a58ed480831f7c054842b19b604dc0b8805500820f8c35b91c10baa11c41b78c69091e193c5c88f83221a095c3d9924508510f8e02087df015210ac66d813702e24704447436f88ee345c68d85b11da107de2478d6280831f7c05480550856336c09b804123821754013847729164ebca958ed3187e3aac75240418fbe02a400f80270856336c09b817100aa0a2c23b84170fca4cc401f804103ee035c9c288c91182243446e905920d62f2c83092fb286e21a413c86870e221a2c52584db09b2213c44f836f1d9e3b4c3eb87d90ebe0f8a3f2c7df075f10ac66d87e486df1c440b8828b0f821aec20485a118a22f2c1b79315075e1a423efc0a90856336c09b817108ee1f7c7a28ecb189234146808bd0911f007c01384171536249c38888c115ea2f2c0068ece8fbf336c7a28e7f19b63414680800d01510a4eb078ed281531f7c2158cdb026e01540548de51dba01fc1498ecd1e123d144608ed520b24bac6818ede904f415c863429399b600b4215813700aa0a4c2cf93e11d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c5a443b584ca56e42b54325a38204da0ccc45908c24bbc33b40958f962dc2013c0270c9e1ab40cc9521012a0a2612b8b908333009c35680410c9e06641448095076a3afc2389241252a443494b8ddf1d82007c23f84ef1f9e260c2ba84bf1d0222bca2188e3012e04b40a1854b25de0c2c3cc8461064a1a8a1dac289012a06640208069004e1ab432783b52a6a11c494a910d252e58dc3a989bd008201c401088291056207446c842b1eb645a472143b5812a0104034802705160144356864f252a175488696370866045c0958da11c82025c4d892ef08c214247c18985076a1f742f69670886701c432780270d5a283a215d06b0082260c169c2d31c810ad625f8432851306640fbc4b51769066602081991cda07dc04a9243104a41ac01386ad0082193c69992951bea260c78d41f7808201a40cc8e6d049e008401386ad0c9e07dc7a1862d00e6209482c828883ef47040fb4199804e066404a86ad0c9e0ad424792410baa44344d884b918d243247c142b5808201a415a8ec11d7e11fc0a98335024600b462742b5808201a4b1b811f0082187c8069519248620ac46c85d5221a0ad44d84199808201a401386ad0c9e066424793d1253e10ac11b87e70d0e3cbc740442b808201a408f9637231e209468180268333010403481f71e8610ac0209637033110ae7608e81106e545a0ccc0410c3e06647ad41f78082009c356842b253e1e847368f1b1e3a58dc01095c1104a206403992af03ee148a3d0c13b00821e8402080690856047c53c8b6500fe112a3d0c2011d81187e3d0914300064232286c1231cd9009e01380411d26009c28680410a8a377a286c027005a120c02092950c3e3b0a1efc14d16ed009e4f08026840300b410041f78276064c6948136822b096456240278082045479980270a1a353c028842b03ee04de073813b2c7612d48f484c9026d07de239864f271239a49f0907f216201a477b82592c6e0f7a08ac041004e1434239864f01824e2497c8f9c80eb129c90a8ef6804f01d402080271e66030470c801d0c9e11c408a93891f9e3e7208ac0750082009c7998e19003a3f440fb4027804e0254239804100ea3864215864f04261f9408a881920d6112c4c189cd10b5009e94f802690b74e247ce40278d52193c8868753172208b402080751c32007401381f700de2094414882b20d6207446c8983007e3e744dc8ef70eb704848b9407580ea07dc020842b253e084c3f2844b0eb51fa606784ce80eb52844128829103a2adc835850b00ea1aa4020864f1132479c2478e428e2f26e477b4561812e04b48eb455582c6247a0fbc0411f3601040fb850da52a02520fbc5451c8102563278041085624c403a8f9b1b3a403c35680951c82009c0fb801d090607ec9578bfd1032158482c900d02a64adc78c89df1eb107de03a80411d7d02560208075005a025478c81f7201a0806ade927683ef01d402089311f363afc04a8f1903323d6403f8239201e11c401086ad0c9e123c6348899202a35ec412872100e62ac408f87e88333008495a409580ea01044988f9b1b4211c494b900d23ce4be44598f59107601fc073812d25f60fcc4ea407592620104215802d00a2080403a809503321ab42b08021136a0084016804103ee2f042868df483ef390c5018f1a833338643f295b51ded04560208f9f255e386204ac095022a1ab4327889e822b11c494b802d090601040108115202e2cfc7ae4115804211c494b802d0906010408a8b3f0a1a381a08ace431eb607ec0938f40812b10ac23890a700a2120c0208d4f1c321f94973801d1e824fc45fe4075808224c410085550d5a014408a81f700fe01d4921882520b2418413282c700d24bec0a1906b281a4ec425d85dd063612fc38b809503323c6c3d385a510b501d6356864f091e01d492141f7805a01040108a23104a41644ae90610c5a2f041328f5b06be07da511cac126ca18b208ac471252e24c410085550d5a193c44f8114941f277c412489f804208e44ef93c8822b0454b1a9242822b025c356802d0906193c0208f5b0042049c9b292b3104a050c82c906b1132418408a93b08aab11c40208f9f0aaa3bdc0908bb909ea48847998f9d01ce31a40358d7b0b161c84010806d28562094415876120d62364034940d0a3204e426a8b068aab120c02092971f3a13bc25f91e70aea4be445788b316923ccc46788e31076050c90a854b20c24784253879904ca118427293090e423bba100c93100a201042158555113e1ab410085611d86120c0208e6d1bbe4fb4760456188e2429c2e8864f091e4f440f287b3130a112c433420180823b0c23892970d5a193c02082011bbe4abc4ef881884033a046ef82011d811556238864f0082283c44f86ad1d8639b49108ec1091e31a47c18ec9264a162c390856100fe2bbc4b885548ac33a042d68145146e2e242b08d68941f11c40209297113e33ec760857509de4be45a48e81028601fc073812d07e606da501c1fb2b69266e238864f1b620d444508a1f133610a24aed0590c9e0a26699895c8403007c144409b80fe1ab42388257282e04bc16392530402081c13e92e70135277e82c889925f611848e449b59e3a2f0480b496d82a6313a4aec02d00824adc5bf8f1a927f162ca9843bd8fba0ef2286c2390a1920de424883716fd24c614589e1113d) (ReplayFast.packedGroup 6 0x616b2e8027058e0612157ce91055e37721afc1530aee4d12157ceb30e4a3adc012847d0c9e0abc735924104ae3a8419a812312da09ec75a42af88e20094356847d1d66193c94b8eb528b23adc88685d50ea64ebc46188d508ee129c4d8418187a2570a08dcec30e423b2204ed3930139026e08d92d506be046c9c98033013611140c084d100a200e41338991010e4e9c4a841818236111401b9393013605f40a08181055e021c23a42af8d5a2d920c0c18100d2046c2468445087200cc8e98471221617443b4809b247e3f7c043856b055e0ae401c88e515f21d14382435f8c9e046c2468067006611c44c8835f25351d4642b8855108e41649de464b80b22e5a1afd10b088a10e49734343800e4aca0c0c11b25aa196407984d10302046c04d83430cb203cc2cb835e8b7711f4784932711820004695435f891a00cc32784710ed2442c2228b250ba2474c21c817d02821c142dd89471332021c2d6835f0ede0a7c4724635a93e42dc40241818cb203cc0c084d182364e4c2468033013611c43b4910b088a17448e9803708721c143788087247e11d683891b48303134404d811b03021964079848d0c9e11c42228b25087216ec7758141128e021c356847483031964079848d0c9e337c238910b088a07940c088a08c6316f446e44d18cb203cc1a1811b2726123401984710ed2442c22285d123a600dc21c84a10e0a1bc422644c3849e14421a1c65901e6046c246809b0c9e130c0be834303c9130e08d809b2726123401984710ed211144e191d3006e16f421b90b909423f7c23a923f057a113223ac4450cb203cc246864f27a207940a0899483cb11c4427910a82374a5408d418580ce18d47fc411b804e046c0c28f8d1d62009c0f241858136046c0138185040f08e41178e90830b11f407e8027030a3adc0109414830b03f40c281f50b2e081a0c2c47d01fa009c2cb91cb1d21046e04d8027030a046c289825708ea3ac47878f4b1fda0084090858d09ea50ac3a9847111c911d607e847508d308e423444759cd60544759411b830a026c01382ed02363ac40348f0f1e962b7401092928237009c0c2809b01fa0bb4356811b08d30084ad14453904a4154416908b1e223be47e3411b8c9e3a84735833502a23acc8f4811b1d6a123c0d387d72162283208dc11b2286557a0c2c09b004e061428982570266025c9ce84531d623d2c7f682390b1a049c5a685a708e24a5a229c0fd04ae144c35680270c9e11c4923907f17321cc42d38f7508a608e4b298eb688a73dd460741858136009c32782ed030a3ac40348f4b004204940398825105622dc86d88d908e2374c83f8fed17763fbc0a68487245213449b04185813603f4013864f08e2374c83f847d1eea472c7508eb31d6a04a47848681029a230446588b710ba13440c242ed84725912146c883053509fe23c8b08840f041c24e419984ce4c620b5c2590cf1026e2389295013606642228033091a1da44e1846923a600dc21c87b9095a299c8d1844d27c239a412c816b04fe2b84176804f00960844146416b8ee6193c12c938d0d2a1d440b590b1220e52c20ccc09b252a009c0cc82071f1a07947584207a52a081c2298d4b11123652229c65901e60c921f1c4eb0d56130c2d1877f0bb20f8c43342078cb203cc67983248333026c32786ad2a42079a04dd295013606642228037040e039c17682111fbd113685c82cd9fbe084417984ca840f11c48858769088a00cc8e985d1091a10e438284a1006e4a5407391271fbe08441798321099616ec97e87b3089a0b320ccc027013606647c68eb1004e4a540f2c8891fe106660139295013606647598f8f11123fea0ccc027013606640f28471252e00841b1820688072104a5042079f7a3bd20f2d2951d6e3a440fa847d020e4eba0ccc2c7004e4a5404d8eb71d6a3a440fa93d9020f2324441822f24b50276222923f236a00dc838409ba52a11c401386ad00fe00e404d91a31fda360c6c38eb11fe23624010823903324a5c787810704ae253c04e4107824201bc4129055105a422c94a84710c9e01a419a8c6d28ba08a4083826504e209cc048808f0c9619340a18955067a266c99289708333009c8d180211fda08e4037882b11b220946c48fef040e01a4095914324524ce4787409b804e468c04d94711d65026e03f929500721ab432780270332468c238809b252e039c13d825707fa58a492988e525be41240f2427b84f60b1e23e884a84f73a8473582371e1213d419a81231182326ca0c8ce91d79026e01c86ad0c9e009c0cc93d1234611f4103809b04f5081e03f803908e2193c5cc809d0b4a1e9c4b24199891e12340cc8ff92cba3aca0ccc48d091e119423a86ad0c9e081c04e819904f709ec16386c71e0a0e2e0908ca8858f0084127863084f73a8475a8e6b024632a2103ccf31b221a6c11c857704ca515a0e1c75305a9026e07386ad0c9e4f4403f847100ce026c4278561242a04b494d86770806081c1c584a7036e070427687530592008c0a185730a2e0994469905900f9027603f86ad08e2095c37882c7282e494c13d8207038602720ccc097242a04b4229841d03311e8646188d508ed1a1e33b875308ed17b6a7e952e83cf039c8f484b502762d5c0f380b48ad7081c0f3898b1361027613e960125ca45d404e801a88671aac3c0898c8857)) (q (ReplayFast.packedGroup 6 0x69ea388319013637941118dd903ea084c03687b91baa0a7413d81a727c2020c4a6429d81360c64a38806d1bca088c6ec81f504261ee46ea8ddb0486096413dcde3010a054c54e8a810d56263c6f5873312f509660d382591389088e18c809b28e21964079806d08fa144c6ed87b91baa32cc11b8335042a378c0a984f704f6099411188712116212441c810b000e01f213dc7b91baa144c6ed865901e6123419a86ad1966193c35093090bea4114506848d08e6193c91292790bb2456a10ac5130d5a193c0d384f904f60a7400a85d90ba2530c10a87732ac10c660368521065a0d4401383191d6a0094354865901e641ec07e83e31cd6054c9a285730b0604ec4b48ebc87c73ad427f857d23924d1218cc6a9004e33cc32c80f30c9e069c00b831886a30cb4290801f00da026c0138eb703f631f440e88c506a2084c042894d153a069c3558eb513ae3af21a8c521065a009c75b81fb003e31f440d885f00da11cc04d851305da2fa47e1432d986a0cb423c806d0f72148400f847301360d4410980850fb2253491284fd09f60f8c7cc8cd687c71964079942486a30cb403685210136123432786ad27a2144c23c87b9003e1964079835103f60ef41f189d7118a10ce40e8c7c87c73e6473c43bd8a7a1ee427585d90ba2456c53383e30106059c8768949028e44121a8c01f1ce63aa40a99409066a08dc4d988330dc2312c069808d022e4472196c52100da026c1968213010a1f644a681a70a8a3a5a196c65901e61ab4289832d03f611f4012801f18fa206482c807904ca0a74363823706f248ca196c5130d5a1ee432c80f31daa39cc75481a7053a08dc19a94c329b90c6688685d50f0a1dcca088af726a10abe012928a853f193c35493d108e611b4a2485cd09d50a4e23c801f05250a7613d81a7002a123432793d126121a843d985f50bb2085213dc1a7002e0054246864f27a211cc33b87850ee64dec10ac4f90dca131425684a48177123432786ad27a247742f8827d14220bec22087b30406580426290f90c6e2bdc393406d813601b405d821504f60a7411c8a011c990a7614e8021053e444470d429f8cb203cc66684710c06193c356847d053e395499287211492228444a867a853f193c83f8df706a22e641328c6d1c550a7661a8e4e84f702ecb2e827a852715f49ae427b81760854036872504f600949458293186a3ea2149c021052630d4327847120fe3c9c9b785951ece40d41a8843304ca31b47ee42938d5a11f4010940b0a2223044628a07045a093c82c881d132e31f413281eb23ba0b0c7b383fd1fb909ee61a902a830b0cbc0c242158b1251f405dc06d013602ec6f0847d004a0854765827b1d9a477413293fb20b22fe213dc2151d96009423e801f19fe123432c80f30c9e07ec8478bfd103220740a99059118a39bc03c89d700ce0994769929b08e2213c35593d50a12141c1574215804a11f424682151d9a47742f8826514224fec3d68292842b009423e908f1032207482c88c500f209941a88d511da5041e22a854a817701b410a81070e4a30d405d8e98820f026c0368107186a3792083c09b08fa08546ec80850c0607d41098a9d0d5637ac0839372842b085403686ad04f63cf461a848d0c9e4f4432c80f31daa009478488c120b24fec13286a10d4617d43d989851de24b944d8427b89de15dc23c806d186a11c410a801f091a193c35693d10cb203cc9ec88c31182235482c88b704f60094a0d940900f239cc132884f0d4619dc3cc87530a96135423b427b9c4a4f6210ac06d013608546f1847d091a193c35693d10cb203cc2388c35252e37946ea858902a2375c13d8deb264a0a743908ddb1492095c7a7429d89ea048ca42427ba52e3754356848d0c9e157c3d684330b420b54858869d1bb61de419a85f514121d0210ac4ef0aee026c356806d091a193c10a8dd7029a32d423e9059116e1cdc9ef4215813601b461a8de508e215dc29e86ad0cb203cc327940b042a230413d8471091a193c35693d11732376c14e8dd500ce213c8d692530cee1d0c283829f055f1de437285f50d410a760919142842b026c0368c351bca11c42bb853d0c9e1ab410a827b0c9e2e64b394215813601b461a8de508e215dc29e86ad0c9e085413dcdeb0e424c942d28c90842b196407984710c9e2e646ed8c351bca123435693d1042a099413d884f1baa054c091831884f711c43278b99091a1ab49e892530cee26c414e876f130a17d41de8570842b30d4246864f0d5a4f4435086a31ada17e42fa87a9042a0cb419089850162205c4d8418584ae509a036c09b004e01b40c294a1105220741b18c851c6906167598ddd017711f4448406d8136009c1578021030a01b471a8f8f0e4a3fec356802508fa3c446c78d8b0c9e4904886822d04ae1d4c0378fc708a631b44168825023e0cd44ba85112512226c82c905506e602ec2ca931480db026c01382af09a20614036870504f624ac77a427b9256193c78a827b1e251c163278e371c2e38e413dd24104ae09ea268c18500420a1c268456b804a295a268c0271f7a37ca036c479004e0084327806d1c6a3e3c788802502a64acc392811f1ff63f1c12b924080db009c010806d0aee11e49ec8511118608b48bb8ac117223c52036c02127b2230c4629177103a2b0403685290a4511d671b850f1c7d) (q (ReplayFast.packedGroup 6 0x1edc17786cb0e59118e22c84628a270074a5f451195da2bec3e48afe85bb1d3416e450d88c24c3a0bdc50302f5077e09681de89d707cc5d743e988920fa226dc23b1aa504c627f813087070e0c38142fb89160bea268c6b32b610b465bc966a81270b4404944a5846a5302189c2910625126e32c8a5088ef00546cb445385fa1592219c23b10e906e601881b887c7107453943bd888a2e121c2cab509350dee23e8168818f031c0b74375836e537c0de43738d9a1b643c8436581fa3d2a1aec1ab04b10d66748860d1f1d08c6118805d04663a82118c231047a3a421a8c08515c50d3e0d481b50a6d074e0e9834f06a258f47ad4353891a00cc14f803720ae018a17ccc9105f2324a0e9c1d32d1e3d8a1a8c5870af23d621a7c59b18ee160c7b24339a9a22012196cafb15fe1f0c57e4319992a324c3e38c50862b0ff42f64305901a353440242f98f86325217bcad515f61f2c57f42e195fa2bec3e88ad484f709ec61d8c2f06b2315a0f7c03703dd0b7e2b981ba85bb46bca7090b085a72c04547854915d50a7e38d9522853b025c93e811285372c4460a84db18150a361ec8c50851325fc576427b967230dc1a68c4684b32b24563835306ca2afa114c22900d1048e757825902463b4a12cc12b023e3caa114d5f10a1a3afa111d27d021d08563d685a1101507e664a8c910f963142091c1231cf107c60f88c0106ba30c41aa8c3c83e30f441a78c0083df53ec01a91d283a7544c68f41a18f424f6208ac02520f5026e1ec8a4c80db0c0c2658b2e804f1644ab44015822a4a7c036809b004e00547198eb103420abc7c641a180da005408a809b0512009c7588e3300d228b441588d91052207400f80271fda3ac4034812b03423c3c32786a9221a1d4c8b991fa8343193c354910d0ea611c40138fed1d6201a4095907f1fde2eec3d1411580da005404d80271d62009c7f88e3308e207ec5f4932c81231f042d24015986a01b404d8015022a33dc6ef8cfb1d8607ec0488513042602140d0409180da01a411b806d013604546ef8ec303f6007c00a806d00d21ee47368cfb0136377c67b809104263a4c12c8ec128120ef441c828d1d9102463dc8e6d19f6377c67b82150121045600a806d0136045428987e504260214289848d0c9e0c140d082f705f22df402841a1929a59fa08ac021002a01b404d8069049e06843f28213010a09644a68a6709fa13ec0f7811f00e620b4412888303a60a6c08a91432039074e6a781d283df1ee46928d29284906860368069002a1ee4246809b0c9e0a2c356805127a208540f8824f004207bc0fd8df51c86047c0d041f1813601b400a87b900d207e40f88df483f301a41278021023e0e1403941f1849e00841bd8863104231f20f7ce451e3a405c08f81531dfa50220e9c04b28490056036809b002a074c6ef85451d25074e04d801500da1f940e9892d1c31074e04d801500da1f942b541a782724bd2047c761127d01be527882d104a422c82c802506710056246806d0136193c14586ad00a24f440378ddf1d86007c0fd8471011e08b492985d10bb2069c45092fd002a08dc0348cd50de2046c99286e5145213140e941a780da193c246828b00a21ab49e8847124a6213c736809b1bbe02467608153090e2ff2047c06d00de11c404d8ddf1d8607ec00f8ebf091a193c35693d1034e41fc7368091011e31f2048c47105160144356864f04ae3354929811b264a27b4450408f903621b442f8847103207ec00f8cf519f201a419a8fc32b4e51740e582290b92170c1388273011e024416e827a834f01b4037809b1bbe3b0c760848703f6007c0d38f991cd9069e243802508e2007c246864f0d5a4f441458051109e494c12b8bef18fa2ff474088190286416403c8265062a4c22037c06d0136069c11c8e4108e23914010848d0c9e1ab49e8828b00a201bc416882510c6422c82a81f11c8641fc6fa82230b82228490c81ef03f2074414e806904ae27a214ecdf51986331c01082df11d251746368229011e02441398f5084f71934836422382420084037882b11b2209482a882d1136422c6618cc70d5a0a2c32792530cee095c3a9806928ba31b41ba83352a623be4047827105ba0dcc2c590ac83e320ac46c88251c8207c4b198df483e311c4720848d0c9e1ab49e8828b00a2213c929867704ae1d4c034812b05a5069e11c81a683a7107425241a780da074c0d341dd886620a20e9c02100de20a440e8528834f08e4807802100de20ac01288d908e212344ba81a71e3a04845e090171aca45cc7ae875305aa239481182570ec201a20d3c06f10562364238864f0d5a4f44145805100ce213c94b929b24a619dc80b84ed04ae1d4c034812b2856137c49940bb8ec227241ed81432cd20dca036c06d0136009c18c80bb1bba00840d3847d03a64f0c70b41d3804e026c354864f0a26389c5169177118611f4886877f093638fa0d3c09b004e0c6405d8ddd1c72069c70b90bf1375069e04d8319004e02ec6ee806d0a260bb48e240bb863201b432c80f30136009c3278683091a1ee4a388cb11baa069c30191dd0d5217c450a869d053e0b840078441122202ec6ec8085111e25ac4a4895703a607742f4814f129a23c40f885e68177123432785f10d521a7450a829f001e1104488801705c21ee46ea8513017653c46f181531355) (ReplayFast.packedGroup 6 0x2e402080150f8204c406f819d01221e14293872b25a646a4803419d81be02e400a87c10262025404887850e5646a41098fbb09d62a7206fc0df0172010400a87c1026243bc04a81b5033a06b43c285270e56504496986691f2e3f3424883d90af106b63e085a50171067604a808481bf02e43e081310f16169205cc0150b060a9c3ce8aed0f8204c487780950172022c06f86ad08220a3479d40df8f821e1c3958571071a0e446198c0f038a2f641938415042102e600a858315da1f0409890ef01721e143958571033a538c1ab837f27f902e600a8583012a04c43e090ef00822bb4153879b0f3a06b40b8879f0e1e0dcc10b803b1b6e53d46488571033a06bc5a083bf170e2cb42fd8c1f01720c746478a4b107e037a10bc7c129ea32442b8819d035e2d0410b8b87165a17ec5ec80b9063a323c30481d70bd2373c93041ad8f821e1c395816b869632442b88393071a0df40ce81af16d630cc6208b87165a0c3c376833a826304c488680150f82193c2ea80950cb203cc15685ab035a169438a935315ca04f40b542ad8082443432092950b061f0400a8a3515da0c6417c8c9527721e74045832b221a119c238834f1ffe2a94210421b80822fcc74841f9a502107474741318b061f0400a81310b5600542c1809502621f0404882ad035a55c41ad41db96123aea0d6cca3036a0cb2098c7c119260a9c09887c3214632420c2c041186a3e5a04ac5830f8200540c280950436175432785ab192a1e740d681f90cf106b694f81db0ae2144415981ad0bfd076e3e08a3d0ea6175494a86030b06196407984710e2a1bdca80912d23fe08b40ed86e11d5a3b446f483db0fe5086e04a85830f82005410d879d0b560a9a10dc095030a1f0400a821b21de16ac2c18aed05c20ae43c287c10e550b862c18aed0cb203cc3e082e1057315c415982b9181e2f64a7185c885c30dcc51e87530e2a434c37b90f50ce61b94619833118a21d145968c41069a3d242c38fe08437005404a85830f8216ac3e082a702621e6417c832b062a0c4204ac5830f82005404a879d0436193c64a82d7a53e024210dc0950f3a160c10d42ad8f822682153c7c1192a55c487782ac84371f0400a821b054e43bc57f81b1166a024415fc7850a4e1cac64084e119490a9e00a821b08e21f0415f82d7054e55c43db82e10e9206ac3f042d78a52282c9928aff03562b9215fc0150122086a153caff036a328a10dc7c1057e166c18a41318f820b5a04ac185002a0254301821b026208b494f85f882630254301821b002a1f043278041030a160c32c80f303f204c404841f995da0acc18c40958b0611c43e08015012a0a9c5768315056643bc335932503f10a9e04a822d0082061423c8583002a024415391cb1d7635448d188c31bd2217c1bc8fc2862b1f0457682b305af0c64156c52913a502560c2858308e21f0400a82d704360ab41ae8785068e14b439591a9033e1f0416b807f036a0c5404a84c30ad60d9c1b68383185d130e3928e3086bb00542c181850f8216941a3c1ad181d0ab60d68c0f155e06d48dd41ad846e08e475641318baa11c488684670262328c15684c3035904c6329846708e21c54a4e9353084204c40d685391f9a0d1c1ae464fa49e43bc88645f98ea601042c186f103b74a540ed8e311ca613bc09586da83b711e40ed421b830a11e42c1821b0bf2024210dc4710f82005416b818508f2160c10d85f9a53e0a9a261d35726a50a9e00a80411fd23b7c80391a30986398210dc0410f82086c92085d50ca619e4922879108421bdc17685fe843701042c18fe91dbe401c8198761234613bc095942b003a39820c2c5830f82005412b818504361e742d582be8437061423887c1002a095c16b8583043616ac2fc421b8082061423887c1002a095c16b85830b5228d410d92410c824ee47ff844318c1086e2c18aed04ae303c3e0864f07f20a9c60f831105f20df410d4311862243d42ec86788c9f160c3e0831903f243348698bd90b930714619458782fe3d5218ac7c10b0e193a0c2c583062a00542e484710f82095c16b85a504ae17540c28678862b00542e484710f82095c16b8583062a16940c2c3fd0f8206140fc46f1986a3aea370c0fd186a3dda36dc021285506162a19631030917e612b878b2a5a11cc3e0853105f2296418c42bf8f8217e464a83d121de53ac4e982bf05851b2e92787b70e9211b2146c28d1e911ab6208859318a11aae24a88c10d5341645184685918645dc516467b824248aa327c2d7183119360958f548c6f09d448442258c9209d41128d0a8c1b165463345f9992a55c462845ed8d0a53922f3c025187d170e3ce85c28987007c26145cd905a422c89045c98f821e2ca90813d04ae0ff4a97924f2522328a2e1c64904ea4a9c48786908b3743bc64a454984261f9454e435b88e200541708ca312e602143de924f0f6e0bf417786770db61d249328211253612442228fdf0412579218ac47104ae0ff433c82d70cfa176465186530e5a434c177831486af32545c3854919050d561aa8b5117ea0d5c5fd435586aa0db41ad8c2886ab2d7c1aa8b5a8b0f30543e58bfe8af315c450c83168ae307e42b887d50f9a32922b8c1f918b21f2462a456b86ce0d6c61d4565989a31c43e58c748437086c620409596da02545b041ad8a6206b429c45298f7a)))) (q (q (ReplayFast.packedGroup 6 0x168c09e840103fe4fe4a5c81c082b305647f98201251a3c7a0acd2d523c6391c0f98ec5048a084c94684b502763c7c9fc806904c6047c59d406f9d8a01bc7f984bf294257f4a06406f9d8a01bca50882d211605649c98f0d204905662ba901f03ea11143f68ec52942209445b882d1106121c01984ef048a0a5c1f189f504ca447c812845923a60564351406f9d8a09140378e4682d711643b440618466496a02dc05b00c2061414d87e502d50a6e7d28e4480cb04ac03241e387ca13241a3941080b7018402d84450066091c1f181a9a23e116421d89c306fe078c0d484a103c30d1c21341a984120b32052cfed288e3c3a032d4550ddd016e03280a500c2061412381a905e6016c12e8c0b03c212fc7f841ff8b461e0c5d5405b80b6016414d863303fe3fc42e38b308537091c12e8c071622135460541a980ca0294030841d01ce0d1c2648247030a06a414d82df20463fc49fc84bf04c6302a16fc1e104c64fe47fb84bf03ea2f5a14dc347099206a4859829b29a21be4398832b05de485405a813900d2098c85a84a485370d1c2648247030a02c412e81e183ea2e5a0d4c247216e0d72058cff1097e2ca464584e118f101960528061048e019421381e101ce0f940c28063261a00c405885fd0d9a1b640d494d10e620cacb0f80ad05de0c7a0d4d3cd035102c60c283b90161078605280e700c242ac0c28065084e0f9405284a71642091c1bc836d09de06a444081e104220c84193829b2c3e098c20a898f02720b7a032c24700c2061420186df0d9a16d4264842100ca427cad080b186a23fc2032c0610842100c36f84c90b6a1b34052818500ca4c341b194d10e620cac177872f216602c4b0f80ad063f04e418f806904c612968b281f086c756840d4d2d71fe102c61239215016202bc1b18ba1035604e40d490b51019108605280e700c242ac20186df0992091c1ae42df85be20541b64415a5ae3c3a201c061014a176c36786f90992091c073835c87c709744f443639d923fdc80a83631e450efe49e8ebe86af171c9f940a580c202940458548855b03644ba40a5814a4b540528445030a169c63085810aea3d62052c06109e6029425a82ac868f1b3c99542ad814a018415682351d8611bc21181f504ba192c55742ad814a0d5ca0840a5830a0ab42d383e5014a15d41a3964f1d610d1e1f280a50aea129c2d3824d19060a9c25f8364855b061412383470aea0ab21a3c5a71d7e3d641a3824d0b02303cb26837f072a098a153c4ef125101860308247010a0a9a1abd4a1105a1704aa3434d82ce0f7c54542f183a62bb2052c5a7068d01861788185048e0d349c983bb06ae3b1c243864301ce09bc22486fd03d60a5c052887910ee000442f88b9039e018434743bb88920e447ef839321722a84af284590c2e4f021c9c769084e116450d89c2872300cc22490b70c422aa49e04383a6020d9e0738fde86af0d5c0c2434d848e06141b3838319ee3ac476484bf0e520d3438a84492c9a0f94267842705fe18ac9e74383830a0bc412382f3069a12fc1bed14912790de675884bf05e631721b3c2f101ce0d9a1b6c36d06e757f49c3436da3ce3fb21b3c2f1048e0bcc1ae43638242187a1aec25d05350bce26782f3168d0d5e243893c86a312fc1a6c25d18150d1e7ac8fed0b02593a178d159048e0bc47ac81850b4e160473242f1830a15d412382ad8b4e39920c2c18505e20ab47d98fb113fa3a5a178c34705e2151472c4347830a0ab41a391891dad0d1e1a3834d00661114512911f08b2270c21d85bd086d0d3602089fd1d690d1e1968ed48677111463092d50b4d0cb623e893c863b347480142bfa172109a156c2bf030a3ecc74b831d010a01041568f90863b01047c8844327263ed4321825300424e1c023882d0ade197c2e08b21126d0b8607386fc857f0afc0c2804105e20b820e6c86503990c4622185f1091a1ce420742bf830a0afc188804106324002188c311057e0c662218350862b0a5ca9b958a8623061415f80411d6a3fe471b8b2323a90afe0c282bf1dae40b4020900127260c4481d42bf830a0afc9c98447062a09bc18c897d29421e94209882d0b8207ac48695d90c710c66123847d18ce1264680802a862b3b641b1902e862311ec20142bf857e0612187c0411f210bc637381848513169c14442e1a3c6400216bd3c127260f8c3b442bf808211f449e8eb48573093459542ad88862b8a0ebc24d0c8609bc24487a50826420c7a391871af2529c34781d70b5e00a41dd9260838b0a0c60f419d85764b6c28e4185830a406c80c8f9d038a3b020c2d0191f3a3b040c2819d1b5236942f8848d2546110c01b888e854f09745574291a8ea10da113d08b1106093432381ad04ce5654113428d8262405a140c8331af1085e41d80fe838b122449e41af84961814482887d225d06b689e826725e1067659e8fee830b40647ce901703ea05ae2e384a48263171c0fa80211add0256238942f2a3d024604a82d7012102562c18091252a0254576808b002a1f0409890ef0122025494f80150b0632543ce818515da01043cd875302d630d475d8fcd0c9a3ffa0b5c7c102d654042a18c5105e20bbc1978bd905220a0460f40df9d7652b47cb40b988e2442c1f192d2812302e43e085ab017200543e0813121de02443ce8aff03622cd415f85a48123) (q (ReplayFast.packedGroup 6 0x8cc6dc8dbd082a0e2c7908825241110562389215094e12e425893bb244e04ac0348781067e24721f3c4bf07ca31721ddcfed0a7e403a1c5cf21202658cc80d435182a63bda13fc8b310764f720c2c53f1d8504567748efe808b061402d804504fe3ce41a8838b1c4204547d0438b9f42010496a8f9482db04d40b6435180b601147d08e9b04fe3ce40c284791f560d449b58e2086a3011402d827f1f4201047ca81850b4e111479c8fa10b0a021c56f427f808a016c035818504fe0cec7d0857d0b463a6c23c92d51c42125446188c122ee41648f881171d36388400e8fa128361a7c04284e684ff011402d8fa100d606147d5833b0aee3a6c23c827f1c4200741f3427f84fe0e2c77f427f806611140738063224e04b404b961f0a820c8417381a927260eec13f433b9f4201047ca42d7a0f6230c00492f685374cd47d6411184122cbc07040e98afa50e2045c647005a2ec2022c05b030a03a423c8045011639ec2c281110d563762088ce7b0b0a010419d8e908117061426780e8808b03a40c2808b00b601ac16b8415053637642be840108f201440428111092a3a5446088c520b2207434f8139028614440db80d3159e011214dc41505ae022c02d805100d60d44088c1ff27f21bec3c184010b4620245bc813d010a0ebc14d81bd2b8e044419f8fd30e5212bc3df9255006a4f9c861435185ae03a40c2805b08f2043c1a88e1a882b03a402d837905ae0614074805b0a250d462be801d1ba10b5e0c280e908f2022c02d805100d60d4420a82d71d2a13bc2bb8445144e290221eca35237a3a7220ac18500b601ac04580e906a20de60208e9086a317941a84373a9a21cc4b0f898e85af4fe40ff86fb08021e0c5bc813d0b4611bc4c493ad2972261a15fd23f006611149c982d708b20afc21d435180a210040738139037206a49c983bb06a215cc1a6c2530042011a13fc0e7027210041a8819f00662374b0485bd08c2270a0dcc0411f1e352c4fe8f930892051c1c58ef4828f04e40738067012e0bcc872939d037245d48d28826821f5a0c9ec40e98116016c03581851d2603a4799810f04fe1e0c2378e190182353c02891e9096a228c09f8ef70a7235c44e384f7028e046450284fb21961f9213fc0e9030a016c045810f1c323ccc7498f9b094a4d9a087cf331d26021c0878f331d263e6c093857b0b4e29dc099834c821f4b547c68581097e228c4708ef681d3016c045806b030a09fc07485e51f3503a67498e19003a10046a7805109de15d409c8373010a00945e08ef7012e43941bc8f8d0886572c41290590d3e050c0db810f01d2038423080350be610f21bcc48128d2510a1b9ce9304a6105213fc05b030a3a4c13f81a927263e8c1a0c2530b9a4e1a0d4c1a908be130a13fce931f1a08fe1b991e682b3116423089ce8117016c035818500ba09fc1bc8159047e022c250423f80ba010496a8e9100820d04798415984fe0de402e823f0afa168c0ac4513848201042898e1689e71c6421f44c3a21611140d48bc7085b11942da89c286f309fc02e8e9304820de4799842d1c3250f4252c6a9104910b6799805d1d2604941208071104a41640a692fb25aa3e3220acf9f0fca4e021bcce9300ba0de49468ef684ff017413f842d08f2105473d8dfb1d29105602e84151e6a0d061a08ba884ff129426184f31d2a09fc288c0411d22110c2778479010a4ebc461895f25ed09fe2bb84ef00ba0104748939304c63a74128827e89e71294267c2411401130e252847900ba130c74a8e9909de1d9c2bb84991eaa230c4628ceb11aa207428b84a7242a0eb46ec80d325fd130e23c805d048210544d28e1b00ba10540208f8f04821114ac844a59d26090402e8f9b09de15d403244a184c60944557442d80ba3e6c7498f3309de09042bd806488434e4c74c4415848213bc2bb80648807010402e8f8f06b21d9c7aa43b98ffe01ca1d7c13d0b461e0c20081bd2b8e20241e7816e8757220c486905903ad0e4e26c8b6886f3508441290e286db245c023416da3ea3c1caac816c863f4cbc75841c584de071218cca4522d9085e10b918684ff27ac8de405b830a016c18f827f08f201045848eb884ff09fc96a831886c737b4771432ba602270a13fc31906564e4c02d831f030a09fc7678ee306bb15dc6f64351901649a41e781ba86570c640d4891707c50c6618c831f010a084c54e81f303ea397a193c00527710c7e02d81850afa291a14bc2471d6e07d42e3904b17d61f7c52682970c1e19141d5826b11da17aa16fcebd0b463aca166cccf0576129c1d68e6a857f356415f42a7875e200a0d4c445006606a20c0d2a31715056612f8c0e80df1d4c0c0405b80b6409c0c2806f02b20b341539159030a016c813806f02b23fcc7af871d20210a9e7f98ec51ebe407c15390110b0212fc4708dd31e3d0a9e0fa847f004209141539365094e20b4412888320d6277432082df0b8210a422c84bf249610b4303902485bf091483e42cd82b23fcc7af93031c8d05660ac92d523c6391c0f9808b1d8a091410989a682b33b147af8021048a404427781270af60a9c9b2942b094e20943a988b702b200cc22287690726109c22c843b09760b349c99025090a169cb3c854a859b1704956901e82b33d7c762802126ca209482c8a311c8d01be02d9027030a01bc0ac90108537) (ReplayFast.packedGroup 6 0xec2037c05f002a01bc31d902886bb0eec809406f812a01bc02f87810b42100440487b10f5620344dc8139252a07fea68839e80df025402f801501ce26e494a847100de122c4e18fdf2602442a037c069002a01bc1ae83bb091209240ff435d802a067692c8ff480df3c3c24a8f2080bf025402f806b1d2601bc0af8f9b033a0a64034419d823e1c5a0afc1210e2d01be04a805f00d63a4c037815f09f201ac2d0913082bf3e8c2448fa10c8616847cd815f0802039c4dc81391dee06ec0a1915f104a4e1a0afc0691f424f147d141598b42057c073959e81ef26e477b84f501ed04163b3841709ea4c6c44388ab11a60672037cd4f009611440378f9b113a050c7498fa1222a3e32037cd4f009611442878ef709ea3a4c2d08f8d00de100407bc483005a039c09c81bb0286041400192b280df3e3424184170a1e3bdc7d0954d00d1017e04a805f1d8a3b242d0806f09423b1c13780f7237e3b1c32181170b423afc140840109163b1c24480e7137206ec736814302c601ec419931b02b227e207bc26f022e168467d8cf71d624744761835d01ee262403440f7849609bc20b84890c8626e47368217230e03dc419931702ea0dac330435d9d7e105c4dc84851cd90a064dc822880df168476284a100de1004140878306b90a062008ec70c86168475f848901ce26e409c8e6d133a06ec98d8143050101be2508ec7091209bc762806f091601a412584af0825068e019844513862c84a5b8d592602068c5aa44af8c86559c47d88b90d1e17744e144a180de33ec67b845181ce0c7a209cebf027644d218fd3930f5a00cc2d084451fbe474c01b9321098e26a2037c31f1d89017e04a805f00de26e47918121238240521e1c11f05bb26e4791406f80de0b741b3c44502722d9216ec05f04d101be02f9027049a01c4288882c80bf017c037863b20490566a5b89c280df025402f815905ba01bc1e1841303d60d9a1e1d013053311bc435406f849a01a4037811f0532190c1378489094a01e40009431130220b41b58d30853326e4790406f82b20b7412685a100e220b42b78883121a0f0c13792131e8e01bc14c43c3a5aa404a1c9c15f025e06f21aec80901ce04e40dd8b0516d6158c1c942dd85ba04844dc863b1e410b7616e8069080209342d08071105a15bc48683c305ba01a420085a106b90e461c890aa86bb36e4019848b053e039c09c81bb02c2058c753813120410b76245824d02561d9c038882d105615bc46c956713723c8427a851d094e039c22289c3084e4c047ef415985ba0d740348401049a16840ac811708a21e0c404879901ce536c0a184a109123d1c486939888a3404c2578fec82b3100412685a100e206b425791132026050c27c815927f204f4a6d94d50ad1032627c815f0f2e4eb406495be86bb0d7408f91c12ba50d7612685a100e2209482c81ad230e46fc80941ad904a4164416890d110606b216ec0a50802168416e812113723c842578f0e85bb168412680710802114425041ad9fea360c6c381d6814b01a4095824d06ba01c202fc095091e02940d6901100be4e4c29441ad814a02543d685a1035a4e4c16e85128a5311144e1846f0bea2f1a289c095014a06b4126850f0a2220b403892d5045114461138068835b06b420089930f060c720d6c51100d209340d680708a23143c02f8228835b20b4845824d0a1e130cafd8f0e814b02543d685a1014a4e4c0d682dd880208544c993210efa427c7ef41ad812a143c2478069049206b478f825f05ba458a0d6c0690ece06b2052c50f014a3fcc273cb431e3d0296287824d014a10044c98753167a3c3c27a812100e220ac46c875b0a3a129c07381392ada2c0a267c0e713f50296126850b0a1e01a411484cf1e1e01c4416908b014a099c7d344cf8a16143c114824d09871eb42d08483222601c40a188250e222482257c26f0c8600b48c3947710661e640ba891b101112961378249106620e40ba888324260dac14c435d86ba12868128b3d1fe9121627a821688a320b4486856f0787484c3a988090f323d1a1dfc35d00e1060e0c1956686bb209482c882d0ade559c8c38ff2863b40447cd8fed09060efa16fc143222509a603590271fee2cf476441ff8c9209a4228413780823ffa04ac045002a0c0c022831d03fe0d7432c80f3012a341c09b40958a16196407980411d7a33cc16f877f0afa02541e18c6086bb0c740ff8045252a00541ae844d9d323a7474b957b1d210d7618e81ff06ba010475a435d808a07fc00a831d082a01041ae8eb2887f11c4253841d0d0d10560208eba863b07fc0228015063a0c0e0738302863b3b0400a8ec7090a3a4c94a8ec31d62492c29d88b083ff011400a80e7060623dc0ff831d082a086e103821a882b01040ff431d882a010400a80e706060c7220ac479002a039c181857d0932230c68c80df8082037a0ffc045082a47a407384b525aa4c2c09d85d9064a02d417a87151b8207fc1734415808a10547ce8f9b09de15d47ce80151f46121494a8f9f01ce0c0c5cf8f8d05e6105c25f924b115622bc44588e30a961a246449599183910560229295002a039c181841520363fbc29f901686ef00841bb4415808a18ec20a430388e24a54222876922163f7c01984b10ba2410c21f93110606113224ac53f1e39105600a9029202613bc2ba80152026))) (q (ReplayFast.packedGroup 6 0x12c0eb80590082183475c41d780b23fcc02c89e11d8905de3a987c10ae61f3c3e987c50a6e31541748ca4816342841c88fde812b14bc0048b58810307b448084552906124a02cc04b00b20204058809502ee11f4237910b0b82165436e849882ef165423787c11d22078c2cf8e97279605dc22481d71d31078e3e08c6108923a644d096508163012c04080590f8202c4a3680951d2a11f424c88c302ea126c3ae966f0cca3a742e384208163020402c8379012b020402c804b0f8251b41a6408180b23a4c1298081088a0f8c04a846f1642447c2e093932d263e8a040c059016211bc7c68e9304a6012c3e0821908923e7c4d0872103fe305420e8263027a4a947ce81e30101086639780b180b23e347498f9b0096162c1299387105a209441591770ade416446c95e928b63e8c77b8483005a01e413280b113723e72058c4ef0569025602c8e93270e20b42b7804b1a5a3e6a02cc04b00b20254058846f2216170423e85952875075e4d081e3095505de1f38422816302540588059009601042ca81770892127475b88c9102608620bbc5951642170423e943a812b02c402c804b03ae091c04a847d0b2a126446188c902ea220c486881304323b349c98ed104de05dcab2421983ea1c842e38612812b111404a41d7848e02c402c804b03ae112412380411d663adc77d85c72462230a0ebc0b100b2012c0d2c041012a3aca058c0590c1a012a04ac47d0819016607381a50892012c3e08095088a01644d081d7027a12d43e089a108de50441a392a5099202c43908b3318fe135464540b18162405a0ffc7210b8e32720ebc24700d2098c3af8b11182a305c27184e1181e149c60340598f82403c39082dd11ea01620d2c2470a010256073804b048e142c0d2875d0a16091c3e08139012a075c2248219048e07fa10cc2470f823b0c08d81f50b8e184c10c922e85bb07d41ab909b17c507fe2c5875d294220b4415856f11b248bca9885c71e39075e3e08c0518e651441cb80ad016a4c3425c878d0e7e2d142b241c58b161d7401094a1130220b441584550ade236428b9551245d06963e080690ebe098c0d2405980b22bea0d2c793182d068e2ca872111a23542064d45528b5025609c89b9012e0cfc3d385a50a821e34649405fac263b12025c05f012a012c00a80c900d6010494a847123123af4773848b088a270c885826f213a306a064c05f0096005404a80c903460de402f80950096005432c80f3034603240208f971a9611f49c288c3034a0c947c741a5808216842c48a351372042477a40c9812a012c00a80c9034711c40ff40c9812a017c0258015008219640798471252a16840eb8cf3038a162475993e109f22e043bf8dcd26a63a8406481a30cee0fdc20381a5069e107499b41c5838a3aea0ebc05f0096025400a80412382347406fcfff08fa162406f41938be6083482b8fde8247363c0eb404b80be0254073812300d6012c8e081931d2a3eac6ab80411f1e00cc245844513863f7c18f843b2602131c885845b296a3a9c4fe8fa88327017c04a812300d6168402589b901ce064c09c8401037657340a1804105ba3a6c77f8f9508fa048418f89ad17263efa16ec0e70b42100409c81bb02c605840a195cd009626e416e80411dea3a4423e824104f5064e091804b00d602544dc80e700be33ac0c98e9b1abe3bfc02084f51f2a122c22289c31fbe0c7c9808589084e129c8e193ba8327048c04a805f00d626e467585a10096039c020819319ce399c748831f09ea162421e4193808201743b3804b048201c4416882b0ade2364ab281930066122c14f831f1aea3c020c9cd751de9048e02f8095024647040c982fd20720cb476942fd808226e466c8ee51e5a402c090836683570fec1f883088327470409c819301ce168420095cd037605840b1804103560bf416e8ffc85fb010407385a1027210040dd816302c257348e0819305ba0cb475941ab81ce168409c84010376058c0b095cd032626e466c82dd00823ae40d58f1685bb00cc24584451fbe3a9c21d8563264109ee090912500060d0a0d5c1210b122daa091c0951372039c02f827b1d5e01048e0879302460b740d5923f1d7a0b4480542dda0723b4c125837a835706ac7728b23294506ae3b38b6f03561624649427b80be02548e089b901ce010413d82dd0a4a279c7fe8f291d9e371c7ef811f049211440f59461206d0b7613d805f008202548e080e705ba33fc7528cfd1d66092c24589c31fbe11442ee81eb1da209bc18a42dd865a017a168c24b025626dc2278168854f0cb44f341d783ae3ffa13dc05f012a168413182a7173a09ea153c24704f71624607420f9cd60cb478b406f882e120caa6405f812a017c037806b0096353c2d0818517021dfc94a84b3095a4d4c93785d125ca0b443d582a6830b3e6c2389295002a039c4dc8ef709ea06147c6848b1386442c7ef85d12085061694a8f9f002a3e8c107948880df0254037805f002a11c40c28eb103ff122c4e183832215061600a8ec7252a06120d1c809101a4114a68827a80df017c04a806f022e068c9f084f900d237341e141a380de017c04a81a3202a048416e41a38502045c2d087810802202440687ab0f624a540ac81fe80df017c00a809500de11cc1b5902904de4a54811853f1fee122c4e1910b03460bf4932436b89f2) (q (ReplayFast.packedGroup 6 0xe001802b01034a549c980948057000c025802b00eb1afc02bc471221617440738fdf01360c0a015c02b00ba000c00a804b091a270c34a812302ed000e02b915900ae000c0258177059a1afa02bc02b00ba000c02b8075252a0cec0208f8f0b12020203acf9b1f463a4c94a93c51f41015e015805d0006015c23e80411d220d64118816880af012c35f8f9f1f1a3e8c7498f9b025606147ce88d7244201d2001c00322b2015a02cc041188a3a4202bc0030096015c0bb4003802a00ac02580030d5e01ac02c946d00560cec0208f8f0103017402080a51d2101667cd858b1f4201740528e92800700ac0258177002a017419d80590a1e000c23e80811d2a399c9d7876719d6162427a948281030904020805d1f1e0d640404003809605dc00a802b00b21eb428785a1067601747cd8f8d05023a4c77b802d0ece120c12084f5020a190406888fb104a234c33280730a3a54c42e08003094e4b6c21488ab0ada211c3a5405980560cec072802b00820162072c05d1f363e847ce8e93015315d4052c241015101662018f90805700ac222803300b2029404ac4450096013c35f86c1012a3f7c072816b0e3218540c9910b084e116422d8aa1296a42e20b5c4450066270caf282d902d5016602c802b009600549c9848d02ee270c34a847d088a00cc073806303d64e4c24689c30bea06a462f8cbf0b4215b40a181988247111401980e700c60e4401b9393105e449c24689c30bea06a41318cbf1efe08442d0856d13460c840c882a115f1016601592d500b103ee095824900e220b4415856f11b20b7206fc391100d016601584450066016400a80a5a52a11c488580e706061744031809b8916410c4e140598056012c02c86bf05c2025630e862713861164885405980564e4c22280370066039c4178063045207ac02c8ec50466497403840598066111401b9393105e08a4034824b00b24e4c76184450066039c0318391006e20bc1149127009612344e186950bea05dc0d48263197e3dfc2d085c70ada201c0c890b5169d0166125822700e100ae025809500b24a54360809b22b21f0494a89af008206d406f80a51f9a35ac7e3802b275d037e02090091d723ff413785891695029602080a51d7633b4759802b1725029602082d103ae3ffc091800100e21294841409b80b2025494a915901363fcc7f680a51d61026e04a915900b24a54034809b1d8e3afc0c18ec4813701a4119809b2022409409583be813708cc03480a51b3e366c809918701361294038405980b2012c04a86af252a26bc0208449252a45640da82b50892456494a8041036a069406f900b1ffa4dcc0d994a281bf11248ac9295008206d419681a4815326dc22a806480b3025402c806900961abc76483d9252a3b148ac81af1d7d016604a915900d2012c3578449252a08cc054822900e220b4415856f11b20c7416e80588153039c4dc92152c3e0f942d292911631016602c808f1e3d02560258177012a1afc16680a9012a010406f8ea11a3a3f3206fc04101be32f475d40df808211f412480fb01bd02a602580950d7e05dc05482cd8efe0a9e2d1819d896a566a054c09501523b0c75881578a7e3b1a054c35d00d204ac31d819c812b012c0bb8057002a02a40ab809481031d9c2c4808082af01047598ea11d723c242c488c311aa05d407382cc812b012c0bb80570129034682c906b276250342ee84bb076a11da04ac0a9002a3b1403480a9009600544d781771d623afc3b380951d82168428787ad1cda0a0427a8767005a0414320815711f6234caba851d0a36170425392db085222cc2b6883b2c0502a60258015135e05dc0688057054e0104119832d01523ff2068c04b02ee034402bc5a301ce4a348e091e9096a1cbc09d8c5b2b3602d43fb8057131e0b9a068c015063a01a4119804b02ee04ac0388825105641ac46c82e901a226dc3b384a708aa019426f8015009605dc073825f071e1fbc58a42e9802a3fcc26191e720310b7609595752aa203420d2c0411d7a069475c42b59f8e3abc20689e6812b3afc27784870129091e2b7889280af06ec02b81bc844f089c416421980823ada0f6c09b2941078e12382451d89076e23e93d909de256446041d79ffa50c4091c82520b220b448688831b16048c7fe41b5a1e2279c1268ea082ef1b1400a86c2813720b41d5882480b3005435790268097012c02c84712216005407383031fbe122c195404b8136012c0bb847d043505de020809b8096016494a8015173e3e8c1ce8f8c8097016400a804b0f824a540f6804108fa06d44d081db04de05dc0eb8eb71d4207d42ca82430135075e23e804103b609bc0f141b5808206d431d85ed1d6506d602081d71d7505de00a87c108e24f843c5813d05061244611835b157a27dc3658177036a0be20f6c059252a07b424482191d6217847614219a52a18ec0f6c0151d8e222481041e384720e120ebc7011ffd01660f192d5009601640eb8fa11f56163c74d802106d9078e02c833b03af012c0f181d700b207b2058c445016101860f5806083db16540f6939318ce0d8a0f6c4450c1a3b740fa92c907222f4a0f1c1d725aa01640eb8ec5294220b4845824503c64e4c83b902483c7075c02c8ec5048a0f8c02590110b161114019901f223e1fb40d489bb1fce1164132902508761a8c2ab8c6083af) (ReplayFast.packedGroup 6 0x26e404b812d021a499c8fa84ed08ce11840f7867703be3f0493a8be0840f26c41919305016507be23d850b0d7239742d28967037a2bcc9a082a90d122ae20f6c46708c211c46598ddb1bc63c2442788c3243e26c446a81a1087e1d840f1c6b91bd505ae091816a83b7095c1b881c5094e13b497e950b0ea62ef49c241d781b23a220d2c4710bb206920e2c47102f20dc43288984837323f432e41b5a1520b020d9c4b11de106be3928ea883534c6c45541a5a44e213a0c9d199024257220b5c16b1b6e064c68d800d0349064e0c981a5830a3b8c0208ebb004a3c244628c35103a423c76f40919d5e0244363416b82d6061600e8d46830306a40c0416b802a0104012805102d6061475c8ed728b2060476e41858e4a01440c281a5030312342218439030106b676d94091cf105ae00a8041004a01440d68eb9035205ac76e41ad80a21c940c281a503531ac42478443081e17c421c84c7098a4a8c34e8a150f66080c8658638834b01046768cf10019068e180834883031ac4221905f0301019612a806483334dc407e419388fa007426b419188fa2a1a0c2cd091a1a00320c1c6b10d663b820b5d4411e1105863b083db0345057e13a86490a0a1ff40898143066635fc43f41598b221804a26415788b64b1a0a3c4ef1e1503de07b954e826300847f29282824749ac5c940ff8eae53b420d84191c5103de1328a5a81cb507c46140df847a4362068c2750b75026e3238ea2810305dc2d482f080eb122c223947300b300cc31840578492092c762404f8a0a0faa025c05722b2000e02b80810006012c1bc8e928097000c02b8081252a012c0208eb319b23ae2025c00300ae02047588483005a4a5490b8ec48007013c001805701024a5402c833a8007013c03a80570102112494a800300963e347d08f9b0042094c20b815f00e620b441590e70ade236404d875d00d61abc0ac8fa31dee13d407f409b8cca19842e084552236109a02fc041065a3ff2027d18900ae02040278fed00ae4a540408ff3049a112402580f70d5e07147fb404f80ae4a5403a8081009e017c18e404f800604e4073805708924a54025804f0d82034420085a1037605840b1820d279e4c349ce405f80ea26e402b929509ce012c02b86af00ea123c001813901ce4a540f18449009e026c0bd805f0bae189c031930d001e02bc258841f228d026e0e28dc080bf015c2248427097212c49e0845d00961abc03a848f090600b44dc800302724a540f18081009e026c0f5861d292a099435387b30f1a097402f8f8504d1026e09c80e700c64c34551939d1d1a4f3a03ac0570102037c072837901ca015c94a80df0102026c020807481cb015c94a80810006012c06f91890676013c07240df80ae020404d929501be3a4c7628eb11d7e3b04763841709de085a06fc057252a026c04080df1f1a3e847cd8fa31f3a190c010825313ba4f2206fc057252a026c04080df01ef3fcc0d694a081bf015c94a80030096026c0408449009e03440a394a520b2461c1c540d18e1636f46da8cab03d9026e02580570d5e169404084490006039c09c82f31632541c948930d015901d675a8eb31d72076c75d4057800604e4073804b02ee100402b85a1037601d4019844509163f7c21d83910ac6201c3c080d10d7d01d603a804b02ee000c02b80410272039c20085a10376050c04d8e9108fa037c00a8ebb293635e206fc09b0006012c0bb8075008211f4748813901ce10042d081bb02860c6475c405781be06a400a805681bf026c03a80df002a113403a809b01be0054b1f80411d6e3aec13781f5040e28aa06fc09b00ea0de402586bf0d0601d40bb809b0f8205c423e80411d6a3ae424b857d118623240ba885f1106204c14b409b8006012c0bb80df0d7e1e04153809b0096037c35f807502ee000c02b80f702b211f40208f8f1dea041601085890cf503de02580df0d7e015c04d807511ee01044258f8e81cb06e418740df8006012c0bb801501a2026c03a80411f2627f47ca40d18066123414f80de8137462403ac04b01a2026c75880750136000c0688eb1009605dc67d801501bf12344e185f50d2a111401991d30802013c0d48cbf0b42131422d856d13b615540f789a3065e0d4a04dc0d10096026c7c6807501a2026c7c6848d138617d40258695002a3e847cf8177000606a465f82530b42143c14c856d18de3bdc7cd8143089e09ea04dc04b01361afc06880571fea3f9c7f8409b81ca00540688003009605dc200804f013616843d6848f01be03dc019844523a602744e1829f0bea13142de8cbf13b6117c2b688070036065c1c8930c81ef04c47f940df891e00540688ff101be11144e185f508be2f1a06fc48f009605dc3d685a1002a03440018401009e3fc46d68033088a474c88f89c3098a116c2fa855513b6037c1a940e5802a034429e81a906fa3fca068c0d11d263b0c0ab80d1090600b400a8ec51d26012c0bb80e51d8216843d68a4504ce20cc455807d281a050c8f640e581a23a4c00a8ba31d890346025817701a203944f08f9d1dee000c14c8f9b0b421004001812101ed0396068804b02ee000c0ac89e11f39034606889e104023bda068c003009605dc068847f082e27847cd84ef047e3e8400a86371f450346237855a81370054146901880bf2cf402f409582a609ea015c0411d65))))) (q (q (q (ReplayFast.packedGroup 6 0x26416681ef0ee642ec336867525ca024417a930506a907be29c8d71053e456a0f1c1e301c907b622186b715c5078e25a8471221d039607290591182030424e41df8afa165c7b841db8d7a16ac576415983b6478c1fe81590ae604f423e84971182416425a91e927f2426c14786bd0ae240f20acc13d07fa11f425a93f90d7a12644609059003a00949fd8159058a519a0edd02d24fe3ca20e9ce751dae50240dcd059118255da0d2c4710a6e14d42308925083a10e20cdc4b52b4906160b381d30b5248ac54583df1aed05a623e85a502b3009448592b88247127446088c520b220740918c251da9048e1ef869e821312d48a74027847a009a072cfe31da103062be897c804f1c947ee400d8de61272002c005004e00340608def1bb20054710858902d103066ec80151c4211f406086d71c05030600a8dd9137238840878e1c801b009c0028dd91c46021400696851c410036711800d1c3a042470180c102a237ba060ce030182010470b80510a0a0392084c00d1c3a388c23d8589137204246f7400d9c460a0c13a864912a64ee2002c005004e048c00a80411f2a35146a4800c82470014013804102463e5a0aac1b9093900160138004829f4cd47804105a66a3ed2002c005020a053c23e936b002a064479c414f9cf6053c00a8e9b004a41ec74b850508fa0e9c0a1960917ce01720a7ce67268e39ea082c105000a11f49b593351e75041674e800502b239ea002c08502aa04140028015030900160b88015033612340288e9719ce399c23e802509ea162478488c31182416403c807704ca053c0028443081e17c49518adf0aae1a9a002c47d002a3a6c00292f68337066c00e80251782043c77f419b86be399a0c2d3d7118645dc61395cb1dfd0016002818512cd05560428105002a055411089b903223eca0aad2e909de15dc23c848d002a05c40288ce71d3600949ec88c31182416403c869f02aa191c97b832712ce061420785f1254605aa0c2c96f19ca33840bb8f810f82256c98a946682d712ec0add059116e01e42a58265190d04160c293351d39009e0b58027020903fe3b180fe8227044ca864141a0b2056a082c105008237742c4847d021237ca082c041020a05042c78f4d0aee11d20a0c105033611f400a8e3b093229bc4614105828204120d0c0411c7904160cd9529008204146f94141aa52066c0a08f4d298d05064dc8140833701046ee4141aa52010471e81411c6d065e06f884c804f05ac013417da2ee211caad936482d312740d288c2821305f40848498804f01440138169032e066c0d0818103b611f4a5986d71c19076e6e18e0e8343066c6e18e10833705a46f48de71bae060423e933b0de637920cbc051004e05a40cb81a1033506968bb82412411068623e81a1034a26e49db81b1848245dc510852300e106960d0810f030252cc72b41a188fa06844dc85891e1205f46fe81099186001408441a1a5d239620cdc1691cc611f40878e5b0b12126446189b922ee23540be8dff000a54c4904865b2635065e028802702d237a46f3818108fa18bc6f24169802a37a423e8169032e174c708419788fa005466992e91cb6122c0cb8589033505a600a8de9002a27bc718415b829a056c0a3402782d2009a0cbc3fd00ce1414842812f013e065a0cfcb991d561764913419b804205f20cbc47104ae4a6c42c962d244e26c43338709074905f624c88c322ee2b04291922a82d32e4c0b0cd211185057e12b87810d720ce41d2410d8c8609d411d920d001248d2013c051004e04346f3815f1baa13d42c4944d237a2304004854682bf014401381611bc604cc04b815e82c311ec0a0d3d901be2302086c471196611ec61a8de50b123c2446188c1021a122c0ed8067299637546f58d7b0c921c844a1931a821b378c06fd05904ea52f48f940278a1604340418161028205f40cb80270c864f146f88e2d1c09009e013847b1be238146be950c804f11ec013816901be383a0b4c94708f60394276948714f21ae49d78e011afa384a0b0c10d010605840b480d11c0905a6095936d104a41643248275047a229400093fa81cb122c0e280d11971009e23d80270256039424c41619bb6375c0b095cf1bcd05866eb8cb300ce142c61a8de502c237ac35c8289091614140e2410d821a142c0b4819b278a1c8c6f884f50b1211ec8de80052455066e6ed8dd50b1251348a882ba82d30434b4289b91bb6378c9ed88c302ea5a32086c10d032e142c391847b047205a20cbc47b1bb637549008f0882275414685410d937204346f389e7022639620add11727bd044e2bb812b01ca502a086c12d012e26e43418471186a081c25c84b1021a10942e881a103be056c265819b0226067c0cb83731631044e09689b90362044c0f1419b88720692089c15d025a025c10384b91372118408992671206066a0f1c50b1cba1694048812b14ed066e20495bb100a066c1b941df812e47d41118461087106c628586b91cba249a0d0c5d1012e081c25c8cb31bb63c2414e88c3066621b4102410d825a025c10384b10972129c4dc841d021a050c42880671966376c6f181ed244e068494d87530ec2078c231410d825a025c103841d097211c44dc86830a1647d4086846108ce142493381ef041a19dc0ef8fc1248a0bbc2b087310362202a106c2b70d724914a8541ef8d06) (ReplayFast.packedGroup 6 0x3a002c0050dce06640b580f9008200540b581991c7a001468e8ddc833306640b58de7231200120d0c5f125461abc04d80448333005461a8005033213ac23e822f04ce28aa0ccc68d0009026e247809a830b004401192bf0ff905aea48800482c3095c0b487810d7218d475541598c864a749d24115a12a04520a7c4ff026a0cda082c4f9091e38242ce8bed113a1acc3d684c7098a05943bd8104823f0534534411591f6224a085c02302d504161e0880881371eb4357869c804f4fdc130400b98124482002c00b004e376404d8027001600547108051000a386c0208e17001e27f470f409b8016009c711800b004e04c46ec40278016009c04d801508fa041474d801d26de3ce48e08fb327b6230482c91d92812050c08a410588fa2a1c23e8497118241648ec81432aa6502496c8e97238239ea007c46f114e103c221800f0e36108c68983108137026c013800b08fa04149ed88c120b24764a0481431dd2053a04dc00b0136009a072c13d2549026e0208085013603940858025266a0a147dd410ba3c649cc7cb40e59d223a7474d8c3505062b3c1098a16813711f40208a871d22061474e40278016001474a847d004e00545438faa804f001414d800b800a009c00580e50216005407c80411bba47a42e093d7118605d404d410b804e002c0d080410262377207cc0411c7503960208e34815b0514960400b804e001402880ad0015030e2cb800c815b058405680c3002a11f491c80e508fa042a072cdfd267e383a061c181002a379c23e8dd72cb63792056c161015a06048e0847d002a030c4fe965d1cb1030e72b8e5f04822762056c1811bca00546f3847d238202b2005c051004e00140058160815b03a46f1400b8016030c041923901ca06640ac80f9022e148c08f8119015a38120acd1e302b1066623e8e631c1e37f49c281191de503e6b4393852be6502a072c0c32472375c6f48dd50b2e051451f40c380164a3409d91c10332068c07283fd04ae1e2c06193fe81cb11f4072823901f1068e7318dfd1cb2054c13a95d68333470409d91e9096a32cc6f380550bb205562e8820722b60dfc25b400b88fa47a42e091e3096a11bc0cc800b2472042a005cdd71bd2165c32181550ea654f400584f90a6214e42ce813f1bd61d7c6ed419988fa47a42e091e3251a4704005810ba7ae06c4461400b88fa32c46568de51baa37a46f1857d02a613dc32193db237a230c46488c10012002c20c8175108e204c82c88b700fa042caef854f0a9a09e413b873b0d1613042d9416182c2005472881811c9e27f46f041619ca637840b093d682e71d3c3a691ac8123051495d92d8804f148401340778c8e01da013c005004e01440488199035e47040d1409180a206bc0488181002a05cc0eb8e8908fa1ad44e0417393a24dc4743409180a206bc8e08181002a024476e8ed7004a4a3473a9409286620d2048d1c108fa06048f4928d0b82024424b88c3118205d482c8173035a11f424b88c910261c840fd861282e747a42e085a3033a1d4c0b94091812239cc52e8ed4835f00ac0c087251d9906460208eb880ab11bc12b878b027a0152048c57d1da901de8cc82411819009e002802700ee02440d7801d032106be020802526be3aea0c8d36f11bd024602093351ffd01de002802700ee024499a91e3003a47049b7883c8123024403b9335206e08e4012928903f630d48194091832201de012847d01224cd424b88c120b201dc0a18dc523824b647454185a3c64e1446181750c8613e48f481850b8204fc8fb8251035d06963d5880882b347a425a81b309f211bc24581f7170217642e88e091342489c95086e5001e25844b8877303de134c2708531027e258c4a28557283a4012013c005004e05640d2804124e6400a0d2c29302b305640d1c0411d6a009483d80fd00824f6c460928d20b25024735415980823fe40208fff24d64f6a013c00500a20564013418588de12d48f494350a7105660c88159004a061499a93db1182416434f94090b8906169af8ed882b3064404840998e3613ca013c02702b2020c04c81850346478c23e81df0932230c8bb8a4f045a0074915811708de228c25a81db0f060ffc1d0853909fa0d24a7381b48347228c0e94159813206140d1801d08fa22fc116928d02b1068e94681d2830b4cd481b40998132061409f80ad8f16095c2d885ab015906163c5825707fa4ffc09e878b251a030e238872f096a47a46b88e8f03f2271c0d140ad88e206944974099986a024400e825708e211f424b88c3118245dc82c91f1022e026404185a712fe0a2435c8185051e06e457980971af62b6c57883ef071a567430580ad01860c2a0dcd03114623db204cc25707fa05a40af87a7013105a6933828f0f020e8204cc3fd02be05a2048d3351da1009e013809113ce007423e931281233b8c0dc8fe2804f026401381f7003a11f404881e3262632820f1c5730efe1ae45e4926f14be4d4cb3a409188fa2694116847d003a48ac08b8471012212d43bf86b92ccd048e9ab91b30c71039625a813b23d244c4103918b0bb217448ad8011053d0246116811708e212d48f482070bb2174400881ef217619b4048856b29c60d52013c09908fa30d400e8027117d026607281e30132020c0f681230afa1b1c2f38ed8813312d4238813b23d2081c2ec85d10022)) (q (ReplayFast.packedGroup 6 0x3410c408b800a01fc8d0808b01be031400280ab07fa01fc01c80ed1a1e4e8c96f408b88fa03140608eb701163b52060c00b0182003206fc0c5000a02ac1fe807f007203b4687813925be47ac0b180d180221d1a062c00500fe02ac005800123423b341fe800500fe3acc06880f309b615cc06282650d661eb45ef40ab8002005413080df001600140558ecf13ce3a240c88237088a00cc24689c30b7a05444f1801b012e39d2055c0df001605ac000801504c2001401c80e90302112410586b101fa00ac072863d0ece03bc02082ed015603fc2e0863f293a1fc45ca40ff8c8e1d9c0948b130cc6215c47d8047212a555416140ab8ece04a45a98b9b01fe17040e4842701562fda07fc7670252001401c8001162610cc42b8333008e07c4a4e830481d3037c005816b01e603a475480ed8de63c22074c0050016037c0b580f3000200540748033088a474c24689c30b7a17d465f845f086e033c3f680390ece03b42228033013203ae4f2855f2c0241040758fde81e7003476640ef80563d343c985ad192503b63c985ad18c903a607e802b01ca11f45f240e580823a8206fc00500fe46840058001002a01047598eb919c63a82068cf451d9503162c481c681871acc20487ad0b420dba005c001002a001400593930005002e002915901860104062800b01f90316002847d0002005475c803907d201fc0628eb701d23ad2062c13d07fa11bc24784f91cd203942cf8979096612b44398a132b8e1ddc6b380ed20ae410400b96010bee07a2061c00522b203cc07e80410017000400a8eb901863ada000c0050016000402580c501fa03440208c6b1f2d0346062800b0829000600080df0082034206fc0c5001603fc07e80411f9a3aec34290748003000402080de8003002c02080050002456407740df8c06002c00280010006037a07fc00101e7079c00240ef8006401a06fd00913fa3aea005c041001502b69f083fd251a0c94183830102de4b7a005c47b000a00040059295018a02b402580fd01be086c2cb849d1192220ca568eb71dda3a8206fc4b50cb203cc3c5813f03363a3c2b9967f19e652b46a540ad8016031400280011ba603440f380fd0b2e11ec17691cb015a39aa068c00123d217640028dd3096a031432c80f3252a11bc3c58257027e0b8c0cd85390b62231caac873109f613e449283ed1b3213342d58d9106023654390807f02de0b4a005c0c5270a230c436800a818b001496a8000800711bc885911f085a32fa000c001000604dc0018001008204c4759400989de10aa000c0010082000c2c4947d1d750006000800317260104461886d05da4f8c6858ea080030024000402982c21692004c34b02e211ec2c4849911824164464890d118621b423d864904ea037c43f869100f208ac39e800900524c6c1d94001818a000c07e847b0002000c07e804102263a8205fc0bf1021031600180fd08f60004020950d02a22304735905902823ad4282951110fd029e523805c810306240118e14808f0f441fa84050d2d01161fc9606801709d4098954f1d71000e04080470006002c0224081800a000c00580870171002e00180810016029c0988f6a814f002c0408047026240bc2c2947c8017020402380050006002c0778445006602647658e831da23b3c0a683bd08e24b043248275046e21fc7528839173224344668ed28103011c0018081014e370c9748f72814f04c40404001a6764c9c46080010a8d027e04f90ca81030014023847d0006002c0778445006602640408ed91d163b8c9698471094e10942e8898527b635f43408e7702520cfc7564081808e000cb20847d0102065c7424081808e0014001800b010202e4002844525a64a54b2080330b4e12c4a8681511182050473888dd18c20da415e820900c5020676b81412b11011e001804701023dac2348ed08103011c001800b058e122c00280ef088a00cc04c847d1d163b8c1de81e51e1235f473b4047808e04c400284450066122c21d84c51386000c00580ef01320204767404788f6011c0628005088a00cc245843b098a270c001800b01de0264068947501fe0ef49698471143a079421281790c5a4c040908063014e265207fc589004248ac46e8f7c81a3001494a8589004248ac03a8f7c818b03440234081a52a11c450e842502f2427413a89f0808f000c0b5848b08f600144e185dd09322324486864927d5000e00284450066000c03f91268017020432c80450102002c023902f1da23dac519907b118600048cd404781020314010825312fe011a062c00b01023b2c08f8e828017020423e800b018a043c23e894b018902869c3882d211615bc41282530c8e02849ca91e50cc609cc07f40c5ac823b6474584ef05ae1262005d685018a1964a7c800a818b020423e933b11922434461886d02ea23542c880c50476001401984451f961704212845908be270c148843a818b164432c8005006611141058063224208b40cc85c12cc6087ca77913b2bf20994ac585dd0189066601984452435020604081991ed6165c1a68ed083330b1c0cc405980b2270a0ccc081000a3a2c019848b138616f40a888dd1ced0206b42847b0c86001424589c30bba05aca269203119101160028087057e1afc04087c10089043e0878f7282d716242cb8e828217123420785f10216229a07cc40f0dc6) (q (ReplayFast.packedGroup 6 0x12d4942928d015a083c0c88201042102b632182532645017e23784b501a20a2410a80ff02764a14946915b082e14cc0e4816b00be168c06f40498a16009c939828b00a2142c013804901a204dc96a83dd06c9012623784b509121a0c9428049059a02b40e485c301bd02b605681e680934a3425a846f250a122434182ef039205ac024821485df12d42379285027647a496a8b5701ce01fc0f38491216e535cb1494052c0a0ff436585730d7a0b9496f85db028616dc18b846d194613b40728b4903ad0bb60f986d0858b1a0c0d680870a7e0b141b240ad80fe0b1405642e984aa01ca173c14d02f1090e63d80ec83eb1224173826f03ea090c29f9319028a058a173c0ed20ca056213fc27f291101e603c81ec85c3007c9e942dd84ea420465342bf903a07aca354043803e010a15dc4ff02d901e615d8079016e0b643388d7880f30aec16e82bf04560094244827500f220cc4368ca71a1609a4a92806885bb0aec8ac82be85b3050c0a28ee904490b5e0348225028a0cd46bf807a85a7046c53142d18c921844a4742c790de08aa162c0b900050afe05582bf25aa31ec07942c194ea4df4a4442bf891208ac01282bd803e473491b406780ce522215dc1ed004f009c1134057891209d48408d0a8003000402b42b980020d42114c00104510ade00087e4856b0004a8c411b8002046a154c00111d10a9e0008adc854300047c4429f8002349a14ec0011a450a6e0008dba85330004661429780023312149c0011b650a460009024851f0004810428d800236aa144c00119910a160008d28850300046da427d80023682034c00100d109e60008cf684ef0004763426980023b12131c0011b4d092e0008da2847f00046cf423d8002366a118c0011b0908be0008f60845b00046d7422b8002377a113c0011d0108960008e6c8447000476442218002370210fc0011b79086e0008da88433000469c42178002407a10ac0011c8d08460008ff2841f000480c420d8002409a103c0011ebd08160008fa083f300047d141f180023e6a0f7c0011a9d07b60008ebe83d3000480841e58002403a0f1c0012029077e000900c83b7000476041d7800240720e9c0011eb507260008e42838f000480d41b9800239220dac001202506c60009028835f00047ce41ad80023cca0d1c0011e39066e0008f62832f00047ac419180023c7a0c1c0011e4105e60008f1a82eb000478c416f80023c8a0b5c0011be9058e0008f0e82b3000477b415180023e7a0a0c0011c8904f60009016826f00047ae411f8002408a089c0011b59043e0008ff4821b00047f740ff800238ca07ec0011fe103ce0008eb081df00047f640ed80023e32074c0011b1103960008ff681c7000472040df8002392a068c0011c0d033e0008e18818b000466340b780023a4a055c0011d85029e0008cfa804f000401391c11d8200049468e6d0402478c758402780023afc0008e810002009c749804b10de377a013c00109123b0c0138ddf004a4734847402780fe009a02fc4890afe017a013c00123823b0425a813b19ee33ec013922d00aa3b241128068804f00048e08ec123d211bc34190b3004e029c35e80aa814f000494691e9096a04ec20485a327ee316c0de939f00d20d141738af8804f00048f490b323823b042378683004e029c055cec9023635ec4e540a7a51a47041d78260804f12d435e85a3004d026609d809880871c840fd85c7008638bc309409987e623ca045c1432c550206069800c80cf58e4685405f89ee0562024c4f702a60432020c27d08a61342005c28b00a200e2000c049000100162378c2c80030014005804b01fa165c02f8001002a010475c8c671f29017e024808100ce000400a808b01320ae402f40998116002c0408067008211f436b8f8e8117019c2cb808b0102010423e8001002a026424c88c322ee4ea4451820e8133022c040804108fa002c24b88c31146288477a408b80ce165c040847d0016126446191771752029a040c04900ce165c020800b148e3a42033c0050016012c07e804980020014005804b010e027201cc07f07fa4b7c09c80e702c60344442400ba8e2002a015c6b307fa0b5410a802b0efa427a006c1452b51002e0008015001600140068ecf007200cc24689c300923a240a886311ce9012601c91a3000900e60008015001a0642015c0c307fa0b542d080b6801b002c0028001001a0fa40558039030200ac07e816b0d62082c2248603002a00ec23e804119da33c4323823b1ac23af41ff80811cd6019c04c808b0022004c011884304ca0b2402480c50b4e3ad43f48b17161a2c9c2608312818b112410586b10c7a05ec060c7ad0d62082cafc89e514b611749e08a1b0a560e641c3408b8302112410586b10c7a018c060964d0eda0cfc07196010116159a060c4490416018c358863d091e05ec3d68389013e1db4b00409f891e112410586b10c7a279452d892308ba16f49e0809f08d50266224820b0d6218f40698063261a00bc099939d015e5804045cdc91a79020623e800509ea047496781450ea20202006c0050156002c045816b0072000400a80c1088a00cc246803723a61fb404c89c30bea32fc22f80f30b7a033c00d843709460034743823b08fa191c6b08ee103060ffc2af89db20820c2418283311fbd0036005816b00190306005808b02d6) (ReplayFast.packedGroup 6 0x1124010938701da07c495a882b090600b4093815911b22cfc95980b9035e050c02e817b2c11001e03c8051000e4e1c105844922b2034c37e8063009e1ac431e930d01b6035441688251056422c82c88d904820114077827f16fe4bec0bd8175028659a49ca40458482112410580630046416495b91590dfa013c358863d261a163409380b900d201140af817b02e2105c2418bb920c24bec0a1814b2c120a7c13891db23ca127c0494171aa9e4e541328333058643841ca87bb02c5057e82c810d17724bec0a18186809f008c00981b5021e00849c38483177220944158b3f0306416446c81c7030a02e40998068800f4e1c105844900a2057c358863d27264564301803b105a209441588632116416486d88d9048205c4077827f09064bec0bd800702864e54b04804e82e3090482c815f27261124301803b0b1a049c05c800d031206340348143029a052c0a4818702f658240b1829f053a105c241802d20c209c401091e5101e0c4c27881710395061e08681790c8e105c24192d12c1105c61868092817304942c680b882bf11248ac8013043e06d49c3858d024e20ac86d88d9031200340a1814d0306071c0bd960900d202e61c095512cbd01e604180790171045610280cf00f6054205cc0b9042a52cc0a040b9803a359404591e90b8248dc40d917710be572c10b82391f85022e0f481e500f7572c8bc8c2480f30144009807903f2081406781ef01b246c4ae580ed104a20ac00785f12546416486d81f1146216340938103035e00340c4809b02b2050c6e5859280f3004c03c846f23c6022c05c92f9022a123c03d8021256a05ac0a7c8a3029d01ee24180d9003a25dc03d4115841e46c40e4408b81fe084406c897680f3004c03c81b501c607a40c0811480f3049c0af86b1030201e42418bb91aca08540b586470482364c88990630116072203cc0ff0472009406c810326ce41741e8882904ca01e20afc1270b1a004c15082910372293c06c92bd1056071c83190db066600340c48d41030504568d880ee81730a448d881b880f30afc1644013830e004c0b8863b044d004e0c381cf0d06004c1378171010e090c08a815f00f208fc94a80b9046207d40344231849214fc07780e9046259fa124c1e5051a044cb3f4243850625420fac013024a0924121853f03ea374c077424381fa495c8c3423f81c647a494f82b70426091454e866f1529057e0098171010e0454341815f252a02e411f80fd0156461c093905b06ed08fe29f8fe701e5057e0af822a839f061c0098171010e09bc34181ce823b04740938224847b051417341cf8506245c5424187830e045400981710d06033c04392950172090c0a84187802602dc0098341040904560098171022a0ae2081c0d90b1a452a03dc9b3028605147748190800f4e1c4129059290220ac86d9055105a218c1298021047a08fc0ba8119028a4cf4006807b030e001c2cc83130206073c0e585cb120d09fe077960b03bd09d610892b5032104c607e8bad0345004e098801284af1164232911e812304ac3b390931061004e0488013022b009424482bc812305c41134075823a0242027c333009d004e03c822b0912045494a82690026329c11d88712116212441c87e301e64b048a0814d044a01d40ed4237a63620cc99e41158516014428581710d06004c05380ab0b1a0454238827504fe03cc1de839b017208dc12b8b990eea16b408d80b10cfa0aac610423784ea1924244806905ae08dc59292c1029a076a13fc275291209fc455871d0286051443681db044a342c282960900d1045605582690b8e045465342c18b8e007c0fd8acc82e305c4009415b890e056a04cc07f01310a9634d86ea80b70a2c02d41ff8516317a0e2c4670a19067e9469238821311bc084419585fe0bea05dc129017505a6386833c82c311fc5d8415f8c76033a033cac10321015e4dc819080931d740ff85c729ea327a01cc5d9097226c2014c75d004f2beca7a8afc8027004c0988226802f04e41fe807f007200a426740138262004c02582c7016d004e03c80270092015c033825702720ff41158279014e1224341847104ea5a0405581fb20f203cc00981db02d215d40af8223023635ec0b04013814e09e4b4080ab08e21a0c0d9848b033e088c08d8d7b0b160b442ee81950f0e1dd491392e50dca58b42df8013002e11040e2855318420a945ed4195833e11c412b813907fa54bc1d082e50792489c0ca88590cfd067e238819e82c3169464c406784d201e401380490456009403340a38146031c0db40ad8a3a4b6c28d405780d20124115802500ad019e24482dc809309e4053868301ce01fc03383fd027200e4b1485a502c20122033c04900d201fc073923f252a03cc03380aa80930404024405f8ece1d6c01f404980fe09a402491a101e5012605585c70c86122401682c1086a13745d8811b09ea09440ed8409044a01a42d08392804f142c01391e9009202b48ac929f23c6173c2eb805f059a0ae643781ac80bf0a5c02f40ad809211bc25a850b004e1224056803b003a0adc1768bfd035a4a1494682b9035d02b6024850b004e02b406882c5026d02b623784b509124a14946804b039205ac06782b702a609bc1229318809347a42e0850b004e0a2c028804922b24a7c8f185cf0bae017c16680ad040d0b368f485c108de)))) (q (q (ReplayFast.packedGroup 6 0x160f681e9000a038a020d32f02c500be001828b0082022439791e9005e112c12e89170c4a2aba017c50b0082000c14580890126016c25a91e300c6268403a83e1005e09a40c8814504ce08cc9d5402f851605dc0178afb15ce093439084e112ea0502031c28b0b3a018a02dc0030516022402d85810392083c00281da812711bc25a8135012e228ca9e80b30646540a040c2690322003410a4075841a037c00282228083000c049848f08de01048ac92d5096a0a2c04380751342027c1f08081016204fc208825f03fe2a9a058c28b02ee021c27c95590a6602c40b2855d07820bda040c3e1028a0b640c8824d010102c614581771519027e10680e5167a088a049d2d5096a142c15d80030516021c02d858103b6083c0bc810d049a2eb2040c87b02c501d614580870b3a2b2c031c89d27ee01a451c80012289016e0b3823d0006004c54585ab0f82016c3e0823d02ce2a2c3fd87f510021fac5478a9115122a4c37483d707a62c6a026cb3d01dd012692c8210805f0a2c0bb811b15f5001612682ac80070124002800300c5006e09f83ff0f0655e429b880929a213f43d7839e800b00bc001804d00a20b6425a92d501e6120c016800503b6239c27684f702da0892002d15925aa09a4053848f0082089400282230236006c2cc80d3010212d409f94052c76535c1728d66800b11bc002401b891e11bc27c8041044a4b54079915923d212d405382231af6046c2cc801b09764a3c03a8117054e14cc29c955905c61e243bb96011a86359c2da94d7137e2dd4353407580ea0206034875f07b62c2c49d407589f212d4237813f0a72267c3c48d66808311bc0a740058d662fb4002889d0082225a026c02f0006014411582d901b2013403a82e103b501d6007819f23d211bc04180a7036601d4a0e8081143e2e3408281731ace460403483290e0e0962040d4ff129101d652a89451282041439982d2809b08ac0798483138101060668165099a01043c740278eba1c84013402f805e012600180b6805f000c0f6800304d2000c03a858d002609dc01785a703b60534024871d01e6111401991d3009a12c40f0404d888a132c0668b828093004c13b80450e3a03ca018c45d0cae19544c28428805f000c0098277091e029c2c68051005e02ac2e38049088a270c3f685f5009a088c08d85ad016200c43ae8c9710a63232026c4450066474c26380ea809302ac2e3801304ee163407984170906012402686b30446046c3ae808100d20f6c589893a81031d74449843311f60ccc8f290e109ea0892026c0ab01e600b424185c7002609dc2c680310c8e08ec02680690ece2c4c33188ab11f610c484a85dd01ed0136079802d0906105c1ff804d04ca483491a84ed017101364aa8a5b0592195487e40498156171c00982770b1a01243598223023616b43ae80bb009a116c2818d7b192e43cc646404d8eba123c81f808111f6234c49c865d0fb611540bf9166809300b42418417002609dc2c680310f5a2e3c32087ed15b208dc0268265044a2f0c46e40318156088c08d85ad0092426c648402f8006004c13b8051008a03cc0168483082e029c0bd801304ee1ac4105848f0126191c56c823704ca089404f8d3d14b6248c04b8031005e175c5d980c111f21e541824093802609dc358820b0892163411185ad0eba024a05dc0690f2609441ed8c110566314a040c0b901024bec08e883321c221b41998e7c8173050c0a296090449024e247807918ca1e3437b85d70c7d020695d92fa80eb01d4001826880f3195c25440758006018c001822b000607b40408079000603cc2c680d9090601d4112801f0a0a120c06c848f22d226cc40c814320d6582458786a48103000c022822b13a202aa03cc0030b4e01e40ed822b004a28c441a881d0102423c0f24081946220cc243858109de020c4b392f680f3000c02281db00f2038c38e80fe80f328c441a88ad130603ca031c01304ed003608c80d9003a4354006405d8caa350c25d875480b300748b5404580a2060200dc42f115e233c2744007802601140c1400380f2001c00d8205004201640c8811900ba07a4001821125622dfa02ec1910042004c148850b0b1a4d940238275104a20ac069844504ae00cc3b588d9247e018c3f6820f2a7e0a8c85589e509c216b463140598472374c0f480130522013c10892f9041e1414093850b091e52a48898825028641ac81f940d25c616b2023c14502fa215c0064045828a004c2c68bb902fa043c42b80811fbd006e00380790036011c8f485c1008a4e1a023d4b303c90116123882c8037049c8c68045105a20942b7908b20aa0904023806900b2006c7a981308037095c01989c30bea16f465f845f00360234b0c94b303450166120804f0c8e4e540a3833321c2057a027c25700b1011e2c680a4808b004c14785c7004201140da8dd30006060c95a810e808b4e1c41590db105a422c431882504a6004c2c6812716ba0e043ae876300d201140c18647272a051c19990e1038d0116093905500420514a31818b120e0742003c07900a2004c0038291040a45640f4858d272608448ac81e91772064404b8127005a120c224820b0d620a040109365167e4acc41688251056083c0a1889b20b2436c0bd960920c201a4132824f0176083402395ae800f01e40288013000e07e40f7939322b2) (q (ReplayFast.packedGroup 6 0x22c071401983be121c13e800100fe00cc077802d097e479c45788b311c620ec007817502a613dc66e855100fa15cc1b0879904ca10243598bde801f0004073807f0516014409683f3038206dc2d28143234e01dc03e400580860004145805108de006400786b107d201cc39791e9096a04ec2e086290c32001412995cb12ea20b406989150ade58ec2d181c50a721d4c331844f052a099434d919f063501ce00080ff051207248f4928d0bae173c0b5915b19ba15cc89840198032024c029801b00f604f2029c07b0345006e0399408803311bc000801b003203140e4814101be15fc390824123d212d49468d7b0b8205ac01084f702a6121c323889311f623fc84a88b72a36218445e954f272a153420d8419145e07443ef827109821bd41674019800201fc0198093000201fc39784b503ce04ec07388a900ea02bc05a83fd29ae014c1808019014501d6000807f051601448f484b503ce04ec07388a905c60fcc2e09559016a07ac820861b2c0206dc16d83cf078e0c6c12082b107421d4c0e68664803711bc00086b30b4601d40e4810923d212d409d9131033a05ac00d86ff0bb616d42dc82391a761d3c0a9806909a2031c13082a916f501d65b3800080870004145805103b607b403a82230afe010c00780f319ba4a341124043810208ac0128075000202ac11582230e5e47a425a813b0896010c06980b5015e1c1c008837f0da902060ed8075044600041f4807f006602ac08d80f323ce22c44578813119e24d425394110b82184c0f58b5680eb076c000828b00a2168c03a8081001e03cc10081090449020611580010b46121c055810927da089203bc2651ad901d600085a3014e0262039c7131065018e00086f9216e427c1648fd9037d01863ae90fe80bb1d742c583cc8007483c16583a304c100060098001000608ba02dd5cb105a218c2b78253003e191c82e80910cc60744139818e80b3171c9cb90692ae9013e00e91d503fa0772024d06b11325034233805c808f23640564007805a0582001c0010006065c00a8207044e011c0688007009206b48ea882d0ade089c0d68233002a081c10c8d37167a191c1b2921d0342066a024c007008e00040688003032e089c00a8d3703020d942418417003a00941038239149e191c4168825110e422c82c84ed0091011e02380010006065c1138015040e086469b8007272605ec1b28417090600b40108253270e20b4412908b20b2012697d814323ca203c9ca84f5011a356a023c0010006065c11385a703a615d424384ef008e020c4b380d1002a081c3ff95ca808f00040e98487044e005410380470002000c0cb81d309de121c1138015040e34dc024818106ca105c3ff938680930004001819703a6121c1138015040e01241b2804f0c5a0f7c11c827a809300040018197008300b43238160806712340198445247e10ec0cc83470411000e0008013045e00540208003003a000403b82068083000402080d0808f24f40d64041a2b2001e0018001002a081c3238c6f026d000e11380018002001c00180410026060c0da804903710006000929f000e000c0208013030609dc14781b902323c0a003c0590002000c02084710026060c13b81b5008e001c5dc810f088a442c245930128e50166001804100264b540c18277021e051408c802125f620cc8bb82a100e5012606c858d1089010600180410092004c13b81b91aca06d2024c1f70001010600080031ba601242829295002636dc10f829b04b609dc14781b500821634093810f090600b404b803900424d949598059104a20ac0a1814b0292129c83590db2c1226c421793b100d2174425d84d50bc6177c697818d0e6a0f5405f4059805a120c093858d26ca4acc41288291056050c0a5814920d622ec46c9609085e4ec428f8069097a178c2ef87590eca05a447583ca8093374c0008003008f004c13b81c7036a1c747eb810f094e4b4a020c471176d000e00a800180260004148800305160a0c11a825d010e44e2017d1090635003640c9059227d0016264964d2c750006001800500d20f5c023802f001a000402d826880030014001828b008e022403483d7000200bc006858d0ece097c05c400d80d207b4071812500b10016023802f000600142c680490102000c0178047000a0a2c0448049008204742c6828b00c205140318ccb001a037c14b82890342050415b938280c708ac01280d903e6062440f946a80c30894126816b055a0892024c003005e011c002828b0092049c031822a809304cc12e891717b9011e024802f00060a2c04380610b1a01d41348191008e2ee4069923f042101d60018049005e0a2c0438061013a01062c6828b04ba126c0208aad028a2a0c8488aab016213d42c6804709aa24a2030c1ed03d205d41268bad275203bc41691b511060182024c0030516021c03a806907ae0004059858d025202ec13494a91056436c0c680d3247e012205dc06900020f5c14580870ece02e4145825e81732a9c55687f9156502ce001807500d2000401781ed03d20494038882d1106099c8b0407580060a2c0438097005e04cc03a858d016609a40938a77013a169c108824505be1ff2059c003005e0a2c043813300ea0274145825d093629b409380b1a65e03ca03ac28b03da07a404e804c80c7009406c81f30a2a51aa02dc1030429) (ReplayFast.packedGroup 6 0x209401480250516011400080510d62123c0158079004e008c27a8284805700740b18ac1105220ac40e88d9007e516c3ad81c301c900a600c801d0516011402886b1091e09f40778079277e008e02488990bae00c200fc00d05160114358848f000203cc20b8483003207b401182231372089427a801f004e2064469806114ca290a013c483082e221c32088988047120c20b85a10a1e032c112864703510036145804500020fa411580ff0482120c01691c101c6003406f89b902d61c7c064400d882e143c16a816b0e3e1d4c32384f52636115c4558046800b000c002803b00460214006801d001e00a4013815103ca047c126875d13fd009e0bb804f03e2009c0354029803a009400085a10a1e00a40a881e5034647540908825105220ac82c881d11b2017c0348401027207040de8a7101a6050c01e4029803a0094000804f03e2056456088291056207446c803f00be034ca2f8068801b00ec042801903da0034111811b02ee00a2006c0ab016e00640f68025001a0164034400d8002168405b80ab007602142008139038206f40698143001a45ea011c00f000a000c0008023003a010c015805b03ca047c0d1806582421d742c5869280b700140008003001e01ec011405393720002021c00500060004287800f05aa1d4c029808b0482572c4ba882b11b21d6a011c0ab004607b4111875d0581008e05582d50ea60b02002c001000a008c0258041045600ce59e80fe804700140018001001e008c01980ff01c6105c24189b902d613d402180df1c16516a021c483082e1acc2d08a65019500ce0018001004200ac01980690086016c2c580a480b70394037816e808705d40f1875f04aa0cd454b4033800200cc089800a80670004019800b02721b243698715050a08843c681210eba1c845b9403384fa002a015c0011372000a011c00f000a000c000822b01e607b424189b9044a029c530800b00d1008603f80c300560982007c019000500160018001000a003c0258041010a093400c80e313721c7c10982b7152a1a645354019a3820002007c001000600148e089b90032003c8d1824102d61c7c06480de803347044dc82d523461d4c0a0824101c61c7c3238071105a15bc2e38662801f468c07140058456468c0254003800a000c000820f04d208b41498487003a003c3018019042212fc4c18481040222ac45788b301a603740c888d5119e238c411883b251a45f494c869f075a07a40ea84a709de15d48cb851709ca152c48c86e90f8602f200cc00f000609a410784870a4a0a040c092a301f208140f484ef0aea042ca52400f800a000c10b828704d100160018001041e0854140804b07d200cc10880051ba6064466e857301310016001800100960fa40198211041e479c459883b005a121c14081e92442003c0c840038006001401080190c06010c0118013021a06bc131824b090609348ea8975052a20b441280dd01ae09b4135856f20d60bac9d888ef0439010e01080050006121c021893d081603b2021c487000a000c49e80010083012c06740238002012c0e44021800a000c000848d0096006407c8443081e0c4421c86e3240a170401081af0392077c12691d5105a15bc91781a103ad008618892050b82103c371848d088610e495188a7004612ec2f880f90002012c2438041049a00848ea8295104a099445b82a50d4e1abc3cc93230f4e041a010c0e309de15d401094a08083033c0f884ef0aea572c010c15b1049006600080030096001400c81af027a013c0e44019890e000c0028001009624f408a4005800600040ed80b700963e94115400380320014000828b00a2004c001860303020fa401082630496090408681c9149e120c016801d104a20a414a897520b241ac40e80dd01ae4764521842f27620edc26c81d9111a23c4489805a80430a2c02881810042009400e8bc10082102c0b1404180020904ae5882d104a422c82c869f028655245e7402180020fa41458051030203fc003c021082e13bc24383a8800700640028007027a000c15a81790082048412080010066043420b848300420ee2001c019000e04f4001804180f60722001c007000a086c285800100fe039c09683f30382000c2d240078032001c01280412b962094414906b103a260c4f981fb01f90106002857509de0064003806500d2009400e8bc100a6000409783fd090e142c14580510082169404b90e50482572c14a882504ca416434f814323c206ec28393e502210106359848d000a15d42778019000e0194034848700020a2c0288097067e439412095cb052a209413290590d361a7c0a191e108ce141c350806d0bea010a003c0050aea13bc24380190a160004039804100fe001c2d280e72c5201a43c987670dde28ec7054041808203fa003c0750c8e01dc0a9800702c501de323857509de121c5a481630042064a03ac0010aea13bc073812d240e050c0018b4901d1000e073812d240e1acc204815d012e039c03f828b00a2469c0014073800200cc0a08241090e01cc04a816a80e715d427780650532031424380f10b8e0282019c07f006500660028001051601440ed801903020fa407988b504550066055801913a208aa021c98501c20eb200cc00503b6000403f8033008203ca002c04300020a2c028800503be00640c083e901de102c07140198032))) (q (ReplayFast.packedGroup 5 0x4e4003800b038e26e40c1812115822094414882b20d6207446c945b0362168403d828f0d760034007810f090621a45b184d923f5003e35d81b30916432c212842708b612e44c294b5024617bc0ca8202801b1dc40d2400b800204e41a5801d004a000c009829b1b6e121c5e084ef0306572c05088250b82416421281570d3d001e000813907fa004c0018277003a001c0e389b90306048456088291056207446c91fb28b6034c0d885a1037601ec1298143051e444c00540078026000c13b807b000e0a3c005c443021d002600980030372000404991c10306006c0e3400580060004009829104ee012c00281b504a604048d1828f021e171c241802d001201a43b3812b255620b4412882b0ade41ac46c866308aa02b2004c00101ce012c03f80030026087c00583fd2c52071c96f857300110016000804b000604041774003802a000c000800504d2003400781e90032012c0428215004a00744dc819109ea04845608825105220ac835881d11b200441088483085e290c931803e80232b0441588d9024213d42928281091e110c45385f1254600dc04d820d0b16023ca15851900d21d4c2538139002248143da8a150c4635ca00cc005001e07a40068525050209a4001848f00021ac41f48181042a084400e8079004626e44128066801b001413480030002085c006804b040a08540fe8025003a27cc40d9177001e07a45608056801b001410b828104d2000c000800f03d2003410a8021041a26e40c8800b00d2023c46d90e72555003600089b914060642002c00300020014006804b010a009c00c801f003a00a4029802b005e09348ea882d104a20a4415856f20d6207446c80310066516c04f403382c605bc2418a4300b900c68ea882b11b220a440e882520d6007401280010d5e00c40b1812100be5844034403180021684065402f891e01440f7815901da00bc56086af104a01e4011402b809a07c2014c0270006001400680010096021400c801f003a110c2f88037137200a40158ad1005f0564032806a80572b440f840298d5e1eb4017920a803f0004025804101c600cc14b82890886103c2f892a3006e131c04d80df0eba162c4dc80fb02d61c7c03481ab003d009e000800d009608ac05b8025004e03cc2419216804f000c0028001001a012c042822b003207b405b8279014e4a8c221840f0be200dc04d82230eba162c4dc8225004e01a4114879307b2578453e4027898e09e405381ab003e44f401388fa802300440d38034804f425482c8267237203d458e401f8272123c5388a7714fa155c2ac86a714fe513c1ba87cb078a29ea006c0050006003400f80532b96) (q (ReplayFast.packedGroup 3 0xa3c2ea8c350d6e10a408784a70962120c217922712ea443426c9676801b004c001800504ee087c12d800903725a04143828e801700e48e084b523d204ec02a81548013004c001825b043e0014000804b00fe09dc238929523460c9408781b5002e105c241802d00d204ac95588251056416483588d923ce071c4dc818309ea023c44380ad036219043a986b90b42102440680630ced001e2a281f8800b0014001801304ee001c009800303720abc0fc40078026000c13b8005037200740128291000200240da800700d204ac17488291056207446c805f030626e405481c6800f004c0018277003a096c10f800107fa) (ReplayFast.packedGroup 1 0x98003001206e400380050006004c01c8471001206e4012825b043e000413b800b036a0034034812b049e4aac4128829105641ac40e88d9184a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37793 : (runProg 6 (evenMask 217) (s37793,get4 s37793 0) p37793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4611 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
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
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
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
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h56 h70 h71 h74 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3310,Z7788,(R u1 Z3 1)⟩,⟨Z1021,Z4446,Z1021,Z1021⟩,⟨Z1648,Z5462,Z1648,Z1648⟩,⟨Z2646,Z6778,Z2646,Z2646⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z3564,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R Z1196 u85 85),(R Z4768 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5813 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2805,(R (R Z6938 u70 70) u104 104),Z2805,Z2805⟩⟩,⟨⟨Z637,Z3814,Z637,Z637⟩,⟨(R u91 Z1389 91),(R Z4902 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),(R Z6081 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2978 121),Z7341,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z790,Z4094,Z790,Z790⟩,⟨Z1532,(R Z5248 u36 36),Z1532,Z1532⟩,⟨(R u44 Z2442 44),Z6526,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3199,Z7637,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3357,(R Z7813 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u21 Z1057 21),Z4550,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5569,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2682,Z6826,Z2682,Z2682⟩⟩,⟨⟨(R u74 Z486 74),Z3615,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1232,(R Z4799 u8 8),Z1232,Z1232⟩,⟨(R u121 Z2093 121),(R Z5863 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2855,(R Z6983 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z680,Z3866,Z680,Z680⟩,⟨(R u91 Z1422 91),Z5021,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,Z6250,Z2356,Z2356⟩,⟨(R u44 Z3069 44),(R Z7375 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z813,Z4182,Z813,Z813⟩,⟨Z1550,Z5334,Z1550,Z1550⟩,⟨Z2471,(R Z6608 u104 104),Z2471,Z2471⟩,⟨Z3232,(R Z7664 u104 104),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3433,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1105 21),(R Z4678 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1817 u97 97),(R Z5689 u56 56),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2700,(R Z6857 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z541 91),Z3689,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1248,(R Z4827 u8 8),Z1248,Z1248⟩,⟨(R u44 Z2177 44),Z5994,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R Z2909 u104 104),(R (R Z7011 u70 70) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z721 u70 70),Z3903,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1494 u85 85),Z5077,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2389,Z6450,Z2389,Z2389⟩,⟨(R u121 Z3136 121),(R Z7436 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z829,Z4246,Z829,Z829⟩,⟨(R u91 Z1585 91),(R Z5363 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,(R Z6628 u104 104),Z2541,Z2541⟩,⟨Z3264,Z7686,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3491,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R Z4747 u8 8) u56 56),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1895 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6879,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z592 74),Z3753,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1330 u10 10),(R (R Z4863 u8 8) u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2239 44),(R Z6053 u70 70),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2943 121),(R Z7033 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z757,(R Z4014 u8 8),Z757,Z757⟩,⟨Z1511,(R Z5144 u56 56),Z1511,Z1511⟩,⟨Z2424,Z6486,Z2424,Z2424⟩,⟨Z3174,(R Z7466 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z971 91),Z4326,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1626,(R Z5408 u56 56),Z1626,Z1626⟩,⟨Z2600,(R Z6725 u70 70),Z2600,Z2600⟩,⟨Z3293,Z7721,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3314,Z7794,(R u1 Z11 1)⟩,⟨Z1033,Z4486,Z1033,Z1033⟩,⟨Z1652,Z5478,Z1652,Z1652⟩,⟨Z2656,Z6787,Z2656,Z2656⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3575,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4773 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5828 u56 56),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2821,(R Z6943 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R Z643 u5 5),Z3821,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1393 91),Z4939,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R Z6085 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),Z7347,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4122,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1536,Z5295,Z1536,Z1536⟩,⟨(R u44 Z2446 44),(R Z6572 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3203,Z7641,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3375,(R Z7817 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R Z4578 u36 36),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z5594 u56 56),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2687,(R Z6831 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R u74 Z501 74),Z3642,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1236,(R (R Z4803 u8 8) u36 36),Z1236,Z1236⟩,⟨(R u44 Z2118 44),(R Z5879 u70 70),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2886,(R Z6988 u70 70),Z2886,Z2886⟩⟩,⟨⟨Z687,Z3875,Z687,Z687⟩,⟨(R u91 Z1426 91),(R Z5032 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2368,(R Z6264 u104 104),Z2368,Z2368⟩,⟨Z3096,Z7385,Z3096,Z3096⟩⟩,⟨⟨Z817,Z4202,Z817,Z817⟩,⟨(R u27 Z1554 27),Z5339,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2485 u104 104),(R Z6612 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3239,Z7674,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z172,Z3446,Z172,Z172⟩,⟨Z1109,(R Z4710 u56 56),Z1109,Z1109⟩,⟨(R u98 Z1860 98),(R Z5709 u36 36),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6861 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3694,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1252,(R Z4838 u8 8),Z1252,Z1252⟩,⟨(R Z2217 u108 108),(R Z6000 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2930 121),(R (R Z7015 u70 70) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u7 Z729 7),(R Z3982 u8 8),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R Z1499 u85 85),Z5090,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z6459,Z2401,Z2401⟩,⟨(R u121 Z3143 121),Z7442,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u18 Z898 18),Z4266,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u91 Z1592 91),Z5371,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u18 Z2556 18),Z6666,(R u18 Z2556 18),(R u18 Z2556 18)⟩,⟨Z3270,Z7700,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z264,Z3510,Z264,Z264⟩,⟨(R u21 Z1152 21),(R Z4751 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1902 101),(R (R Z5775 u36 36) u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2784,(R Z6921 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z603 74),Z3763,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1363 27),(R (R Z4879 u8 8) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6058 u70 70),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z773,(R Z4026 u8 8),Z773,Z773⟩,⟨Z1515,(R Z5168 u56 56),Z1515,Z1515⟩,⟨Z2430,Z6492,Z2430,Z2430⟩,⟨Z3180,Z7476,Z3180,Z3180⟩⟩,⟨⟨Z985,(R Z4354 u56 56),Z985,Z985⟩,⟨Z1630,Z5417,Z1630,Z1630⟩,⟨Z2619,(R Z6729 u70 70),Z2619,Z2619⟩,⟨Z3297,Z7728,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R Z7805 u104 104),(R u65 Z25 65)⟩,⟨(R Z1037 u82 82),Z4502,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1656,Z5492,Z1656,Z1656⟩,⟨(R (R Z2672 u36 36) u56 56),Z6791,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3591,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1206,(R Z4782 u8 8),Z1206,Z1206⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5847 u56 56),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R Z2830 u56 56),(R Z6973 u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z668,Z3830,Z668,Z668⟩,⟨(R u27 Z1398 27),(R Z4962 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2341,(R Z6089 u70 70),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7364,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z805,Z4146,Z805,Z805⟩,⟨Z1541,Z5316,Z1541,Z1541⟩,⟨Z2450,Z6584,Z2450,Z2450⟩,⟨Z3207,Z7655,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,Z7836,(R u65 Z117 65)⟩,⟨(R u21 Z1097 21),Z4626,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1788 u36 36),Z5606,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2692,Z6837,Z2692,Z2692⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3649,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1240,(R Z4810 u8 8),Z1240,Z1240⟩,⟨(R u98 (R u74 Z2152 74) 98),(R Z5955 u70 70),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,⟨Z2892,(R (R Z7001 u70 70) u104 104),Z2892,Z2892⟩⟩,⟨⟨Z701,Z3881,Z701,Z701⟩,⟨(R u91 Z1430 91),(R Z5043 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,Z6302,Z2376,Z2376⟩,⟨(R Z3102 u108 108),Z7425,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z821,(R Z4214 u36 36),Z821,Z821⟩,⟨(R u27 Z1564 27),Z5349,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2499 57),(R Z6618 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3247,Z7678,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z176,Z3465,Z176,Z176⟩,⟨(R u18 Z1113 18),Z4726,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u37 Z1882 37),(R Z5734 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2732 101),Z6871,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3729,Z560,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4847 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2224 44),Z6022,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2934 121),(R Z7025 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u7 Z738 7),(R Z3994 u8 8),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1503,(R Z5098 u56 56),Z1503,Z1503⟩,⟨Z2408,Z6469,Z2408,Z2408⟩,⟨Z3155,Z7457,Z3155,Z3155⟩⟩,⟨⟨(R u18 (R Z908 u17 17) 18),Z4290,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨Z1606,(R Z5377 u36 36),Z1606,Z1606⟩,⟨(R u98 Z2573 98),Z6694,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3277,(R Z7707 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3522,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4757 u8 8),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z5783 u36 36) u56 56),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2794,(R Z6927 u70 70),Z2794,Z2794⟩⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,⟨(R u91 Z1380 91),(R Z4887 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),(R Z6067 u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2952 57),Z7304,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z777,(R Z4038 u8 8),Z777,Z777⟩,⟨Z1519,(R Z5189 u56 56),Z1519,Z1519⟩,⟨Z2434,(R Z6503 u104 104),Z2434,Z2434⟩,⟨Z3188,Z7480,Z3188,Z3188⟩⟩,⟨⟨(R u18 Z1000 18),(R Z4382 u36 36),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1635,(R Z5433 u36 36),Z1635,Z1635⟩,⟨Z2626,Z6768,Z2626,Z2626⟩,⟨Z3302,(R Z7772 u104 104),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3351,(R Z7809 u104 104),(R u65 Z31 65)⟩,⟨(R Z1041 u82 82),(R Z4538 u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5505 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2676,(R Z6821 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3602,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4789 u8 8) u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5851,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2841,(R Z6978 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z673,Z3858,Z673,Z673⟩,⟨(R u27 Z1402 27),(R Z5013 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2351 u38 38),(R Z6094 u70 70),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7371 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z809,Z4162,Z809,Z809⟩,⟨Z1546,Z5324,Z1546,Z1546⟩,⟨(R u44 Z2454 44),Z6600,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3211,Z7659,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3388,Z7841,(R Z139 u71 71)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4666,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R Z1812 u97 97),Z5656,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2696,Z6852,Z2696,Z2696⟩⟩,⟨⟨(R u27 Z518 27),Z3665,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1244,(R Z4819 u8 8),Z1244,Z1244⟩,⟨(R u98 (R u74 Z2163 74) 98),Z5972,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,⟨Z2900,(R Z7006 u70 70),Z2900,Z2900⟩⟩,⟨⟨(R u74 Z709 74),Z3887,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u21 Z1467 21),(R Z5063 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2380,(R Z6320 u104 104),Z2380,Z2380⟩,⟨(R u57 Z3110 57),Z7431,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z825,Z4230,Z825,Z825⟩,⟨(R u27 Z1571 27),Z5356,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2523 121),(R Z6622 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3259,Z7682,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z186,Z3471,Z186,Z186⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z4736 u8 8),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1889 101),(R Z5749 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,Z6875,Z2753,Z2753⟩⟩,⟨⟨(R u44 Z583 44),Z3746,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4857 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2230 44),(R Z6041 u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2939 121),(R Z7029 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z747,(R Z4006 u8 8),Z747,Z747⟩,⟨Z1507,Z5116,Z1507,Z1507⟩,⟨Z2415,Z6474,Z2415,Z2415⟩,⟨Z3168,(R Z7462 u104 104),Z3168,Z3168⟩⟩,⟨⟨(R u27 Z954 27),Z4307,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1621,(R Z5399 u56 56),Z1621,Z1621⟩,⟨(R u98 Z2584 98),(R Z6719 u70 70),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨(R Z3289 u56 56),(R Z7711 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3546,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u7 Z1168 7),(R (R Z4764 u8 8) u56 56),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u37 Z1960 37),(R Z5792 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2801,(R Z6931 u70 70),Z2801,Z2801⟩⟩,⟨⟨Z628,Z3799,Z628,Z628⟩,⟨(R u91 Z1384 91),(R Z4895 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),(R (R Z6071 u70 70) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2974 121),Z7337,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z783,Z4054,Z783,Z783⟩,⟨Z1528,Z5206,Z1528,Z1528⟩,⟨Z2438,Z6513,Z2438,Z2438⟩,⟨Z3195,Z7485,Z3195,Z3195⟩⟩,⟨⟨(R u18 Z1004 18),(R Z4407 u56 56),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨Z1643,Z5443,Z1643,Z1643⟩,⟨Z2639,Z6774,Z2639,Z2639⟩,⟨Z3306,Z7782,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3311,Z7789,(R u1 Z5 1)⟩,⟨Z1022,(R Z4455 u56 56),Z1022,Z1022⟩,⟨Z1649,(R Z5466 u36 36),Z1649,Z1649⟩,⟨Z2647,Z6781,Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),Z3566,(R (R (R Z401 u70 70) u71 71) u104 104),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4769 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5819 u56 56),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2806,(R Z6940 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R Z639 u5 5),Z3816,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1390 91),Z4906,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R Z6082 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2979 121),Z7342,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z793,Z4098,Z793,Z793⟩,⟨Z1533,(R Z5270 u36 36),Z1533,Z1533⟩,⟨Z2443,(R Z6569 u104 104),Z2443,Z2443⟩,⟨Z3200,Z7638,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R Z7814 u104 104),Z88⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z4566 u36 36),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z5582 u56 56),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2684,Z6827,Z2684,Z2684⟩⟩,⟨⟨(R u74 Z488 74),Z3616,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1233,(R Z4800 u8 8),Z1233,Z1233⟩,⟨(R u121 Z2106 121),(R Z5869 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2856,(R (R Z6984 u70 70) u104 104),Z2856,Z2856⟩⟩,⟨⟨Z681,Z3868,Z681,Z681⟩,⟨(R u91 Z1423 91),Z5022,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2358,(R Z6261 u104 104),Z2358,Z2358⟩,⟨(R u44 Z3072 44),(R Z7376 u104 104),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z814,Z4186,Z814,Z814⟩,⟨Z1551,Z5335,Z1551,Z1551⟩,⟨Z2477,(R Z6609 u104 104),Z2477,Z2477⟩,⟨Z3233,(R Z7665 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3434,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u18 Z1106 18),Z4682,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u98 Z1847 98),Z5690,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u37 Z2703 37),(R Z6858 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3690,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1249,(R (R Z4828 u8 8) u36 36),Z1249,Z1249⟩,⟨(R u44 Z2179 44),(R Z5997 u104 104),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z2910 u104 104),(R (R Z7012 u70 70) u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z724,Z3963,Z724,Z724⟩,⟨(R Z1495 u85 85),Z5085,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2390,Z6452,Z2390,Z2390⟩,⟨(R u121 Z3137 121),Z7438,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4250,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u91 Z1586 91),Z5364,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u18 Z2545 18),Z6654,(R u18 Z2545 18),(R u18 Z2545 18)⟩,⟨Z3265,Z7687,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3495,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1147 u70 70) u82 82),(R Z4748 u8 8),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u101 Z1896 101),(R Z5771 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2778 u38 38),Z6881,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z593 74),Z3754,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u74 Z1345 74),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2242 44),(R Z6054 u70 70),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2944 121),(R Z7034 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z760,(R Z4018 u8 8),Z760,Z760⟩,⟨Z1512,(R Z5150 u36 36),Z1512,Z1512⟩,⟨Z2427,Z6489,Z2427,Z2427⟩,⟨Z3175,(R Z7467 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u91 Z977 91),(R Z4330 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1627,(R Z5412 u56 56),Z1627,Z1627⟩,⟨Z2604,(R Z6726 u70 70),Z2604,Z2604⟩,⟨Z3294,Z7723,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3315,Z7795,(R u1 Z16 1)⟩,⟨Z1034,Z4490,Z1034,Z1034⟩,⟨Z1653,(R Z5484 u56 56),Z1653,Z1653⟩,⟨Z2662,Z6788,Z2662,Z2662⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z3577,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1201,(R Z4777 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1995 101),(R Z5832 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2824,(R Z6944 u70 70),Z2824,Z2824⟩⟩,⟨⟨(R Z644 u5 5),Z3823,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1394,Z4940,Z1394,Z1394⟩,⟨Z2329,(R Z6086 u70 70),Z2329,Z2329⟩,⟨Z2999,Z7348,Z2999,Z2999⟩⟩,⟨⟨(R Z801 u8 8),Z4123,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1537,Z5313,Z1537,Z1537⟩,⟨(R u44 Z2447 44),Z6577,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3204,Z7642,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3376,Z7833,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z4582 u36 36),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1765,Z5596,Z1765,Z1765⟩,⟨Z2688,Z6833,Z2688,Z2688⟩⟩,⟨⟨(R u74 Z504 74),Z3644,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1237,(R Z4805 u8 8),Z1237,Z1237⟩,⟨(R u44 Z2129 44),(R Z5922 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2887,(R Z6989 u70 70),Z2887,Z2887⟩⟩,⟨⟨Z691,Z3876,Z691,Z691⟩,⟨(R u91 Z1427 91),Z5033,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2369,Z6270,Z2369,Z2369⟩,⟨(R Z3099 u108 108),Z7387,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z818,Z4206,Z818,Z818⟩,⟨(R u27 Z1558 27),Z5340,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6614 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3240,Z7675,Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z173,Z3447,Z173,Z173⟩,⟨Z1110,(R Z4711 u56 56),Z1110,Z1110⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5710 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6862 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3696,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1253,(R Z4842 u8 8),Z1253,Z1253⟩,⟨(R Z2219 u108 108),Z6006,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2931 121),(R Z7022 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u7 Z732 7),(R Z3983 u8 8),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1500,Z5091,Z1500,Z1500⟩,⟨Z2403,Z6460,Z2403,Z2403⟩,⟨(R u121 Z3144 121),(R Z7453 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u18 (R Z904 u17 17) 18),Z4271,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u91 Z1596 91),Z5372,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u18 Z2559 18),Z6674,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3271,Z7702,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3517,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u7 Z1154 7),(R Z4752 u8 8),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z1903 101),(R Z5776 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2788,(R Z6923 u70 70),Z2788,Z2788⟩⟩,⟨⟨(R u74 Z605 74),Z3767,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1377 27),(R Z4880 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6060 u70 70),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2949 57),Z7296,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4030 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1516,(R Z5174 u56 56),Z1516,Z1516⟩,⟨Z2431,Z6497,Z2431,Z2431⟩,⟨Z3181,Z7477,Z3181,Z3181⟩⟩,⟨⟨Z989,(R Z4355 u56 56),Z989,Z989⟩,⟨Z1631,Z5428,Z1631,Z1631⟩,⟨Z2620,(R Z6730 u70 70),Z2620,Z2620⟩,⟨Z3298,Z7730,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,(R Z7806 u104 104),(R u65 Z26 65)⟩,⟨(R Z1038 u82 82),Z4506,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1657,(R Z5495 u56 56),Z1657,Z1657⟩,⟨(R (R Z2673 u36 36) u56 56),Z6792,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R Z429 u10 10),Z3593,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1212,(R Z4783 u8 8),Z1212,Z1212⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5848 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2834,(R (R Z6974 u70 70) u104 104),Z2834,Z2834⟩⟩,⟨⟨Z669,Z3835,Z669,Z669⟩,⟨(R u27 Z1399 27),Z4963,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,(R Z6090 u70 70),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7365,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z806,Z4147,Z806,Z806⟩,⟨Z1542,(R Z5317 u36 36),Z1542,Z1542⟩,⟨Z2451,Z6586,Z2451,Z2451⟩,⟨Z3208,Z7656,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,Z7838,(R u65 Z118 65)⟩,⟨(R u21 Z1098 21),Z4650,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1791,(R Z5634 u56 56),Z1791,Z1791⟩,⟨Z2693,(R Z6848 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3651,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1241,(R Z4811 u8 8),Z1241,Z1241⟩,⟨(R u98 Z2160 98),(R Z5956 u70 70),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2894,(R Z7003 u70 70),Z2894,Z2894⟩⟩,⟨⟨(R u74 Z703 74),Z3882,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1447,(R Z5051 u56 56),Z1447,Z1447⟩,⟨Z2377,Z6304,Z2377,Z2377⟩,⟨(R Z3103 u108 108),(R Z7426 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z822,Z4218,Z822,Z822⟩,⟨(R u27 Z1565 27),Z5350,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2511 u17 17),(R Z6619 u104 104),(R Z2511 u17 17),(R Z2511 u17 17)⟩,⟨Z3251,Z7679,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z177,Z3467,Z177,Z177⟩,⟨(R u18 Z1114 18),Z4730,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u37 Z1883 37),Z5736,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2734 101),Z6872,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3742,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4852 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2226 44),Z6024,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2935 121),(R Z7026 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u7 Z739 7),(R Z3995 u8 8),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1504,Z5100,Z1504,Z1504⟩,⟨Z2409,Z6470,Z2409,Z2409⟩,⟨Z3158,Z7458,Z3158,Z3158⟩⟩,⟨⟨Z936,(R Z4298 u56 56),Z936,Z936⟩,⟨Z1614,(R (R Z5378 u36 36) u56 56),Z1614,Z1614⟩,⟨Z2578,Z6706,Z2578,Z2578⟩,⟨Z3280,(R Z7708 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3524,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R (R Z4758 u8 8) u36 36),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u101 Z1939 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2795,(R Z6928 u70 70),Z2795,Z2795⟩⟩,⟨⟨Z619,Z3793,Z619,Z619⟩,⟨(R u91 Z1381 91),(R Z4888 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),(R Z6068 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2953 57),Z7332,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z778,(R Z4042 u8 8),Z778,Z778⟩,⟨Z1524,Z5190,Z1524,Z1524⟩,⟨Z2435,(R Z6504 u104 104),Z2435,Z2435⟩,⟨Z3192,Z7481,Z3192,Z3192⟩⟩,⟨⟨(R u18 Z1001 18),Z4394,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1640,Z5436,Z1640,Z1640⟩,⟨Z2630,Z6770,Z2630,Z2630⟩,⟨Z3303,(R Z7773 u104 104),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3352,(R Z7810 u104 104),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u21 Z1044 21),(R Z4539 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5547 u36 36) u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2677,Z6823,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z443 65),Z3603,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4791 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5853 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2849,(R Z6979 u70 70),Z2849,Z2849⟩⟩,⟨⟨Z674,Z3859,Z674,Z674⟩,⟨(R u27 Z1403 27),(R Z5014 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),(R Z6095 u70 70),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7372 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z810,Z4166,Z810,Z810⟩,⟨Z1547,Z5325,Z1547,Z1547⟩,⟨Z2455,(R Z6605 u104 104),Z2455,Z2455⟩,⟨Z3214,(R Z7661 u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z141,Z3390,Z7846,Z141⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4667,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R Z1813 u97 97),(R Z5659 u56 56),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2697,Z6853,Z2697,Z2697⟩⟩,⟨⟨(R u27 Z520 27),Z3666,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1245,(R Z4820 u8 8),Z1245,Z1245⟩,⟨Z2170,Z5982,Z2170,Z2170⟩,⟨Z2903,(R Z7007 u70 70),Z2903,Z2903⟩⟩,⟨⟨(R u74 Z710 74),Z3888,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1470,Z5073,Z1470,Z1470⟩,⟨Z2381,Z6328,Z2381,Z2381⟩,⟨(R u57 Z3112 57),Z7432,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z826,(R Z4238 u56 56),Z826,Z826⟩,⟨(R u27 Z1572 27),Z5360,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),(R Z6623 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,Z7683,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z187,Z3472,Z187,Z187⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4740 u8 8),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1891 101),(R Z5761 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2762,Z6876,Z2762,Z2762⟩⟩,⟨⟨(R u44 Z584 44),Z3749,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1307,(R Z4858 u8 8),Z1307,Z1307⟩,⟨(R u44 Z2233 44),(R Z6042 u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2940 121),(R Z7030 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z751,(R Z4007 u8 8),Z751,Z751⟩,⟨Z1508,(R Z5123 u56 56),Z1508,Z1508⟩,⟨Z2416,Z6478,Z2416,Z2416⟩,⟨Z3170,(R Z7463 u104 104),Z3170,Z3170⟩⟩,⟨⟨(R u91 Z964 91),Z4314,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1622,Z5400,Z1622,Z1622⟩,⟨(R Z2589 u82 82),(R Z6720 u70 70),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R Z3290 u56 56),Z7718,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3550,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1181,(R Z4765 u8 8),Z1181,Z1181⟩,⟨(R u37 Z1961 37),Z5793,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2802,(R Z6934 u70 70),Z2802,Z2802⟩⟩,⟨⟨Z630,Z3810,Z630,Z630⟩,⟨(R u91 Z1385 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),(R (R Z6072 u70 70) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2975 121),Z7338,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z784,Z4058,Z784,Z784⟩,⟨Z1529,Z5210,Z1529,Z1529⟩,⟨Z2439,Z6515,Z2439,Z2439⟩,⟨Z3196,Z7486,Z3196,Z3196⟩⟩,⟨⟨(R u18 Z1005 18),Z4410,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1644,(R Z5450 u56 56),Z1644,Z1644⟩,⟨Z2642,Z6775,Z2642,Z2642⟩,⟨Z3307,Z7783,Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3312,Z7790,(R u1 Z7 1)⟩,⟨Z1025,Z4470,Z1025,Z1025⟩,⟨Z1650,(R (R Z5469 u36 36) u56 56),Z1650,Z1650⟩,⟨Z2649,Z6782,Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z3572,(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4770 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1972 37),Z5820,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2817,(R Z6941 u70 70),Z2817,Z2817⟩⟩,⟨⟨(R Z640 u5 5),Z3817,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1391 91),(R Z4917 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),(R Z6083 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2980 121),Z7344,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z796,Z4110,Z796,Z796⟩,⟨Z1534,(R (R Z5273 u36 36) u56 56),Z1534,Z1534⟩,⟨Z2444,(R Z6570 u104 104),Z2444,Z2444⟩,⟨Z3201,Z7639,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R Z7815 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z4574 u36 36) u56 56),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5587,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2685,Z6828,Z2685,Z2685⟩⟩,⟨⟨(R u74 Z497 74),Z3619,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1234,(R Z4801 u8 8),Z1234,Z1234⟩,⟨(R Z2112 u97 97),(R Z5870 u56 56),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2857,(R Z6986 u70 70),Z2857,Z2857⟩⟩,⟨⟨Z685,Z3873,Z685,Z685⟩,⟨(R u91 Z1424 91),Z5026,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2366,(R Z6262 u104 104),Z2366,Z2366⟩,⟨Z3074,Z7383,Z3074,Z3074⟩⟩,⟨⟨Z815,Z4194,Z815,Z815⟩,⟨Z1552,Z5337,Z1552,Z1552⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6610 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3234,(R Z7666 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3441,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u18 Z1107 18),Z4686,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u98 Z1848 98),Z5691,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u37 Z2706 37),(R Z6859 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3691,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1250,(R Z4831 u8 8),Z1250,Z1250⟩,⟨Z2207,(R Z5998 u104 104),Z2207,Z2207⟩,⟨(R Z2911 u104 104),(R (R Z7013 u70 70) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u7 Z726 7),(R Z3974 u8 8),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1496,Z5086,Z1496,Z1496⟩,⟨Z2392,Z6457,Z2392,Z2392⟩,⟨(R u121 Z3138 121),Z7439,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u18 Z894 18),Z4254,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u91 Z1590 91),Z5366,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u18 Z2548 18),Z6662,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3267,(R Z7697 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3496,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1148,(R Z4749 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1897 101),(R Z5772 u36 36),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6917 u70 70),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z596,Z3756,Z596,Z596⟩,⟨(R u74 Z1352 74),(R (R Z4865 u8 8) u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6055 u70 70),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2945 121),(R Z7035 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z771 u71 71),(R Z4022 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1513,(R (R Z5153 u36 36) u56 56),Z1513,Z1513⟩,⟨Z2428,Z6490,Z2428,Z2428⟩,⟨Z3177,Z7474,Z3177,Z3177⟩⟩,⟨⟨(R u91 Z980 91),Z4342,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,Z5415,Z1628,Z1628⟩,⟨Z2616,(R Z6727 u70 70),Z2616,Z2616⟩,⟨Z3295,Z7724,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3316,(R Z7803 u104 104),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1035,(R Z4498 u56 56),Z1035,Z1035⟩,⟨Z1654,Z5488,Z1654,Z1654⟩,⟨(R (R Z2668 u36 36) u56 56),Z6789,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨Z406,Z3579,Z406,Z406⟩,⟨Z1202,(R (R Z4780 u8 8) u56 56),Z1202,Z1202⟩,⟨(R u101 Z1996 101),Z5840,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2827 u56 56),(R Z6945 u70 70),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z665,Z3824,Z665,Z665⟩,⟨(R u27 Z1395 27),Z4945,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2333,(R Z6087 u70 70),Z2333,Z2333⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7350,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4134,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z5314,Z1539,Z1539⟩,⟨(R u44 Z2448 44),Z6578,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3205,(R Z7652 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3378,Z7834,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,Z4598,Z1095,Z1095⟩,⟨(R Z1786 u36 36),Z5601,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2690,Z6834,Z2690,Z2690⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3645,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1238,(R Z4806 u8 8),Z1238,Z1238⟩,⟨(R u98 Z2148 98),(R Z5953 u70 70),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2889,(R Z6990 u70 70),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z698 74),Z3879,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1428 91),(R Z5038 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2371,Z6278,Z2371,Z2371⟩,⟨Z3100,Z7396,Z3100,Z3100⟩⟩,⟨⟨Z819,Z4207,Z819,Z819⟩,⟨(R u27 Z1559 27),Z5341,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6616 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3245,Z7676,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z174,Z3449,Z174,Z174⟩,⟨Z1111,(R Z4714 u56 56),Z1111,Z1111⟩,⟨(R u37 Z1879 37),(R (R Z5713 u36 36) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6869,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3725,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4845 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),Z6008,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2932 121),(R Z7023 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u7 Z733 7),(R Z3986 u8 8),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1501,Z5095,Z1501,Z1501⟩,⟨Z2404,(R Z6462 u104 104),Z2404,Z2404⟩,⟨(R u121 Z3149 121),Z7455,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u18 (R Z905 u17 17) 18),(R Z4274 u36 36),(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨(R u91 Z1597 91),(R Z5375 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2568,Z6678,Z2568,Z2568⟩,⟨Z3274,Z7703,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3519,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u7 Z1156 7),(R Z4753 u8 8),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R Z5779 u36 36) u56 56),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2790,(R (R Z6924 u70 70) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z608,Z3784,Z608,Z608⟩,⟨(R u91 Z1378 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,(R Z6065 u70 70),Z2276,Z2276⟩,⟨(R u57 Z2950 57),(R Z7299 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4034 u8 8) u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1517,(R Z5187 u56 56),Z1517,Z1517⟩,⟨Z2432,(R Z6501 u104 104),Z2432,Z2432⟩,⟨Z3184,Z7478,Z3184,Z3184⟩⟩,⟨⟨(R u18 Z992 18),Z4358,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1632,Z5431,Z1632,Z1632⟩,⟨Z2621,Z6764,Z2621,Z2621⟩,⟨Z3299,(R Z7770 u104 104),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,(R Z7807 u104 104),(R u65 Z28 65)⟩,⟨(R Z1039 u82 82),Z4526,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1658,(R Z5503 u56 56),Z1658,Z1658⟩,⟨Z2674,Z6818,Z2674,Z2674⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3595,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1223 u56 56),(R Z4784 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5849 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2837,(R Z6976 u70 70),Z2837,Z2837⟩⟩,⟨⟨Z670,Z3841,Z670,Z670⟩,⟨(R u27 Z1400 27),Z4964,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R Z6091 u70 70),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7366,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z807,(R Z4150 u36 36),Z807,Z807⟩,⟨Z1543,Z5320,Z1543,Z1543⟩,⟨(R u44 Z2452 44),Z6588,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3209,Z7657,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,Z7839,(R u65 Z129 65)⟩,⟨(R u21 Z1099 21),(R Z4659 u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1799,Z5636,Z1799,Z1799⟩,⟨Z2694,Z6850,Z2694,Z2694⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3661,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1242,(R Z4813 u8 8),Z1242,Z1242⟩,⟨(R u98 (R u74 Z2161 74) 98),Z5966,(R u98 (R u74 Z2161 74) 98),(R u98 (R u74 Z2161 74) 98)⟩,⟨Z2896,(R Z7004 u70 70),Z2896,Z2896⟩⟩,⟨⟨(R u74 Z704 74),Z3883,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u21 Z1455 21),(R Z5053 u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2378,Z6308,Z2378,Z2378⟩,⟨Z3105,Z7428,Z3105,Z3105⟩⟩,⟨⟨Z823,Z4222,Z823,Z823⟩,⟨(R u27 Z1566 27),Z5351,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R Z6620 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,Z7680,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z184,Z3469,Z184,Z184⟩,⟨Z1115,(R Z4734 u8 8),Z1115,Z1115⟩,⟨(R u37 Z1885 37),(R Z5747 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),Z6873,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u44 Z572 44),Z3743,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4855 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2227 44),(R Z6038 u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2936 121),(R Z7027 u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u7 Z742 7),(R Z3998 u8 8),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1505,(R Z5111 u56 56),Z1505,Z1505⟩,⟨Z2411,Z6471,Z2411,Z2411⟩,⟨Z3161,Z7459,Z3161,Z3161⟩⟩,⟨⟨(R u27 Z941 27),Z4302,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1618,(R Z5379 u36 36),Z1618,Z1618⟩,⟨(R u98 Z2579 98),(R Z6715 u70 70),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3283,(R Z7709 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3525,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4759 u8 8),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨Z1958,(R (R Z5785 u36 36) u56 56),Z1958,Z1958⟩,⟨Z2797,(R Z6929 u70 70),Z2797,Z2797⟩⟩,⟨⟨Z621,Z3794,Z621,Z621⟩,⟨(R u91 Z1382 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R (R Z6069 u70 70) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2956 57),Z7334,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z780,(R Z4046 u8 8),Z780,Z780⟩,⟨Z1525,Z5195,Z1525,Z1525⟩,⟨(R u44 Z2436 44),Z6510,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3193,Z7482,Z3193,Z3193⟩⟩,⟨⟨(R u18 Z1002 18),Z4398,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1641,(R Z5439 u56 56),Z1641,Z1641⟩,⟨Z2632,(R Z6771 u104 104),Z2632,Z2632⟩,⟨Z3304,(R Z7774 u104 104),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3353,(R Z7811 u104 104),(R u1 Z36 1)⟩,⟨(R u21 Z1046 21),Z4542,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u98 Z1752 98),(R Z5562 u56 56),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2680,Z6824,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z447 65),Z3613,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1228,(R (R Z4795 u8 8) u56 56),Z1228,Z1228⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5857 u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2853,(R Z6980 u70 70),Z2853,Z2853⟩⟩,⟨⟨Z675,Z3860,Z675,Z675⟩,⟨(R u27 Z1404 27),(R Z5018 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R Z6098 u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3052,(R Z7373 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z811,(R Z4175 u56 56),Z811,Z811⟩,⟨Z1548,Z5326,Z1548,Z1548⟩,⟨Z2464,(R Z6606 u104 104),Z2464,Z2464⟩,⟨Z3219,(R Z7662 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3403,Z7847,(R Z162 u8 8)⟩,⟨(R u21 Z1103 21),Z4670,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1814 u97 97),Z5661,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2698,Z6854,Z2698,Z2698⟩⟩,⟨⟨(R u27 Z522 27),Z3668,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1246,(R (R Z4822 u8 8) u56 56),Z1246,Z1246⟩,⟨(R u44 Z2172 44),Z5986,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z2906 u104 104),(R Z7008 u70 70),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z713,Z3890,Z713,Z713⟩,⟨Z1476,Z5075,Z1476,Z1476⟩,⟨Z2382,Z6333,Z2382,Z2382⟩,⟨(R u57 Z3118 57),Z7433,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z827,(R Z4239 u56 56),Z827,Z827⟩,⟨(R u91 Z1580 91),Z5361,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R Z6624 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,Z7684,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3475,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R Z4741 u8 8) u36 36),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u101 Z1892 101),(R (R Z5764 u36 36) u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6877,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u44 Z585 44),Z3750,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u18 Z1318 18),(R (R Z4859 u8 8) u36 36),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u44 Z2235 44),(R Z6043 u70 70),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2941 121),(R Z7031 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z753,(R (R Z4010 u8 8) u36 36),Z753,Z753⟩,⟨Z1509,Z5127,Z1509,Z1509⟩,⟨Z2418,Z6482,Z2418,Z2418⟩,⟨Z3172,(R Z7464 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z967 91),Z4318,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1623,Z5401,Z1623,Z1623⟩,⟨Z2594,(R Z6722 u70 70),Z2594,Z2594⟩,⟨Z3291,Z7719,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z3551,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1183,(R Z4766 u8 8),Z1183,Z1183⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5799,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2803,(R Z6935 u70 70),Z2803,Z2803⟩⟩,⟨⟨Z631,Z3811,Z631,Z631⟩,⟨(R u91 Z1387 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),(R Z6078 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2976 121),Z7339,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z787,Z4062,Z787,Z787⟩,⟨Z1530,(R Z5212 u36 36),Z1530,Z1530⟩,⟨(R u44 Z2440 44),Z6518,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3197,Z7634,Z3197,Z3197⟩⟩,⟨⟨Z1008,Z4422,Z1008,Z1008⟩,⟨Z1646,Z5452,Z1646,Z1646⟩,⟨Z2644,Z6776,Z2644,Z2644⟩,⟨Z3308,Z7784,Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3313,Z7792,(R u1 Z9 1)⟩,⟨Z1032,Z4478,Z1032,Z1032⟩,⟨Z1651,(R Z5477 u56 56),Z1651,Z1651⟩,⟨Z2651,(R Z6785 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z3574,(R (R (R Z403 u70 70) u71 71) u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨(R Z1199 u71 71),(R Z4772 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z5824 u56 56),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2819,(R Z6942 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R Z642 u5 5),Z3818,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1392 91),Z4918,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),(R Z6084 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2981 121),(R Z7345 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4114,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1535,(R Z5294 u56 56),Z1535,Z1535⟩,⟨Z2445,(R Z6571 u104 104),Z2445,Z2445⟩,⟨Z3202,Z7640,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3373,(R Z7816 u104 104),(R u1 Z92 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4575 u36 36) u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5591,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2686,Z6830,Z2686,Z2686⟩⟩,⟨⟨(R u74 Z498 74),Z3620,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1235,(R Z4802 u8 8),Z1235,Z1235⟩,⟨Z2117,(R Z5871 u56 56),Z2117,Z2117⟩,⟨Z2858,(R Z6987 u70 70),Z2858,Z2858⟩⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,⟨(R u91 Z1425 91),Z5029,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,(R Z6263 u104 104),Z2367,Z2367⟩,⟨Z3093,Z7384,Z3093,Z3093⟩⟩,⟨⟨Z816,Z4198,Z816,Z816⟩,⟨Z1553,Z5338,Z1553,Z1553⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6611 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3236,Z7673,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3443,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u18 Z1108 18),Z4690,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨Z1854,(R Z5703 u56 56),Z1854,Z1854⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6860 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3692,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1251,(R Z4836 u8 8),Z1251,Z1251⟩,⟨Z2214,(R Z5999 u104 104),Z2214,Z2214⟩,⟨(R u57 Z2929 57),(R (R Z7014 u70 70) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z728,(R Z3978 u8 8),Z728,Z728⟩,⟨(R Z1498 u85 85),Z5089,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2398,Z6458,Z2398,Z2398⟩,⟨(R u121 Z3142 121),Z7441,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u18 Z896 18),Z4263,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1591 91),Z5370,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u18 Z2554 18),Z6664,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3268,Z7699,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3508,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R u7 Z1151 7) 21),(R Z4750 u8 8),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u101 Z1901 101),(R Z5774 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2781,(R Z6920 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z602 74),Z3757,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1355 u82 82),(R (R Z4872 u8 8) u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z6056 u70 70),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨Z2946,(R Z7036 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z772 u71 71),(R Z4023 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1514,Z5158,Z1514,Z1514⟩,⟨Z2429,Z6491,Z2429,Z2429⟩,⟨Z3178,Z7475,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z982 91),Z4346,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1629,Z5416,Z1629,Z1629⟩,⟨Z2618,(R Z6728 u70 70),Z2618,Z2618⟩,⟨Z3296,Z7725,Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R Z7804 u104 104),(R u65 Z24 65)⟩,⟨(R Z1036 u82 82),(R Z4499 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1655,(R Z5490 u56 56),Z1655,Z1655⟩,⟨(R (R Z2670 u36 36) u56 56),Z6790,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3589,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1203,(R Z4781 u8 8),Z1203,Z1203⟩,⟨(R u101 Z1998 101),(R Z5843 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2829 u56 56),(R Z6971 u70 70),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z666,Z3825,Z666,Z666⟩,⟨(R u27 Z1397 27),Z4957,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2339,(R Z6088 u70 70),Z2339,Z2339⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7362 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z804,Z4142,Z804,Z804⟩,⟨Z1540,Z5315,Z1540,Z1540⟩,⟨Z2449,Z6579,Z2449,Z2449⟩,⟨Z3206,Z7654,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,Z7835,(R u65 Z116 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4611,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R Z1787 u36 36),(R Z5604 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2691,Z6836,Z2691,Z2691⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3647,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1239,(R (R Z4809 u8 8) u56 56),Z1239,Z1239⟩,⟨(R u74 Z2150 74),(R Z5954 u70 70),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2890,(R Z6991 u70 70),Z2890,Z2890⟩⟩,⟨⟨Z700,Z3880,Z700,Z700⟩,⟨(R u91 Z1429 91),Z5039,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,Z6282,Z2374,Z2374⟩,⟨(R Z3101 u108 108),Z7423,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z820,Z4210,Z820,Z820⟩,⟨(R u27 Z1560 27),Z5345,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),(R Z6617 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,Z7677,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z175,Z3463,Z175,Z175⟩,⟨(R u18 Z1112 18),Z4722,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1880 37),(R Z5714 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),Z6870,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3727,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4846 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),Z6018,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2933 121),(R Z7024 u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u7 Z735 7),(R Z3990 u8 8),(R u7 Z735 7),(R u7 Z735 7)⟩,⟨Z1502,Z5096,Z1502,Z1502⟩,⟨Z2406,(R Z6464 u104 104),Z2406,Z2406⟩,⟨(R u121 Z3150 121),Z7456,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z4282,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u91 Z1598 91),(R Z5376 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2570 98),Z6693,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3276,(R Z7706 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3521,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u7 Z1158 7),(R Z4756 u8 8),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z5780 u36 36),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2792,(R Z6926 u70 70),Z2792,Z2792⟩⟩,⟨⟨(R Z616 u108 108),Z3789,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),(R Z4886 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),(R Z6066 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2951 57),Z7301,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4035 u8 8) u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1518,(R Z5188 u56 56),Z1518,Z1518⟩,⟨Z2433,(R Z6502 u104 104),Z2433,Z2433⟩,⟨Z3186,Z7479,Z3186,Z3186⟩⟩,⟨⟨(R u18 Z993 18),Z4374,(R u18 Z993 18),(R u18 Z993 18)⟩,⟨Z1634,Z5432,Z1634,Z1634⟩,⟨Z2623,Z6767,Z2623,Z2623⟩,⟨Z3301,(R Z7771 u104 104),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3341,(R Z7808 u104 104),(R u65 Z29 65)⟩,⟨Z1040,Z4530,Z1040,Z1040⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5504 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2675,Z6820,Z2675,Z2675⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3596,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4785 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5850,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2840,(R Z6977 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z671,Z3854,Z671,Z671⟩,⟨(R u27 Z1401 27),Z5005,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),(R Z6093 u70 70),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7367,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z808,Z4158,Z808,Z808⟩,⟨Z1544,(R Z5323 u56 56),Z1544,Z1544⟩,⟨(R u44 Z2453 44),Z6590,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3210,Z7658,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3386,Z7840,(R u65 Z130 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4662,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨Z1811,(R Z5648 u56 56),Z1811,Z1811⟩,⟨Z2695,Z6851,Z2695,Z2695⟩⟩,⟨⟨Z512,Z3663,Z512,Z512⟩,⟨Z1243,(R Z4815 u8 8),Z1243,Z1243⟩,⟨(R u74 Z2162 74),Z5968,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2898,(R Z7005 u70 70),Z2898,Z2898⟩⟩,⟨⟨Z707,Z3886,Z707,Z707⟩,⟨(R u21 Z1461 21),Z5061,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2379,(R Z6318 u104 104),Z2379,Z2379⟩,⟨(R u57 Z3106 57),Z7429,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z824,Z4226,Z824,Z824⟩,⟨(R u27 Z1570 27),Z5352,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),(R Z6621 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,Z7681,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z185,Z3470,Z185,Z185⟩,⟨Z1136,(R Z4735 u8 8),Z1136,Z1136⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5748 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2740 101),Z6874,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u44 Z574 44),Z3745,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4856 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2229 44),(R Z6040 u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2938 121),(R Z7028 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u7 Z744 7),(R Z4002 u8 8),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1506,Z5115,Z1506,Z1506⟩,⟨Z2414,Z6472,Z2414,Z2414⟩,⟨Z3166,Z7460,Z3166,Z3166⟩⟩,⟨⟨(R u27 Z945 27),Z4303,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1620,(R Z5393 u56 56),Z1620,Z1620⟩,⟨(R u98 Z2581 98),(R Z6716 u70 70),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨(R Z3285 u56 56),(R Z7710 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3545,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u7 Z1167 7),(R Z4761 u8 8),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u37 Z1959 37),Z5789,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2800,(R Z6930 u70 70),Z2800,Z2800⟩⟩,⟨⟨Z622,Z3795,Z622,Z622⟩,⟨(R u91 Z1383 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2291 37),(R (R Z6070 u70 70) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2973 121),(R Z7335 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z781,Z4050,Z781,Z781⟩,⟨Z1527,Z5205,Z1527,Z1527⟩,⟨Z2437,Z6512,Z2437,Z2437⟩,⟨Z3194,Z7484,Z3194,Z3194⟩⟩,⟨⟨(R u18 Z1003 18),(R Z4406 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1642,Z5441,Z1642,Z1642⟩,⟨Z2633,Z6773,Z2633,Z2633⟩,⟨Z3305,(R Z7775 u104 104),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3355,(R Z7812 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u21 Z1051 21),Z4546,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u98 Z1755 98),(R Z5568 u56 56),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2681,Z6825,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z450 65),Z3614,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1230,(R Z4796 u8 8),Z1230,Z1230⟩,⟨(R u57 Z2083 57),(R Z5858 u56 56),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2854,(R Z6981 u70 70),Z2854,Z2854⟩⟩,⟨⟨Z679,Z3861,Z679,Z679⟩,⟨(R u91 Z1421 91),(R Z5019 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),Z6246,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u44 Z3066 44),(R Z7374 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z812,Z4178,Z812,Z812⟩,⟨Z1549,Z5327,Z1549,Z1549⟩,⟨Z2465,(R Z6607 u104 104),Z2465,Z2465⟩,⟨Z3221,(R Z7663 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3432,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1104 21),Z4674,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1815 u97 97),(R (R Z5668 u36 36) u56 56),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2699,Z6855,Z2699,Z2699⟩⟩,⟨⟨(R u27 Z531 27),Z3670,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1247,(R Z4826 u8 8),Z1247,Z1247⟩,⟨(R u44 Z2175 44),Z5988,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2908 u104 104),(R (R Z7010 u70 70) u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z716 74),Z3891,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1483,Z5076,Z1483,Z1483⟩,⟨Z2388,Z6335,Z2388,Z2388⟩,⟨(R u121 Z3132 121),Z7435,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z828,Z4242,Z828,Z828⟩,⟨(R u91 Z1584 91),Z5362,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2537 u97 97),(R Z6626 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3263,Z7685,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3489,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4744 u8 8),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1893 101),(R Z5765 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6878,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z586 u10 10),Z3752,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u18 Z1325 18),(R (R Z4861 u8 8) u36 36),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R u44 Z2236 44),(R Z6044 u70 70),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2942 121),(R Z7032 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z754,(R (R Z4011 u8 8) u36 36),Z754,Z754⟩,⟨Z1510,(R Z5134 u56 56),Z1510,Z1510⟩,⟨Z2420,Z6484,Z2420,Z2420⟩,⟨Z3173,(R Z7465 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z970 91),Z4322,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1625,(R Z5404 u56 56),Z1625,Z1625⟩,⟨Z2597,(R (R Z6723 u70 70) u104 104),Z2597,Z2597⟩,⟨Z3292,Z7720,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z396,Z3563,Z396,Z396⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4767 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1969 37),(R Z5811 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2804,(R Z6937 u70 70),Z2804,Z2804⟩⟩,⟨⟨Z634,Z3813,Z634,Z634⟩,⟨(R u91 Z1388 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),(R Z6080 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2977 121),Z7340,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z789,Z4090,Z789,Z789⟩,⟨Z1531,Z5230,Z1531,Z1531⟩,⟨(R u44 Z2441 44),Z6522,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3198,(R Z7635 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z1014,Z4438,Z1014,Z1014⟩,⟨Z1647,(R Z5460 u56 56),Z1647,Z1647⟩,⟨Z2645,Z6777,Z2645,Z2645⟩,⟨Z3309,Z7785,Z3309,Z3309⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37793 ok37793)
