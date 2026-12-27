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
private def s24413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026913083346157608) (lf 57349) (lf 57349)) (node (lf 532521) (lf 16107765856) (lf 532521) (lf 532521)) (node (lf 12618104419007622332438) (lf 6936669404126758780942) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139104127525053)) (node (node (lf 221195) (lf 1116994971498381370) (lf 221195) (lf 221195)) (node (lf 138001394393243) (lf 1112496872717058108) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 114359142055956) (lf 140202699579551) (lf 140202699579551)) (lf 3293449)) (node (node (lf 10268876937) (lf 131955757768790) (lf 10268876937) (lf 10268876937)) (node (lf 11806492703664705601592) (lf 990866690986508296) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943843) (lf 1071960072789655588) (lf 16040943843) (lf 16040943843)) (lf 3260753)) (node (node (lf 1302681) (lf 6862972507520915324956) (lf 1302681) (lf 1302681)) (node (lf 15906513101) (lf 7305604284502109274124) (lf 15906513101) (lf 15906513101)) (node (lf 7852564565) (lf 8781532987974186729532) (lf 7852564565) (lf 7852564565)) (lf 131951597019160))) (node (node (node (lf 1597579) (lf 109964250431534) (lf 1597579) (lf 1597579)) (node (lf 846777897163571348) (lf 1144052852273938528) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16711753881) (lf 114358739402766) (lf 16711753881) (lf 16711753881)) (lf 141304358756543)) (node (node (lf 1155209) (lf 1035933476740448320) (lf 1155209) (lf 1155209)) (node (lf 68723570860061) (lf 990906279244038224) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181492323) (lf 9445723839029763080212) (lf 7181492323) (lf 7181492323)) (lf 3408153)) (node (node (lf 1286173) (lf 136352529055840) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 8117414143935113560072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 69826438291503) (lf 1071971067906097188) (lf 69826438291503) (lf 69826438291503)) (lf 3514795)) (node (node (lf 1368103) (lf 1144046257217454108) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 103363488743436) (lf 7449862223) (lf 7449862223)) (node (lf 2040055) (lf 8781650085962545086532) (lf 2040055) (lf 2040055)) (lf 109961632899100))) (node (node (node (lf 9463472261) (lf 878307492533633076) (lf 9463472261) (lf 9463472261)) (node (lf 1564839) (lf 891789700019830796) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 8117459183229922230286) (lf 14967070875) (lf 14967070875)) (lf 70926889590849)) (node (node (lf 83418980840616371454885892) (lf 125357748478052) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139101174472885) (lf 8117197971152999383048) (lf 139101174472885) (lf 139101174472885)) (node (lf 134156258156770) (lf 129752707727386) (lf 134156258156770) (lf 134156258156770)) (lf 3408183)) (node (node (lf 86322065875085) (lf 1117019160754192486) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 8781650052977196253192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192107217) (lf 122058407919676) (lf 132507192107217) (lf 132507192107217)) (lf 3449251)) (node (node (lf 335909) (lf 131954818482216) (lf 335909) (lf 335909)) (node (lf 22549241934) (lf 8117450174931155845132) (lf 22549241934) (lf 22549241934)) (node (lf 17114833147) (lf 8781713149551467921500) (lf 17114833147) (lf 17114833147)) (lf 1144021518205829148))) (node (node (node (lf 10134610055) (lf 1144013270727770164) (lf 10134610055) (lf 10134610055)) (node (lf 8120639529) (lf 2023460) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703500) (lf 7305604288900155785236) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 9482770506747171700928)) (node (node (lf 5838725143) (lf 1026937276360065108) (lf 5838725143) (lf 5838725143)) (node (lf 4228243487) (lf 7231790284410349322248) (lf 4228243487) (lf 4228243487)) (node (lf 8121016421) (lf 8707854079378573721626) (lf 8121016421) (lf 8121016421)) (lf 3178821)) (node (node (lf 52228882915343) (lf 1144052856904466556) (lf 52228882915343) (lf 52228882915343)) (node (lf 1679555) (lf 9445372553860781031436) (lf 1679555) (lf 1679555)) (node (lf 2056439) (lf 140750776959046) (lf 2056439) (lf 2056439)) (lf 756688309610414104)) (node (node (lf 7315365925) (lf 7084387492795500675124) (lf 7315365925) (lf 7315365925)) (node (lf 51132995510293) (lf 8707854071681992327180) (lf 51132995510293) (lf 51132995510293)) (lf 114852675792889672658288700) (lf 1144021518340046878)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952670761000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482931) (lf 1117018065336205412) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 846754799298052110) (lf 14967038103) (lf 14967038103)) (lf 9445872513899808129212)) (node (node (lf 1155085) (lf 1144016569262653498) (lf 1155085) (lf 1155085)) (node (lf 1126003273486450842) (lf 936856486645727300) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144036915530023070) (lf 130851816718356) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244301)) (node (node (lf 1253513) (lf 1135024763170685014) (lf 1253513) (lf 1253513)) (node (lf 17248559293) (lf 1152996279987765256) (lf 17248559293) (lf 17248559293)) (node (lf 1639378441399517284) (lf 999906875724562468) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391829)) (node (node (lf 12953297049) (lf 6862999529118679597084) (lf 12953297049) (lf 12953297049)) (node (lf 15906611405) (lf 8707556834106585333772) (lf 15906611405) (lf 15906611405)) (node (lf 16712114389) (lf 8781641074365243818044) (lf 16712114389) (lf 16712114389)) (lf 1134990678310223896))) (node (node (node (lf 7158066364012550996100) (lf 107214061436974) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098981675319574676) (lf 666607519627640840) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136353804779672) (lf 130851414065166) (lf 136353804779672) (lf 136353804779672)) (lf 9445881521099734106302)) (node (node (lf 1812111379) (lf 1116998270033264704) (lf 1812111379) (lf 1812111379)) (node (lf 4362575901) (lf 1071971072536854608) (lf 4362575901) (lf 4362575901)) (node (lf 15504007331) (lf 846761396367818778) (lf 15504007331) (lf 15504007331)) (lf 3162395)) (node (node (lf 33537051025421) (lf 139651063988320) (lf 33537051025421) (lf 33537051025421)) (node (lf 7822338331541218279556) (lf 8191237149027105013768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13503584176538181550126) (lf 1071977664975962148) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539307)) (node (node (lf 11342766243) (lf 900815594260381736) (lf 11342766243) (lf 11342766243)) (node (lf 14966989007) (lf 120955675049996) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 8781587036667273412678) (lf 2039929) (lf 2039929)) (lf 85771235885084))) (node (node (node (lf 13221601413) (lf 963869285632622644) (lf 13221601413) (lf 13221601413)) (node (lf 2023591) (lf 936825696293617676) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 8781587005880947834894) (lf 1810525) (lf 1810525)) (lf 14167680481138641207360)) (node (node (lf 117110136316053) (lf 16107765899) (lf 117110136316053) (lf 117110136316053)) (node (lf 1135012671898730676) (lf 9445363544462503018504) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 134156258156740) (lf 8117414153830718210074) (lf 134156258156740) (lf 134156258156740)) (lf 3359035)) (node (node (lf 10537312397) (lf 1144040762276560998) (lf 10537312397) (lf 10537312397)) (node (lf 110514274869385) (lf 5460875833932270125068) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507124990160) (lf 108864805060676) (lf 132507124990160) (lf 132507124990160)) (lf 3219847)) (node (node (lf 101166412513416) (lf 131952670408744) (lf 101166412513416) (lf 101166412513416)) (node (lf 16174948553) (lf 9445615748240659480588) (lf 16174948553) (lf 16174948553)) (lf 17114816747) (lf 109961767116830))) (node (node (node (lf 13356032135) (lf 109963646165050) (lf 13356032135) (lf 13356032135)) (node (lf 12416622745) (lf 114361222430756) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 846758097832935444) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1157563659344281792)) (node (node (lf 14429708439) (lf 131955624009812) (lf 14429708439) (lf 14429708439)) (node (lf 12953575599) (lf 9445399573259522048008) (lf 12953575599) (lf 12953575599)) (node (lf 1621361843396968488) (lf 13288128548) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3293509)) (node (node (lf 10671579287) (lf 109961364111384) (lf 10671579287) (lf 10671579287)) (node (lf 1695939) (lf 6936642381429482881036) (lf 1695939) (lf 1695939)) (node (lf 2056371) (lf 130855843250256) (lf 2056371) (lf 2056371)) (lf 864774700667502616)) (node (node (lf 7449468943) (lf 1144024268595511348) (lf 7449468943) (lf 7449468943)) (node (lf 14295916741) (lf 9445732841830971326476) (lf 14295916741) (lf 14295916741)) (lf 139105067180253) (lf 837761898996252712)))) (node (node (node (node (lf 1335429) (lf 1134999474403246120) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 1144040762612105318) (lf 1482805) (lf 1482805)) (node (lf 16711868629) (lf 990869989521391630) (lf 16711868629) (lf 16711868629)) (lf 70927023726687)) (node (node (lf 9961593097067773902854) (lf 954868683447631936) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362575931) (lf 1062957276212330564) (lf 4362575931) (lf 4362575931)) (node (lf 70925010329693) (lf 8117414150532183326740) (lf 70925010329693) (lf 70925010329693)) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 125353654517856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 581699) (lf 114358336749576) (lf 581699) (lf 581699)) (node (lf 9298240007368016167116) (lf 936857579513495588) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490135)) (node (node (lf 124256760676515) (lf 1080981568782778396) (lf 124256760676515) (lf 124256760676515)) (node (lf 1695823) (lf 882782497342259212) (lf 1695823) (lf 1695823)) (node (lf 16980549813) (lf 8781541999571487998020) (lf 16980549813) (lf 16980549813)) (lf 878288799225069596))) (node (node (node (lf 2483101701) (lf 131954482987054) (lf 2483101701) (lf 2483101701)) (node (lf 1515699) (lf 1153019920025387016) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 8117414147233648443406) (lf 6241869851) (lf 6241869851)) (lf 2105473)) (node (node (lf 7748434236364146507923) (lf 1144019867797536832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107765) (lf 1153057310265835630) (lf 8389107765) (lf 8389107765)) (node (lf 6778806341) (lf 999883785980117018) (lf 6778806341) (lf 6778806341)) (lf 3490079)) (node (node (lf 51129237020685) (lf 131956697751652) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 8117459179931387346952) (lf 1630279) (lf 1630279)) (node (lf 140203907735727) (lf 1153043558988234788) (lf 140203907735727) (lf 140203907735727)) (lf 3309935)) (node (node (lf 15503515811) (lf 1080959579355201576) (lf 15503515811) (lf 15503515811)) (node (lf 13893165199) (lf 140746884644876) (lf 13893165199) (lf 13893165199)) (node (lf 17249018041) (lf 9445795924111591833670) (lf 17249018041) (lf 17249018041)) (lf 1035913685531148316))) (node (node (node (lf 1543577607) (lf 1026927929504596020) (lf 1543577607) (lf 1543577607)) (node (lf 4362543157) (lf 12013649934) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 8781650056275731136526) (lf 68725987057693) (lf 68725987057693)) (lf 141304358969585)) (node (node (lf 7822122132367603810436) (lf 138551888011388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1135012671898681500) (lf 6936615357632695353352) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 61029808365639) (lf 8707745992987516633114) (lf 61029808365639) (lf 61029808365639)) (lf 3522875)) (node (node (lf 14832345229) (lf 138554572824700) (lf 14832345229) (lf 14832345229)) (node (lf 13490495625) (lf 6936615359831718608908) (lf 13490495625) (lf 13490495625)) (node (lf 1007733) (lf 129755526299716) (lf 1007733) (lf 1007733)) (lf 3539325)) (node (node (lf 12349415560) (lf 1080989266169593896) (lf 12349415560) (lf 12349415560)) (node (lf 14698586323) (lf 8707754992490189996044) (lf 14698586323) (lf 14698586323)) (lf 9372081034554964132026) (lf 107212987695134))) (node (node (node (lf 1188972292462395396) (lf 963877535123947578) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16711688377) (lf 135805524607012) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 990873288056274964) (lf 53332690001951) (lf 53332690001951)) (lf 3318163)) (node (node (lf 10330428896601853558792) (lf 1135023667417153620) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819325087) (lf 7305604282303086018568) (lf 12819325087) (lf 12819325087)) (node (lf 1925227) (lf 15838576676) (lf 1925227) (lf 1925227)) (lf 3227975)) (node (node (lf 14966579351) (lf 1144046256949018648) (lf 14966579351) (lf 14966579351)) (node (lf 1794243) (lf 8117234002149041668108) (lf 1794243) (lf 1794243)) (node (lf 2007157) (lf 140752253354076) (lf 2007157) (lf 2007157)) (lf 954870333587488792)) (node (node (lf 130854635823270) (lf 9298023806540972556346) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832803989) (lf 666610812592488462) (lf 14832803989) (lf 14832803989)) (lf 141304224719069) (lf 109962438205480)))) (node (node (node (node (lf 1335431) (lf 837765197531136046) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337364) (lf 131956696973408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868569) (lf 1152999578522648590) (lf 16711868569) (lf 16711868569)) (lf 141304358985967)) (node (node (lf 7600842271574514024582) (lf 105562445185088) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33539064504349) (lf 1153057307447263300) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337444088922204) (lf 9445624759837960749076) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3326223)) (node (node (lf 6862900449933387776138) (lf 16106913803) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1859779) (lf 130851011411976) (lf 1859779) (lf 1859779)) (node (lf 1135037413930598604) (lf 1071965570347876388) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277151)) (node (node (lf 6778331173) (lf 8486529180390187106332) (lf 6778331173) (lf 6778331173)) (node (lf 5436465167) (lf 999876089398722572) (lf 5436465167) (lf 5436465167)) (node (lf 991351) (lf 8707854102468317904964) (lf 991351) (lf 991351)) (lf 878300893853155356))) (node (node (node (lf 4630618117) (lf 1135014320159031342) (lf 4630618117) (lf 4630618117)) (node (lf 2023609) (lf 12013633548) (lf 2023609) (lf 2023609)) (node (lf 16846135515) (lf 8191237152325639897102) (lf 16846135515) (lf 16846135515)) (lf 70927023808609)) (node (node (lf 29139004497941) (lf 117661167083606) (lf 29139004497941) (lf 29139004497941)) (node (lf 139101174472891) (lf 76974940848136) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918533) (lf 103364428267546) (lf 64328745918533) (lf 64328745918533)) (lf 3391797)) (node (node (lf 10537361557) (lf 1135032463510175844) (lf 10537361557) (lf 10537361557)) (node (lf 127008023060679) (lf 8191345235418162102280) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 107764756545596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3252619)) (node (node (lf 1384489) (lf 864783493874843688) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 8707709956493916209164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389615675) (lf 9445795929609149972560) (lf 8389615675) (lf 8389615675)) (lf 1116999920441557020))) (node (node (node (lf 4764852231) (lf 1116991672963498036) (lf 4764852231) (lf 4764852231)) (node (lf 4362543145) (lf 1153019920830693396) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 693635708891643924) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224751809)) (node (node (lf 7822230220957885309060) (lf 963886877818667092) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523358271) (lf 5682263782215928414216) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365720846502) (lf 8117504225823265783834) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440961)) (node (node (lf 121508719730837) (lf 1135043458626453624) (lf 121508719730837) (lf 121508719730837)) (node (lf 876623) (lf 8117206980551277395980) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 120959567364166) (lf 2056437) (lf 2056437)) (lf 3441023)) (node (node (lf 499725) (lf 131954818531374) (lf 499725) (lf 499725)) (node (lf 8043744303020015894674) (lf 8191291194421656813580) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70926889492541) (lf 1116999920575774750))) (node (node (node (lf 13490266249) (lf 1035930178205564986) (lf 13490266249) (lf 13490266249)) (node (lf 9150449853405299277976) (lf 13960110160) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 1153002877057531924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3383707)) (node (node (lf 1261038683667218440) (lf 117660831187030) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 17114325151) (lf 846751500763168776) (lf 17114325151) (lf 17114325151)) (node (lf 13355992209000642732130) (lf 891816085010481188) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3342667)) (node (node (lf 122608365592719) (lf 8412471988117571960860) (lf 122608365592719) (lf 122608365592719)) (node (lf 1925259) (lf 9445399575458545303564) (lf 1925259) (lf 1925259)) (node (lf 8121131061) (lf 140753461313646) (lf 8121131061) (lf 8121131061)) (lf 1026904287253135384)) (node (node (lf 1071961176664227982) (lf 1135012667535917120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 7305577264003856629774) (lf 121510330671253) (lf 121510330671253)) (lf 141304224522429) (lf 963862688562855976))))) (node (node (node (node (node (lf 155653) (lf 1026927928699289640) (lf 155653) (lf 155653)) (node (lf 167130062766120) (lf 139651399532640) (lf 167130062766120) (lf 167130062766120)) (node (lf 14967038163) (lf 7231817309306648477710) (lf 14967038163) (lf 14967038163)) (lf 9445872513900345131228)) (node (node (lf 1155211) (lf 1116999922454822970) (lf 1155211) (lf 1155211)) (node (lf 855787295844221082) (lf 1071960073394044988) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144036915530088654) (lf 120956211920916) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3326217)) (node (node (lf 12416393365) (lf 131955758227542) (lf 12416393365) (lf 12416393365)) (node (lf 12953575613) (lf 999873890375467016) (lf 12953575613) (lf 12953575613)) (node (lf 16846282987) (lf 891820483057057828) (lf 16846282987) (lf 16846282987)) (lf 3293521)) (node (node (lf 12953313433) (lf 7084333436405832597532) (lf 12953313433) (lf 12953313433)) (node (lf 14832738501) (lf 7674539165976971395084) (lf 14832738501) (lf 14832738501)) (node (lf 7852433461) (lf 9445615774628938547260) (lf 7852433461) (lf 7852433461)) (lf 131954482806808))) (node (node (node (lf 1335443) (lf 954858787842981934) (lf 1335443) (lf 1335443)) (node (lf 1098981675520925874) (lf 1135039062794535012) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 136353804878024) (lf 120955809267726) (lf 136353804878024) (lf 136353804878024)) (lf 140204578824415)) (node (node (lf 1712269) (lf 1035935129564659776) (lf 1712269) (lf 1712269)) (node (lf 4362575925) (lf 1112510068198965328) (lf 4362575925) (lf 4362575925)) (node (lf 15504023779) (lf 8781650059574266019860) (lf 15504023779) (lf 15504023779)) (lf 3424537)) (node (node (lf 15944730714125) (lf 138547794247776) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 8781496930589865377800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503584176538450182222) (lf 1153035862406725668) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3539297)) (node (node (lf 3154452519) (lf 9372062967922403770396) (lf 3154452519) (lf 3154452519)) (node (lf 6375989263) (lf 107761535320076) (lf 6375989263) (lf 6375989263)) (node (lf 2089207) (lf 8781713136357328388164) (lf 2089207) (lf 2089207)) (lf 109964250284060))) (node (node (node (lf 10000343173) (lf 109963243511860) (lf 10000343173) (lf 10000343173)) (node (lf 1564823) (lf 1112497969007476748) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 8191246159524894654478) (lf 14698569883) (lf 14698569883)) (lf 70926889394241)) (node (node (lf 117110136283283) (lf 125357748936804) (lf 117110136283283) (lf 117110136283283)) (node (lf 139101174472861) (lf 8190984947447971807240) (lf 139101174472861) (lf 139101174472861)) (node (lf 129757741859012) (lf 130852219371546) (lf 129757741859012) (lf 129757741859012)) (lf 3424567)) (node (node (lf 103914386186389) (lf 1117019164512288870) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466154191170060422) (lf 9445732839631948070920) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303419363537) (lf 129754989428796) (lf 141303419363537) (lf 141303419363537)) (lf 3506553)) (node (node (lf 31338833158153) (lf 1117002670025932840) (lf 31338833158153) (lf 31338833158153)) (node (lf 184724396580942) (lf 8191237151226128269324) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980599019) (lf 9445795936206219739228) (lf 16980599019) (lf 16980599019)) (lf 756691608145297438))) (node (node (node (lf 11208351879) (lf 1144021519816441908) (lf 11208351879) (lf 11208351879)) (node (lf 8120639513) (lf 107764152565796) (lf 8120639513) (lf 8120639513)) (node (lf 995415378645057692) (lf 8117261028144852451348) (lf 995415378645057692) (lf 995415378645057692)) (lf 1157564759124410560)) (node (node (lf 14429659287) (lf 1035944471856726100) (lf 14429659287) (lf 14429659287)) (node (lf 8523341871) (lf 7305577260705321746440) (lf 8523341871) (lf 8523341871)) (node (lf 6913040425) (lf 8781641055673546145818) (lf 6913040425) (lf 6913040425)) (lf 3195205)) (node (node (lf 52228882882575) (lf 900812294651707416) (lf 52228882882575) (lf 52228882882575)) (node (lf 1794253) (lf 5682263784414951669772) (lf 1794253) (lf 1794253)) (node (lf 2023603) (lf 120960238452816) (lf 2023603) (lf 2023603)) (lf 878294296514854936)) (node (node (lf 7315169293) (lf 9297996781644673400884) (lf 7315169293) (lf 7315169293)) (node (lf 12544308438262509879364) (lf 8781641047976964751372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141304224768237) (lf 783718703467708456)))) (node (node (node (node (lf 1106053) (lf 131954482937896) (lf 1106053) (lf 1106053)) (node (lf 1532083) (lf 1144039663100477540) (lf 1532083) (lf 1532083)) (node (lf 14430036119) (lf 882783596853886990) (lf 14430036119) (lf 14430036119)) (lf 9335178535360133824700)) (node (node (lf 1206980094170578948) (lf 1144021520219095098) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1126004372998078618) (lf 990899676335603763) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144036915261587614) (lf 140747421515796) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3260685)) (node (node (lf 1515673) (lf 1135024766928781398) (lf 1515673) (lf 1515673)) (node (lf 17248559289) (lf 103363220307976) (lf 17248559289) (lf 17248559289)) (node (lf 132507057873125) (lf 1062957271447273508) (lf 132507057873125) (lf 132507057873125)) (lf 3359063)) (node (node (lf 1581213) (lf 7084360458003596869660) (lf 1581213) (lf 1581213)) (node (lf 14832738445) (lf 8781343810401557757964) (lf 14832738445) (lf 14832738445)) (node (lf 16712114357) (lf 8117459212916736180292) (lf 16712114357) (lf 16712114357)) (lf 1135014318682636312))) (node (node (node (lf 1089541) (lf 1026916381881040942) (lf 1089541) (lf 1089541)) (node (lf 466967) (lf 98415417786376) (lf 466967) (lf 466967)) (node (lf 136353670561944) (lf 140747018862606) (lf 136353670561944) (lf 136353670561944)) (lf 9445881521099733975230)) (node (node (lf 82814444134824463330082835) (lf 1116999922857476160) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8389140541) (lf 1153057309192093790) (lf 8389140541) (lf 8389140541)) (node (lf 15772442787) (lf 882790193923653658) (lf 15772442787) (lf 15772442787)) (lf 3195163)) (node (node (lf 51129237069837) (lf 1035953267949748324) (lf 51129237069837) (lf 51129237069837)) (node (lf 8412634141899923931268) (lf 8707745983091911983112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203907735783) (lf 1153042459476590628) (lf 140203907735783) (lf 140203907735783)) (lf 3195245)) (node (node (lf 11745435815) (lf 783718700582027304) (lf 11745435815) (lf 11745435815)) (node (lf 16040730831) (lf 122055186694156) (lf 16040730831) (lf 16040730831)) (node (lf 13872528070710259515448) (lf 9445669823322025230406) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107212853477404))) (node (node (node (lf 13221666949) (lf 98965375418420) (lf 13221666949) (lf 13221666949)) (node (lf 2023575) (lf 1112503466565697548) (lf 2023575) (lf 2023575)) (node (lf 51133398294557) (lf 8191345238716696985614) (lf 51133398294557) (lf 51133398294557)) (lf 141304359002361)) (node (node (lf 117110136348821) (lf 16107765955) (lf 117110136348821) (lf 117110136348821)) (node (lf 9298023808194401697948) (lf 5460875831733246869512) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 8191201130125690634266) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 12684861589) (lf 136355549110392) (lf 12684861589) (lf 12684861589)) (node (lf 14027399367) (lf 5682236762817187397644) (lf 14027399367) (lf 14027399367)) (node (lf 1153054011731837136) (lf 114362363281476) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3375485)) (node (node (lf 12349415590) (lf 1116985074618466344) (lf 12349415590) (lf 12349415590)) (node (lf 1080978823360118984) (lf 7674737324360576057356) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114816731) (lf 109964250300446))) (node (node (node (lf 1122313) (lf 109964250529850) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 135803645329444) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616360984732) (lf 882786895388770324) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3162371)) (node (node (lf 14429642887) (lf 1117009265149542484) (lf 14429642887) (lf 14429642887)) (node (lf 12953575583) (lf 84671522357256) (lf 12953575583) (lf 12953575583)) (node (lf 197918938923048) (lf 13959299108) (lf 197918938923048) (lf 197918938923048)) (lf 3342661)) (node (node (lf 10671579279) (lf 1144024266716463128) (lf 10671579279) (lf 10671579279)) (node (lf 1794255) (lf 7231790286609372577804) (lf 1794255) (lf 1794255)) (node (lf 1859795) (lf 140751448047696) (lf 1859795) (lf 1859795)) (lf 878307490654584856)) (node (node (lf 131403384938639) (lf 131953475715124) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 8781713105571002810380) (lf 14295916693) (lf 14295916693)) (lf 139105067180221) (lf 878304193193394216)))) (node (node (node (node (lf 1597573) (lf 1135014319756378152) (lf 1597573) (lf 1597573)) (node (lf 33538661720085) (lf 139654084493438) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150809) (lf 999877188910350350) (lf 14430150809) (lf 14430150809)) (lf 115457138711704186634747998)) (node (node (lf 9961593105863866925062) (lf 954870336271843392) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35738222026781) (lf 1071964475467087940) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329681) (lf 7305793440084505690132) (lf 70925010329681) (lf 70925010329681)) (lf 3244303)) (node (node (lf 85232590957988797898440714) (lf 125357412614240) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1614019) (lf 120955406614536) (lf 1614019) (lf 1614019)) (node (lf 1135039063399416036) (lf 990900775847247908) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195229)) (node (node (lf 55528088969251) (lf 131951865102364) (lf 55528088969251) (lf 55528088969251)) (node (lf 5436465223) (lf 891789696731217932) (lf 5436465223) (lf 5436465223)) (node (lf 16443547861) (lf 9445624786226239815748) (lf 16443547861) (lf 16443547861)) (lf 756690508633669660))) (node (node (node (lf 4630585349) (lf 1116988374428614702) (lf 4630585349) (lf 4630585349)) (node (lf 1564857) (lf 1153057303420731400) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 8781496933888400261134) (lf 6376087579) (lf 6376087579)) (lf 70927023841401)) (node (node (lf 1220629) (lf 1144021520621748288) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 5460866824533992112136) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 1062934181702828058) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 51131384569877) (lf 1117018061242564708) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027664488512300269574) (lf 8191246156226359771144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407411994799) (lf 1071986461069115428) (lf 131407411994799) (lf 131407411994799)) (lf 3359091)) (node (node (lf 15503581351) (lf 900818892795314216) (lf 15503581351) (lf 15503581351)) (node (lf 16040845519) (lf 7231970430594467725324) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284664) (lf 9445804931310846591046) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 131951865454620))) (node (node (node (lf 4764803079) (lf 1035926879670681652) (lf 4764803079) (lf 4764803079)) (node (lf 3825639465) (lf 1153057303823384590) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 9445732842930482954254) (lf 68725718556701) (lf 68725718556701)) (lf 141304358969537)) (node (node (lf 7822230220957885309074) (lf 138551888470140) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362592315) (lf 7231763262812585050120) (lf 4362592315) (lf 4362592315)) (node (lf 131407143526599) (lf 9445615755937240875034) (lf 131407143526599) (lf 131407143526599)) (lf 3350935)) (node (node (lf 14832607389) (lf 139654083993726) (lf 14832607389) (lf 14832607389)) (node (lf 14027399305) (lf 7231763265011608305676) (lf 14027399305) (lf 14027399305)) (node (lf 958547) (lf 130855037943876) (lf 958547) (lf 958547)) (lf 3359103)) (node (node (lf 499749) (lf 1144046258022760488) (lf 499749) (lf 499749)) (node (lf 14698602707) (lf 8781541968785162420236) (lf 14698602707) (lf 14698602707)) (lf 2072701) (lf 1026907585788018718))) (node (node (node (lf 1188972293469052934) (lf 102263910301754) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12416524441) (lf 130849870561316) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 999880487445233684) (lf 69825498701855) (lf 69825498701855)) (lf 3416479)) (node (node (lf 1261021641035644936) (lf 1144030862913814612) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17114325179) (lf 7674539163777948139528) (lf 17114325179) (lf 17114325179)) (node (lf 7449976939) (lf 15972810788) (lf 7449976939) (lf 7449976939)) (lf 3293511)) (node (node (lf 12819095695) (lf 6198817663272125448220) (lf 12819095695) (lf 12819095695)) (node (lf 1925315) (lf 8191020978444014092300) (lf 1925315) (lf 1925315)) (node (lf 8389599349) (lf 129757271130206) (lf 8389599349) (lf 8389599349)) (lf 963877532842246168)) (node (node (lf 130853629116558) (lf 131954818678848) (lf 130853629116558) (lf 130853629116558)) (node (lf 16443416773) (lf 81373390077966) (lf 16443416773) (lf 16443416773)) (lf 141304224719037) (lf 109964250382376)))) (node (node (node (node (lf 1597575) (lf 864786795295408174) (lf 1597575) (lf 1597575)) (node (lf 93091568007182266614972436) (lf 136355548954720) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852233) (lf 103363622961166) (lf 16711852233) (lf 16711852233)) (lf 141304358985951)) (node (node (lf 1171597) (lf 107215269396544) (lf 1171597) (lf 1171597)) (node (lf 68723570860085) (lf 936857586157355078) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337444088922192) (lf 8117504222524730900500) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3391763)) (node (node (lf 8043492070650799079562) (lf 16107266144) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 140746616209416) (lf 1613893) (lf 1613893)) (node (lf 1135039063399366860) (lf 1153030364848504868) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3318163)) (node (node (lf 55528894308389) (lf 1080989265364287516) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989319) (lf 1062926485121433612) (lf 6375989319) (lf 6375989319)) (node (lf 1040503) (lf 8781641078763290329156) (lf 1040503) (lf 1040503)) (lf 837755301926486044))) (node (node (node (lf 2483200005) (lf 837768496066019380) (lf 2483200005) (lf 2483200005)) (node (lf 1564851) (lf 16577036300) (lf 1564851) (lf 1564851)) (node (lf 14832853147) (lf 8707745986390446866446) (lf 14832853147) (lf 14832853147)) (lf 70927023808577)) (node (node (lf 46731190542357) (lf 117661167542358) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100906021045) (lf 7231754255613330292744) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681093) (lf 107762474844186) (lf 130307497681093) (lf 130307497681093)) (lf 3506485)) (node (node (lf 10537361549) (lf 1144039659006836836) (lf 10537361549) (lf 10537361549)) (node (lf 127007083520135) (lf 8781641045777941495816) (lf 127007083520135) (lf 127007083520135)) (node (lf 9372026984762365821102) (lf 108864268189756) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3375481)) (node (node (lf 22542605918217) (lf 109962437853224) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 8781496932788888633356) (lf 1712209) (lf 1712209)) (node (lf 8523833435) (lf 9445804936808404729936) (lf 8523833435) (lf 8523833435)) (lf 1134992877333479452))) (node (node (node (lf 10134560903) (lf 1116999922052169780) (lf 10134560903) (lf 10134560903)) (node (lf 4362543129) (lf 1153057304226037780) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 84672327663636) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224686273)) (node (node (lf 1237015) (lf 116557561462868) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 666607514057605128) (lf 4228341807) (lf 4228341807)) (node (lf 1108012517094375590) (lf 8191291202118238208026) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506497)) (node (node (lf 121508719730829) (lf 1144050654123114616) (lf 121508719730829) (lf 121508719730829)) (node (lf 876635) (lf 8190993956846249820172) (lf 876635) (lf 876635)) (node (lf 2007267) (lf 122059079008326) (lf 2007267) (lf 2007267)) (lf 3539327)) (node (node (lf 892989) (lf 1144024268192858158) (lf 892989) (lf 892989)) (node (lf 1744981) (lf 8781587004781436207116) (lf 1744981) (lf 1744981)) (lf 70926889361469) (lf 1134993976845107230))) (node (node (node (lf 7379454317793297612932) (lf 1035935129162006586) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11585104751533025091634) (lf 16577708126) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105785658228184424664121374) (lf 103364025614356) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178761)) (node (node (lf 1261038683667202056) (lf 1026938372113596502) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9371810785588751483038) (lf 882780298319003656) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040960235) (lf 990895278289027108) (lf 16040960235) (lf 16040960235)) (lf 3178833)) (node (node (lf 8191210140077751713934) (lf 8486258964412544385052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8634058124478226382986) (lf 693631310845132812) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8389566565) (lf 7305793462074738245692) (lf 8389566565) (lf 8389566565)) (lf 1026927927625547800)) (node (node (lf 385065) (lf 1144046259633373248) (lf 385065) (lf 385065)) (node (lf 9003002017000365523092) (lf 8191020979543525720078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664527069) (lf 963877533915988008))))) (node (node (node (node (node (lf 155655) (lf 1035920282600914984) (lf 155655) (lf 155655)) (node (lf 434227) (lf 1035953272043389028) (lf 434227) (lf 434227)) (node (lf 14430134471) (lf 7305604285601620901902) (lf 14430134471) (lf 14430134471)) (lf 9445872513900345131196)) (node (node (lf 1171595) (lf 1135009370007896122) (lf 1171595) (lf 1171595)) (node (lf 1126004373065261234) (lf 1112519962461585468) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1004422578034032798) (lf 122055723565076) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178765)) (node (node (lf 1253525) (lf 1117010364661170262) (lf 1253525) (lf 1253525)) (node (lf 17248559295) (lf 1062924286098178056) (lf 17248559295) (lf 17248559295)) (node (lf 1941613) (lf 936856480001851428) (lf 1941613) (lf 1941613)) (lf 3342673)) (node (node (lf 1581215) (lf 783712103512260636) (lf 1581215) (lf 1581215)) (node (lf 15906480325) (lf 8117261023746805940236) (lf 15906480325) (lf 15906480325)) (node (lf 16980582645) (lf 8117459208518689669180) (lf 16980582645) (lf 16980582645)) (lf 1116976279800709144))) (node (node (node (lf 1597587) (lf 963865987097739310) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759956) (lf 1144050660901109880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117661972889752) (lf 122055320911886) (lf 117661972889752) (lf 117661972889752)) (lf 140203773386943)) (node (node (lf 1712265) (lf 131954281373760) (lf 1712265) (lf 1712265)) (node (lf 35738221977629) (lf 1112511167710609488) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 9445732846229017837588) (lf 15772459235) (lf 15772459235)) (lf 3490073)) (node (node (lf 33537051025429) (lf 138551552344160) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377215173) (lf 7305793433487435923464) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503516619794991923246) (lf 999920069864292388) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3211625)) (node (node (lf 6912548903) (lf 1080959578684112926) (lf 6912548903) (lf 6912548903)) (node (lf 7449731087) (lf 108861046964236) (lf 7449731087) (lf 7449731087)) (node (lf 2023655) (lf 8117504250012521594950) (lf 2023655) (lf 2023655)) (lf 954870333855924252))) (node (node (node (lf 13221568645) (lf 109964250480692) (lf 13221568645) (lf 13221568645)) (node (lf 2023615) (lf 936825693676134412) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 8781541969884674048014) (lf 16846119067) (lf 16846119067)) (lf 70926620958785)) (node (node (lf 99516339658901) (lf 126457260105830) (lf 99516339658901) (lf 99516339658901)) (node (lf 139100905971869) (lf 8707493781512778776584) (lf 139100905971869) (lf 139100905971869)) (node (lf 134155788370116) (lf 140747824168986) (lf 134155788370116) (lf 134155788370116)) (lf 3506487)) (node (node (lf 121506572230805) (lf 1135033559263707238) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 9445795890026731372552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141303419347153) (lf 130854501072956) (lf 141303419347153) (lf 141303419347153)) (lf 3539321)) (node (node (lf 2751766537) (lf 1135017068535447592) (lf 2751766537) (lf 2751766537)) (node (lf 22549364817) (lf 8707745985290935238668) (lf 22549364817) (lf 22549364817)) (node (lf 16980599003) (lf 9445804952201567518828) (lf 16980599003) (lf 16980599003)) (lf 878294296917508126))) (node (node (node (lf 13355835527) (lf 864793392365174842) (lf 13355835527) (lf 13355835527)) (node (lf 12953526453) (lf 135802839924772) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703452) (lf 9445426601454356086804) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1157564759124345024)) (node (node (lf 10671546515) (lf 1035944475614822484) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 8191020976244990836744) (lf 8523341855) (lf 8523341855)) (node (lf 8121016361) (lf 12616957988) (lf 8121016361) (lf 8121016361)) (lf 3227973)) (node (node (lf 52231030431759) (lf 756688306724732952) (lf 52231030431759) (lf 52231030431759)) (node (lf 1925325) (lf 666609713080860684) (lf 1925325) (lf 1925325)) (node (lf 2056419) (lf 122059750096976) (lf 2056419) (lf 2056419)) (lf 878300893584719896)) (node (node (lf 7315365901) (lf 864790090944610356) (lf 7315365901) (lf 7315365901)) (node (lf 12544308438262509879316) (lf 9445723834631716569100) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141304224768221) (lf 810740301231980584)))) (node (node (node (node (lf 1138821) (lf 1116985075893731368) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 131956832010342) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 891790796242845710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872510601273245884)) (node (node (lf 918820095354028164) (lf 109964048818240) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1548349) (lf 990899682174271556) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 7231970434992514236436) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326221)) (node (node (lf 1269787) (lf 1144031962425442390) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151800) (lf 107761266884616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104396091627) (lf 1071964470836232228) (lf 139104396091627) (lf 139104396091627)) (lf 3408215)) (node (node (lf 1581209) (lf 7084387479601361141788) (lf 1581209) (lf 1581209)) (node (lf 15906480269) (lf 9395535884) (lf 15906480269) (lf 15906480269)) (node (lf 16980549861) (lf 8191246189211708604484) (lf 16980549861) (lf 16980549861)) (lf 1143997877564981272))) (node (node (node (lf 872488965) (lf 1035923581135798318) (lf 872488965) (lf 872488965)) (node (lf 516119) (lf 12013600776) (lf 516119) (lf 516119)) (node (lf 1794139) (lf 7231970431693979353102) (lf 1794139) (lf 1794139)) (lf 9445881518900173848766)) (node (node (lf 10403094675) (lf 1135012668542779456) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 1153057310131617900) (lf 68723839311901) (lf 68723839311901)) (node (lf 8634112179769926238370) (lf 891797393312612378) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490077)) (node (node (lf 51131384569883) (lf 1035953271707844708) (lf 51131384569883) (lf 51131384569883)) (node (lf 8412670170696942895236) (lf 9445615746041636225032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507192058031) (lf 1062971565098647588) (lf 132507192058031) (lf 132507192058031)) (lf 3309933)) (node (node (lf 11342766215) (lf 8412499016312405999656) (lf 11342766215) (lf 11342766215)) (node (lf 14966972615) (lf 129751768203276) (lf 14966972615) (lf 14966972615)) (node (lf 17249018101) (lf 8781641079862801956934) (lf 17249018101) (lf 17249018101)) (lf 1026906486276390940))) (node (node (node (lf 1105927) (lf 107214464090164) (lf 1105927) (lf 1105927)) (node (lf 9076653869361316282518) (lf 1112518859728715788) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057749) (lf 8781641049076476379150) (lf 68725987057749) (lf 68725987057749)) (lf 141304359002353)) (node (node (lf 117110136283269) (lf 136352864755832) (lf 117110136283269) (lf 117110136283269)) (node (lf 1135012671898730652) (lf 639585916293333000) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6913024071) (lf 8781496940485470027802) (lf 6913024071) (lf 6913024071)) (lf 3440955)) (node (node (lf 14832345237) (lf 136355549569144) (lf 14832345237) (lf 14832345237)) (node (lf 13490512009) (lf 639588115316588556) (lf 13490512009) (lf 13490512009)) (node (lf 140753663541456) (lf 120959433146436) (lf 140753663541456) (lf 140753663541456)) (lf 3391869)) (node (node (lf 11342758024) (lf 1134999473396383784) (lf 11342758024) (lf 11342758024)) (node (lf 5839167571) (lf 8117459182130410602508) (lf 5839167571) (lf 5839167571)) (lf 17114816699) (lf 963877533244899358))) (node (node (node (lf 9740061028098481635332) (lf 954865384912748602) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953526441) (lf 135804450734116) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 891794094777729044) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 7895918115861830975622) (lf 1117009268907638868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114341567) (lf 6936669400828223897608) (lf 17114341567) (lf 17114341567)) (node (lf 197920146898984) (lf 14764703780) (lf 197920146898984) (lf 197920146898984)) (lf 3162439)) (node (node (lf 12819095707) (lf 131951596666904) (lf 12819095707) (lf 12819095707)) (node (lf 1925327) (lf 7305577262904345001996) (lf 1925327) (lf 1925327)) (node (lf 1859763) (lf 129757136912476) (lf 1859763) (lf 1859763)) (lf 109961364463640)) (node (node (lf 131404458745999) (lf 1080989266974900276) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804037) (lf 9445795892225754628108) (lf 14832804037) (lf 14832804037)) (lf 139105067049149) (lf 864783496760524840)))) (node (node (node (node (lf 1138823) (lf 1144006673658003496) (lf 1138823) (lf 1138823)) (node (lf 93089501971846011145191444) (lf 1144050658216755320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711868617) (lf 1062927584633061390) (lf 16711868617) (lf 16711868617)) (lf 115457138711704186634747966)) (node (node (lf 9961593105864873598986) (lf 963875882702389312) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 68723839311931) (lf 1112519962998456388) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313297) (lf 8117450179329202356244) (lf 70925010313297) (lf 70925010313297)) (lf 3260687)) (node (node (lf 102815008792731) (lf 126453166162016) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630403) (lf 122054918258696) (lf 1630403) (lf 1630403)) (node (lf 1080994218402152652) (lf 999907975236206628) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3277149)) (node (node (lf 6778298403) (lf 1116978477548699676) (lf 6778298403) (lf 6778298403)) (node (lf 6376005711) (lf 936825693676011532) (lf 6376005711) (lf 6376005711)) (node (lf 16443547829) (lf 9445669822222513602628) (lf 16443547829) (lf 16443547829)) (lf 878294296783290396))) (node (node (node (lf 1409392645) (lf 1116999921649516590) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 1112467182681440268) (lf 1515687) (lf 1515687)) (node (lf 14967087323) (lf 7305793436785970806798) (lf 14967087323) (lf 14967087323)) (lf 70927023841377)) (node (node (lf 15944596496403) (lf 116561655455828) (lf 15944596496403) (lf 15944596496403)) (node (lf 8389107741) (lf 5682227753418909384712) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 1071941381091786778) (lf 7315693605) (lf 7315693605)) (lf 3309873)) (node (node (lf 51131384569869) (lf 1117018065000661092) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736546106338197510) (lf 9445624753240890982408) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203773452463) (lf 1153051255569743908) (lf 140203773452463) (lf 140203773452463)) (lf 3391859)) (node (node (lf 15503515783) (lf 810740298346299432) (lf 15503515783) (lf 15503515783)) (node (lf 14966972559) (lf 7305757406889440149516) (lf 14966972559) (lf 14966972559)) (node (lf 2056315) (lf 8781641085360360095824) (lf 2056315) (lf 2056315)) (lf 131954482839580))) (node (node (node (lf 1543626759) (lf 1035935128759353396) (lf 1543626759) (lf 1543626759)) (node (lf 3825639449) (lf 12013699092) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861204) (lf 9445795893325266255886) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358904001)) (node (node (lf 7822230218758660702340) (lf 139651399639166) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592303) (lf 8117206978352254140424) (lf 4362592303) (lf 4362592303)) (node (lf 131407143297191) (lf 7674737332057157451802) (lf 131407143297191) (lf 131407143297191)) (lf 3375425)) (node (node (lf 103914386137229) (lf 139654084452478) (lf 103914386137229) (lf 103914386137229)) (node (lf 936859236700815496) (lf 7305550241306580729868) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 111830139851395718072385586) (lf 140750642741316) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3383707)) (node (node (lf 303117) (lf 1080969475362652206) (lf 303117) (lf 303117)) (node (lf 14430134419) (lf 9445624755439914237964) (lf 14430134419) (lf 14430134419)) (lf 70926889607261) (lf 1035935127282958366))) (node (node (node (lf 1188972293469052932) (lf 107214866743354) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16711622825) (lf 140754065293348) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 1062930883167944724) (lf 69825364418591) (lf 69825364418591)) (lf 3514795)) (node (node (lf 1261038683667218452) (lf 1144030866671910996) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12819226783) (lf 9445426594857286320136) (lf 12819226783) (lf 12819226783)) (node (lf 7449960547) (lf 17180917796) (lf 7449960547) (lf 7449960547)) (lf 3162443)) (node (node (lf 14966579343) (lf 900812294920142876) (lf 14966579343) (lf 14966579343)) (node (lf 1925339) (lf 8707529812508821061644) (lf 1925339) (lf 1925339)) (node (lf 8121131109) (lf 130856782774366) (lf 8121131109) (lf 8121131109)) (lf 83572212629528)) (node (node (lf 130854635823246) (lf 1144024269400817728) (lf 130854635823246) (lf 130854635823246)) (node (lf 14295802005) (lf 6936642382528994508814) (lf 14295802005) (lf 14295802005)) (lf 141304224653533) (lf 954855489308098600)))) (node (node (node (node (lf 1204363) (lf 878307492130979886) (lf 1204363) (lf 1204363)) (node (lf 103916265447573) (lf 138554572243040) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295834777) (lf 107761669537806) (lf 14295834777) (lf 14295834777)) (lf 141304358887647)) (node (node (lf 1171593) (lf 1026926277485690944) (lf 1171593) (lf 1171593)) (node (lf 4094124061) (lf 1153030368271532102) (lf 4094124061) (lf 4094124061)) (node (lf 1585337444088905808) (lf 8781587009179482718228) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3277077)) (node (node (lf 8043618172539944263818) (lf 16107724896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1459221260487139394) (lf 7231970428395444469768) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1957999) (lf 990906273405468708) (lf 1957999) (lf 1957999)) (lf 3375457)) (node (node (lf 6778429477) (lf 9150611967044938924060) (lf 6778429477) (lf 6778429477)) (node (lf 7449731143) (lf 1071933684510392332) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 9445723865418042146884) (lf 974951) (lf 974951)) (lf 864776899690758172))) (node (node (node (lf 4630683653) (lf 878304193998700596) (lf 4630683653) (lf 4630683653)) (node (lf 1466535) (lf 891789696731340812) (lf 1466535) (lf 1466535)) (node (lf 14967070931) (lf 8781532962685419290638) (lf 14967070931) (lf 14967070931)) (lf 70927023611969)) (node (node (lf 46732801155093) (lf 13422911584) (lf 46732801155093) (lf 46732801155093)) (node (lf 139100906021021) (lf 7305541231908302716936) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081079493) (lf 114359544709146) (lf 134706081079493) (lf 134706081079493)) (lf 3522869)) (node (node (lf 12684861595) (lf 1144039662764933220) (lf 12684861595) (lf 12684861595)) (node (lf 8486466157489772093634) (lf 9445723832432693313544) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9372022478413690945710) (lf 114361826410556) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3408249)) (node (node (lf 2751782921) (lf 1026930677478359080) (lf 2751782921) (lf 2751782921)) (node (lf 184724396580942) (lf 7305793435686459179020) (lf 184724396580942) (lf 184724396580942)) (node (lf 8523833403) (lf 8707863122861712195676) (lf 8523833403) (lf 8523833403)) (lf 1135014318951071772))) (node (node (node (lf 11208302727) (lf 1135006071473012788) (lf 11208302727) (lf 11208302727)) (node (lf 8120705081) (lf 417828) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766869) (lf 6936669407425293664276) (lf 139103053766869) (lf 139103053766869)) (lf 141303956250817)) (node (node (lf 2080579607) (lf 116561319559252) (lf 2080579607) (lf 2080579607)) (node (lf 4228341791) (lf 81372987424776) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720617126) (lf 8781587012478017601562) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522881)) (node (node (lf 8117414155484147122316) (lf 1144050657881211000) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328519692063621130) (lf 8707502790911056789516) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007251) (lf 129755660517446) (lf 2007251) (lf 2007251)) (lf 3309953)) (node (node (lf 892941) (lf 131953073061934) (lf 892941) (lf 892941)) (node (lf 51132995625029) (lf 9445669791436188024844) (lf 51132995625029) (lf 51132995625029)) (lf 68727329366109) (lf 1135014319085289502))) (node (node (node (lf 106507) (lf 131953878720570) (lf 106507) (lf 106507)) (node (lf 94905178124558541550665754) (lf 15972810803) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424395685918) (lf 107762072190996) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211529)) (node (node (lf 10268893333) (lf 1035945571368353878) (lf 10268893333) (lf 10268893333)) (node (lf 1581121) (lf 891787497707962376) (lf 1581121) (lf 1581121)) (node (lf 15906726115) (lf 999902477677985828) (lf 15906726115) (lf 15906726115)) (lf 3211601)) (node (node (lf 1302685) (lf 9150341751067296202780) (lf 1302685) (lf 1302685)) (node (lf 14027432133) (lf 6936669403027247153164) (lf 14027432133) (lf 14027432133)) (node (lf 8389566549) (lf 8117450201319434911804) (lf 8389566549) (lf 8389566549)) (lf 1035911486507892760)) (node (node (lf 532527) (lf 1144030867007455316) (lf 532527) (lf 532527)) (node (lf 1761367) (lf 9445399576558056931342) (lf 1761367) (lf 1761367)) (lf 139104664527037) (lf 92368305651752))))) (node (node (node (node (node (lf 286727) (lf 1035935127954047016) (lf 286727) (lf 286727)) (node (lf 483379) (lf 131956697792612) (lf 483379) (lf 483379)) (node (lf 14967038151) (lf 9529753614) (lf 14967038151) (lf 14967038151)) (lf 9445872513900345000124)) (node (node (lf 1269899) (lf 1135014320964337722) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 1112497972765573188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144036915530088606) (lf 129752305074196) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3195149)) (node (node (lf 10268876937) (lf 1117010368419266646) (lf 10268876937) (lf 10268876937)) (node (lf 12953559225) (lf 1071931485487136776) (lf 12953559225) (lf 12953559225)) (node (lf 8389501029) (lf 990899676335603748) (lf 8389501029) (lf 8389501029)) (lf 3375445)) (node (node (lf 1286297) (lf 9371729701549977747484) (lf 1286297) (lf 1286297)) (node (lf 13758931085) (lf 8191048000041778364428) (lf 13758931085) (lf 13758931085)) (node (lf 16712114405) (lf 8781541995173441486908) (lf 16712114405) (lf 16712114405)) (lf 1116999920173121560))) (node (node (node (lf 1597603) (lf 95666840535086) (lf 1597603) (lf 1597603)) (node (lf 1098979476296319124) (lf 1144052859924365436) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136353804877976) (lf 129751902421006) (lf 136353804877976) (lf 136353804877976)) (lf 9445881521099734106334)) (node (node (lf 114358739894408) (lf 131954483134528) (lf 114358739894408) (lf 114358739894408)) (node (lf 68723839311925) (lf 1062963873282097232) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 10335059994) (lf 15772475619) (lf 15772475619)) (lf 3522841)) (node (node (lf 51129237069845) (lf 139647305891936) (lf 51129237069845) (lf 51129237069845)) (node (lf 8412670172896167502018) (lf 8117450172732132589576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503584176538449985582) (lf 1062970465587003428) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3309929)) (node (node (lf 6912598055) (lf 1144024267119116318) (lf 6912598055) (lf 6912598055)) (node (lf 14027448519) (lf 114358605185036) (lf 14027448519) (lf 14027448519)) (node (lf 2023639) (lf 8191291226307494019142) (lf 2023639) (lf 2023639)) (lf 963877533110681628))) (node (node (node (lf 10000375941) (lf 954870335466537012) (lf 10000375941) (lf 10000375941)) (node (lf 1368215) (lf 936847138179645452) (lf 1368215) (lf 1368215)) (node (lf 9224371956933029675162) (lf 9445624756539425865742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14167680482238421270592)) (node (node (lf 117108525703317) (lf 126457260564582) (lf 117108525703317) (lf 117108525703317)) (node (lf 864795044787683484) (lf 8781280757807751200776) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1099008066820260036) (lf 7305757414586021543962) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522871)) (node (node (lf 121508719730843) (lf 1135033563021803622) (lf 121508719730843) (lf 121508719730843)) (node (lf 13490512069) (lf 9445804897225986129928) (lf 13490512069) (lf 13490512069)) (node (lf 140753663541484) (lf 140750105870396) (lf 140753663541484) (lf 140753663541484)) (lf 3187075)) (node (node (lf 335881) (lf 1144024267790204968) (lf 335881) (lf 335881)) (node (lf 16174948557) (lf 8781532961585907662860) (lf 16174948557) (lf 16174948557)) (lf 16980598971) (lf 837756401438113822))) (node (node (node (lf 13355901063) (lf 878307492936286266) (lf 13355901063) (lf 13355901063)) (node (lf 12416622761) (lf 135802974158884) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763637916) (lf 9932406804) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 1157564758855909568)) (node (node (lf 14429642899) (lf 131955623551060) (lf 14429642899) (lf 14429642899)) (node (lf 12953575611) (lf 8781316786604770230280) (lf 12953575611) (lf 12953575611)) (node (lf 8120999977) (lf 13153894436) (lf 8120999977) (lf 8120999977)) (lf 3260741)) (node (node (lf 10551960982613777399830) (lf 1080959578281459736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1679499) (lf 81373255860236) (lf 1679499) (lf 1679499)) (node (lf 2056403) (lf 129756331606096) (lf 2056403) (lf 2056403)) (lf 837753102903230488)) (node (node (lf 1433647) (lf 9298023803242437673012) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 8781650055176219508748) (lf 14832804051) (lf 14832804051)) (lf 141304224768189) (lf 878300894658461736)))) (node (node (node (node (lf 1204357) (lf 1116999921246863400) (lf 1204357) (lf 1204357)) (node (lf 1466515) (lf 1117019164847833190) (lf 1466515) (lf 1466515)) (node (lf 14430150857) (lf 936826793187639310) (lf 14430150857) (lf 14430150857)) (lf 2089087)) (node (node (lf 1171471) (lf 109964250579008) (lf 1171471) (lf 1171471)) (node (lf 35738222026805) (lf 1112511166905303108) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 7305757411287486660628) (lf 53332690051153) (lf 53332690051153)) (lf 3162383)) (node (node (lf 32437673631771) (lf 1144031966183538774) (lf 32437673631771) (lf 32437673631771)) (node (lf 565315) (lf 108860778528776) (lf 565315) (lf 565315)) (node (lf 139104396091621) (lf 1153029265336860708) (lf 139104396091621) (lf 139104396091621)) (lf 3424599)) (node (node (lf 105563720745112) (lf 1144024266984898588) (lf 105563720745112) (lf 105563720745112)) (node (lf 8707854109071898083468) (lf 846753699786424332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549845) (lf 8707755023276515573828) (lf 16980549845) (lf 16980549845)) (lf 1144021517937393688))) (node (node (node (lf 1409359877) (lf 131953073414190) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123072213014) (lf 1112519958971924488) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 7305757407988951777294) (lf 6376104027) (lf 6376104027)) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 1135014321366990912) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 1153052358504087662) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 990876586591158298) (lf 1876069) (lf 1876069)) (lf 3440927)) (node (node (lf 33537050976269) (lf 131956697292900) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172895966150788) (lf 7674737322161552801800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735759) (lf 1071978764487606308) (lf 140203907735759) (lf 140203907735759)) (lf 3285391)) (node (node (lf 15503532199) (lf 8486285992607378423848) (lf 15503532199) (lf 15503532199)) (node (lf 16040714439) (lf 130851279847436) (lf 16040714439) (lf 16040714439)) (node (lf 16712114361) (lf 8781650087062056714310) (lf 16712114361) (lf 16712114361)) (lf 1026927927893983260))) (node (node (node (lf 1006706695) (lf 1026919680415924276) (lf 1006706695) (lf 1006706695)) (node (lf 1515577) (lf 1112519959240359948) (lf 1515577) (lf 1515577)) (node (lf 53332555767837) (lf 8707863079980758712334) (lf 53332555767837) (lf 53332555767837)) (lf 141304359002305)) (node (node (lf 6641530511650192507012) (lf 136352865214584) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1135011022429913244) (lf 78074452492296) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7449927751) (lf 7305793443383040573466) (lf 7449927751) (lf 7449927751)) (lf 3506491)) (node (node (lf 12684861581) (lf 138554572365948) (lf 12684861581) (lf 12684861581)) (node (lf 14027399365) (lf 78074720927756) (lf 14027399365) (lf 14027399365)) (node (lf 140753663525072) (lf 122058944790596) (lf 140753663525072) (lf 140753663525072)) (lf 3416479)) (node (node (lf 101166412513416) (lf 1144006672785342504) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430150867) (lf 8191246158425383026700) (lf 14430150867) (lf 14430150867)) (lf 16846119099) (lf 86870747512862))) (node (node (node (lf 1188963496369373188) (lf 963872584167505978) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12953526425) (lf 135804584968228) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 936830091722522644) (lf 69825498701911) (lf 69825498701911)) (lf 3227907)) (node (node (lf 1253401) (lf 1135023663659057236) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 7231817306008113594376) (lf 12819325103) (lf 12819325103)) (node (lf 197920146882600) (lf 14898937892) (lf 197920146882600) (lf 197920146882600)) (lf 3211591)) (node (node (lf 14966579355) (lf 1080989265095852056) (lf 14966579355) (lf 14966579355)) (node (lf 1695883) (lf 7674512144379207122956) (lf 1695883) (lf 1695883)) (node (lf 9224480056518695862450) (lf 130856648556636) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 109964250251288)) (node (node (lf 104465350049934) (lf 1144046258828066868) (lf 104465350049934) (lf 104465350049934)) (node (lf 16443482325) (lf 9445804899425009385484) (lf 16443482325) (lf 16443482325)) (lf 141304224719085) (lf 878307491728326696)))) (node (node (node (node (lf 1204359) (lf 1144021519011135528) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337380) (lf 1144052857240010876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430052505) (lf 1071934784022020110) (lf 14430052505) (lf 14430052505)) (lf 115457138711704186634616894)) (node (node (lf 11745353871) (lf 963877535526600768) (lf 11745353871) (lf 11745353871)) (node (lf 4094124085) (lf 1153029268759904324) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457348688) (lf 9445615752638705991700) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293455)) (node (node (lf 120409073901723) (lf 126456924258400) (lf 120409073901723) (lf 120409073901723)) (node (lf 1728707) (lf 129751499767816) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416012) (lf 1062958370958917668) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3162463)) (node (node (lf 3557105701) (lf 1144000075715575836) (lf 3557105701) (lf 3557105701)) (node (lf 7449747535) (lf 990868890009763852) (lf 7449747535) (lf 7449747535)) (node (lf 16443416757) (lf 8191345268403510935620) (lf 16443416757) (lf 16443416757)) (lf 810733704162213916))) (node (node (node (lf 2483134469) (lf 1135002772938129454) (lf 2483134469) (lf 2483134469)) (node (lf 1515671) (lf 135799081566220) (lf 1515671) (lf 1515671)) (node (lf 14832853203) (lf 8117450176030667472910) (lf 14832853203) (lf 14832853203)) (lf 70927023841345)) (node (node (lf 46730922074131) (lf 116561655914580) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115557187765) (lf 630578717038575624) (lf 106115557187765) (lf 106115557187765)) (node (lf 6778560549) (lf 1153006175592415258) (lf 6778560549) (lf 6778560549)) (lf 3375413)) (node (node (lf 10478164998020038606868) (lf 1135032459752079460) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 98531217821735768159698950) (lf 8117504215927661133832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762366017742) (lf 1153052355081388068) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539315)) (node (node (lf 8486285992611741450374) (lf 900825489865179176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714383) (lf 8117414146134136815628) (lf 16040714383) (lf 16040714383)) (node (lf 8523849851) (lf 8781650092559614853200) (lf 8523849851) (lf 8523849851)) (lf 1116978478823964700))) (node (node (node (lf 2617368583) (lf 131953476067380) (lf 2617368583) (lf 2617368583)) (node (lf 8120639541) (lf 936847138716516372) (lf 8120639541) (lf 8120639541)) (node (lf 12839366271999406669852) (lf 9445804900524521013262) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304224751857)) (node (node (lf 7822230220957683957892) (lf 139651400097918) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592287) (lf 9445372551661757775880) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365720846534) (lf 8781541976481743814682) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408193)) (node (node (lf 121506572181645) (lf 1135043454868357240) (lf 121506572181645) (lf 121506572181645)) (node (lf 745551) (lf 7674485122781442850828) (lf 745551) (lf 745551)) (node (lf 2023669) (lf 114362497499206) (lf 2023669) (lf 2023669)) (lf 3408255)) (node (node (lf 892965) (lf 109962840506414) (lf 892965) (lf 892965)) (node (lf 14698569875) (lf 8117504218126684389388) (lf 14698569875) (lf 14698569875)) (lf 70926889492573) (lf 1116979578335592478))) (node (node (node (lf 13490135177) (lf 1026922978950807610) (lf 13490135177) (lf 13490135177)) (node (lf 16711622809) (lf 16577511494) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 1071938082556903444) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3547567)) (node (node (lf 10330428896601853558792) (lf 117657073090646) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325167) (lf 9127100424) (lf 17114325167) (lf 17114325167)) (node (lf 8255299691) (lf 882808885621522468) (lf 8255299691) (lf 8255299691)) (lf 3195211)) (node (node (lf 14966841503) (lf 756690505747988508) (lf 14966841503) (lf 14966841503)) (node (lf 1794187) (lf 8781316788803793485836) (lf 1794187) (lf 1794187)) (node (lf 8121131093) (lf 130857722298476) (lf 8121131093) (lf 8121131093)) (lf 107212585041944)) (node (node (lf 1071961176664227982) (lf 131954281021504) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 7231790287708884205582) (lf 16443416725) (lf 16443416725)) (lf 141304224653501) (lf 954870334661230632)))) (node (node (node (node (lf 1335435) (lf 109962840858670) (lf 1335435) (lf 1335435)) (node (lf 134702859460757) (lf 139654083887200) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711852185) (lf 108861181181966) (lf 16711852185) (lf 16711852185)) (lf 141304358887615)) (node (node (lf 1712271) (lf 1026927930309902400) (lf 1712271) (lf 1712271)) (node (lf 8389107771) (lf 1153057307581481030) (lf 8389107771) (lf 8389107771)) (node (lf 6913040483) (lf 8191345242015231868948) (lf 6913040483) (lf 6913040483)) (lf 3375385)) (node (node (lf 8043618171440365453450) (lf 136348770959456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459212463387459588) (lf 7305757404690416893960) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 69826438324327) (lf 999913472794427428) (lf 69826438324327) (lf 69826438324327)) (lf 3490145)) (node (node (lf 88255274414891845003001860) (lf 9150620974244193681436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302181903) (lf 1152998479011020812) (lf 5302181903) (lf 5302181903)) (node (lf 974935) (lf 8707863109667572662340) (lf 974935) (lf 974935)) (lf 878307490923020316))) (node (node (node (lf 4630814725) (lf 864790093830291508) (lf 4630814725) (lf 4630814725)) (node (lf 1466519) (lf 891811141905858572) (lf 1466519) (lf 1466519)) (node (lf 16846151899) (lf 9445615749340171108366) (lf 16846151899) (lf 16846151899)) (lf 70926889590881)) (node (node (lf 46732801187861) (lf 13423370336) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557138589) (lf 7674476113383164837896) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008066820260036) (lf 120956614574106) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359031)) (node (node (lf 14832345243) (lf 131956831969382) (lf 14832345243) (lf 14832345243)) (node (lf 7896134315035445444742) (lf 8707863076682223829000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141303419363565) (lf 120958896275516) (lf 141303419363565) (lf 141303419363565)) (lf 3424633)) (node (node (lf 2751766537) (lf 1035937876733116456) (lf 2751766537) (lf 2751766537)) (node (lf 184724396580942) (lf 7674728317161321299980) (lf 184724396580942) (lf 184724396580942)) (node (lf 8255266875) (lf 8781650099156684619868) (lf 8255266875) (lf 8255266875)) (lf 1144000076588236828))) (node (node (node (lf 13355786375) (lf 1135014320561684532) (lf 13355786375) (lf 13355786375)) (node (lf 3825541145) (lf 1466404) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 7231817312605183361044) (lf 139103053717661) (lf 139103053717661)) (lf 1157564759124410608)) (node (node (lf 5838675991) (lf 1026937272601968724) (lf 5838675991) (lf 5838675991)) (node (lf 8523341883) (lf 6936642379230459625480) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 8191345245313766752282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 1302559) (lf 1144052853146370172) (lf 1302559) (lf 1302559)) (node (lf 1695949) (lf 8781289767206029213708) (lf 1695949) (lf 1695949)) (node (lf 2007219) (lf 130855172161606) (lf 2007219) (lf 2007219)) (lf 878287699444989976)) (node (node (lf 4093943821) (lf 1144046258425413678) (lf 4093943821) (lf 4093943821)) (node (lf 64327672045637) (lf 8191345237617185357836) (lf 64327672045637) (lf 64327672045637)) (lf 114852675792889672658419804) (lf 1144001176099864606))) (node (node (node (lf 122891) (lf 131954483085370) (lf 122891) (lf 122891)) (node (lf 138001528627387) (lf 882808893070671932) (lf 138001528627387) (lf 138001528627387)) (node (lf 122610245099679) (lf 108861583835156) (lf 122610245099679) (lf 122610245099679)) (lf 3227913)) (node (node (lf 1253527) (lf 1035945575126450262) (lf 1253527) (lf 1253527)) (node (lf 8657575997) (lf 936823494652755976) (lf 8657575997) (lf 8657575997)) (node (lf 16846266603) (lf 1062952873400696868) (lf 16846266603) (lf 16846266603)) (lf 3244369)) (node (node (lf 12953313437) (lf 9371702679952213475356) (lf 12953313437) (lf 12953313437)) (node (lf 14832771277) (lf 7231817308207136849932) (lf 14832771277) (lf 14832771277)) (node (lf 8389566517) (lf 8707746011679214305340) (lf 8389566517) (lf 8389566517)) (lf 1035935126880305176)) (node (node (lf 4362461225) (lf 126457259802720) (lf 4362461225) (lf 4362461225)) (node (lf 12618104422856248672278) (lf 693632410356760590) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104664395965) (lf 107213658783784))))))
set_option maxRecDepth 524288 in
private def p24413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159414588c911221da444e8583017a037c0cd80f70436236641186a091930074006821101aa094c1fe837706de021c042880501be232444a848302f6236431e88fd91e6160c05e887c91b30ddc1fe836f0906236c48889270f9e02f40cd847518e52326129820501f2239c49786a10b0602f40cd86730d72086a3efc87909460d1c26244dd87fa008400e837707b2003410880d5046e08cc11888c909ba20143ef882d09a614ac2b785c11c5e253a416c235046618a42b284d88fbf0ddc1b78087010a120c0bd87df0c7a236c41687ce8fbf23cc3ef882d817a2b6226ec02106ce003419784cb003a084406a8235046608c404384db09ba0d542b2828b105a1dd431e8781112a1e32416c02106ce003419782530b3e037c46c88df1222160c05e887d105a24ba46cc19b15f62b6c25980bd11ce150458248c9803a003410880d511221da444e80bd03362b6a40fc2710466168440f86c490f3128c26d482d846a08cc1188253040a021c44a89150c8603e44a2869f0b8219e414586290d7e21e429882d3105a068c11748958a56137240fc88d117a190c31e88d1119223542e086290a6207fc40f48238e9e1ae2406c5cd0c551fd60d281a311c6208c71d88e6837b094c10281c5037a378c10d46758cf21afc117424f8b4219d42d9827104661b141278415112a23dc321863d1212240448685c10c5214c43fa424f8b4219d42d9824f101a22f42d085b304ee10941388237046623642d085b304e222342d085b3046618f447e82770ed923f606e88d50b8218ac24087c891b3021c0428e1901ba236445687db0c7a05ec240895e91b3190c44648c591de190c448482590ba190c41f46758b1619d42c5800d0b0e16242c286c506ee0d9c00e8825082a106423080d5117a22d4462819b118123163b680bd18e2113446848b98f1a18d43c4484998e21254637482f803e0054314862b0a6214ac2048e30904b161c2c285590b421b1447d890911ee190c31a88951202243417684e30c5214ac47e424f849e106c406c41111711fd60ff8824849f1fd412788d9082a22d23fac26b0ceb212420a8842849f0074006826b04ee035413886c5002a160c3fa859d1c3602f4127841500f6071c514424f840a093c44a867511891fe635c86730d4203d23fac271046a08cc3628085101a1fe444a88c50fea068c41281f90a5a24023fcc271082a223420a86c5101a1fe470d80bd0b06093c11a85a1105e159426c88bd0c8638fc2e0852b129d38fe321863d10fa171c4af480d8ff22032417c2330462021c14586c50ff2386c05e8583049e08d4042882f10fa21cc3fa891b0346209c29681f890fb081431e88890ceb03d414786a5043219d435d482f846608c4043828b0b421b14314852b0a6a21f441781a30fe9386e13b8271046616843b4877d100b1dd470c863d0f021e342e0852b0c511fe60d287f90fea2014462c2330462021c437828b0b9a171c48686371211203647e8415118920161198231010e105445e88690c7a0a2c2e688d48ff309c444a841511191fd62c18205049e0b4c147822f0d7e19e435b8197042d1b16043880d0b4220243fe8e3f0fda386c31e8585102a16cc2e082310466093c13b826b0c5618a414587610fca11b4298852b0fd208143f1880505a616740d386c50ff2104424087f50f8602f406e8de181ea1c461178de10d3d1b162ce80df045e1b1433a87111ba61fd420d87f09c7f1ff440485a1010e007c00a82710b6615642af85710b0e16142c4858b100220443fa87e50c6a081440a82ed0c5618a4145846d0a6214ac3f48805036e16e42ce849f049a036c20487f91c7b0f346f2cde51ba538ee0d9852d09b91a8e35187410db138e62c285b29c6f38d43154171810e1efc3ef8889021e0a7465c40ed803a0054204817101d938d61bb836f03061212572c595044d2b66043808515962b940b08ad89c67042403d4e31836e0932717c643123538b633a86a49c57255c14488809c5312040bd4e27882e389648f837706de22a46ff86430b463892709c20b1c2538964ab85c10c4e18a417c84849c47082c2d185cd0add38860cc8197109d387e0cc889c9c3b082411142278412089a70dc8110fda190c3fe4e198eea1e2432187689c2f041c03d4e158b7209ee103827a9c2717346e74e1183f62032707c0850106383608480a69c171d5438541f58b8218a20f9c1f3048207d234ec72f0d39183621d811a8443082411046098c1a156430442898416171c1444e098b1a182c2b284c09c0f082c141455b8b1e182a264c5a5036212a426c44c38986156c264427384e6073a702c407067d1c9e37484eb0ce319c439346e58e721b92701c2410619372e0248dca9c031d043614341862a0d026ffc95b123e18f445441cd839a08d40e84dfd861e12cc01983209bf71a2c6fcc72f0e2937de01881c500e137d627d837a9be704040674df18a8237be27d85149bdb07a40494deb88820dea6f4c1bf1bcf014c038409380fe024a6f2c5550e1a1d3c39a46ed8e8e1bb26f1c22f0d6e37863aa86be9bbf01640494ddd8d0a376e3a3868e8d531d1c3544dd98d561d243484dd7845608b41804dd5889a15f42f0471f8e421c7a6e9c3cd07fd37462d281af0499373e179828a9b9b0bcc2e682869b970e1c19544df8366137a6e4c1af09b1371e20680e30855) (q (ReplayFast.packedGroup 6 0x2f4475845f04a5093e48f824f04a7255c321818b1151093e3c2815304a60814043845f051223ac21388810b0620943eb80dd01ea1a8433986b9052e086210ac7f50d8a03dc0d2885904a60ddc1b387b7111a118c233824f0f0a02e445c82150d7219cc35080f501be0b6a45cc8590172021c1448881053231ea127c7f506ce0ddc23180f7049d223600e800d07e2035a427c4a309891fd607b87f5109e105c466486d8b1a143c25f85650c05213e3fa80f7031a37fc712894b0a62384441947f581ee1b140d287f50f6e062c10088a8904b05fc41247f58f0a2164129812101721fd410a86b90ce61a8407a80df01ba24143eb8185104b37fc13bc2f904ed08561468253040a065c10a47f58f6e216404387f505660a6471547f58f6e21640438083003a00343c280cf01722da4365cc5d025632420d2c0f7010e020c3fa87b7104a0694365815c834b209407b87f50f6e0694104837706ce054c23085910451209607b87f50f6e053407b87f50f6e052c0c5891f115237fc32189570b221704303481f8cee1b723fac1a5003a003409087f5100b041406847f5824206941bb836708c603dc0d288eb0fea113c48f47f581ee23340d288eb0412007c00a87f50f0a09a420b80ff100a060c7138dff1296168c17c852b0a6238c2402c905123e0ddc1b7808701061f5c2428471193e337c0918bde8feb02ec64146cb857e0b1445486bf92ae190c48f46a38d4603e22eac2e70505069607b81a505b7241420788cc84ef021c04280e91c51069607b894b123e0ddc1b783fd034a168c241895b08de29ea0d2c0f7123e165c10486c5034a099413b895b0c6a255c160822284ef167c2cb808505da093c3c280df0baa18a42e6888104ee07cc4194277840e097c132820903460b6c11786bf0d8219e4339869f0d9609dc11280b301e9175629881fb106509de16d828d058238544ab41a587fa247c10488a91bfe38943218957034a1e14127c41d11990696298883305aa14ac4a081a50b820ff412c859f010e03bc06f8429049e03e434f86790d7e373c11782071101093e042808300d60f2405340f781ee06f4127841b1085093e0de80f7049e1684362884b04ee161c2d98271107e209431e885710c2143c2e086030fbe181213bc1bd10960ff4010801d06ee0f642d08379003e213c13b85b3046208cc138883f104a18f442b88610b8215bc314852b095909de2d085590b0a209442e863510ae218417686290a56138c42942118b42161c43c82350b6506f62d0858b04d616ca07bc5a101ee16cc2c385890b0a15c42ac86c5049e06f413b821111de237c31a88e711e60bb4314852b09c6238a108c6c5049e168407b85b30ae2161c2c28589003e09dc0de855f0ab20ff400a8211126e18d4497893b05da18a4315852b0a6238d40db80ed049908461b3837708c20ff42d082110842234431a88d505da38da108c19b04a6084400e800d01aa175445c82ed0c521e04271877d8a561df22eac2050b3e037c05e821b18e21adc248867910d909de1b3837708c20084006832f04a60844102859f003a236c4888923079a066c45e842101aa1dd405e821b18e231ac35b85d509621cca0dec253040a06f413b88db1222248c0cd82a7042e1ae433986a1117a108470c80df09bb02f407a4277837a094c32188c5126e066c13b8e190842234213bc20501be02f43fc821a837b0d9c1bb8461001a084400e889111322274456819b089a223421080d51c3202f463840f78d8a094c108824f0b3e168400e800d046208cc13885af04ee207c20d80d501ee137444888990ed2160c05e80df0fea21940de88b1100a1704315846d1ba61c2e385867910fb1a7c07a4805912222641bb836708c222b42268c82837b167c16f81bc8feb021c14585c70b9a22b431a88b089bb0ff4010801d06ee0f6411982310b3e137406f87f511b6160c05e887d0aca201443985c71c46248c31b8926900b160c2cf880490fb021c1458873100b0b4c0de47338cf21ccc2aa47f581be08d4119823104a6167c1fe80870c7a1fd4402828b10fa239c479852b105921f606f859f0b0602f407a887d0d3e18ac33c846d10db1c2c6e9480581be167c2b2886d09b60f3405e833101ea1004705869e8feb18f4010801d06ee0f6412987f50aca21b42c180bd100a388c71f486d918a170447948058c86094c1028583017a03d443e869f0b8219e44a288850d7e069446447f586de18f41bb8253010e0a2c3fa84850c5623f23fac64304221fd444288c505a6160c05e81bc8feb0ddc1b387f50c0e05f423147f582fa0b1a3efc37706ce1fd226ec021003a0ddc1ec837906ce007c70c8775100a21b207bc24f07fa008400e8377103e106c1ec82770b5e09c411886c504a616841bc836f06ce007c00a84dd068a1f7c07b8e190eea21b631e87810f1a17042b784ad0a1e180c30287f582a6118a07bc2330462094c102859f010e037c07b88db0fea231431e80f911e61a7c2e0867905161afc43688c985a608ba07bc0df040a167c04383cd0b0602f407b869f0d4219e4339870b0d721c246e9821907ca0a3414784911c0e21ca3efc59f112222643b483cd0b0602f406f80f70d3e1a8433c86730e161c246e9849107c9137640f841b04ee16bc1388237046a08cc11886c504a6081412785a1010e1f7c26e834d09b6) (ReplayFast.packedGroup 6 0x244427089148f3b0d4c0e7479b87ce15ba3bec0ed0ad21df40428171044620cc0fe88a88f0b163428786028efb03b42b480f705720b0c160877d11011e060d581ee8efb15a442c87b7010e1df40c687850172316c08781850fad1df600e800d0349088e17b853103f306ac0fc40f781ee03b410482670b22088a357c14d08c503de07680f70ad3168413a8e388ac30bdc29c42539236252c32288a482ff090411981ce81ef03b407b81cd021201e4215417184a637fa07bc0ed0b1e03dc22f86070c1215842e0817f02e2094c136830d0482072a14cc91b0c72254a0bfc6af01d905c6043828906ee0dbc48f888110b2256c6ff817f12961f5c244850f08e624cc0ce829719f903de2c78087051203b40b885690b82181c302888d0efa220442c87b70532252c28780f712651df62d186ae8ad303b42b48dff0ed31684357c2750b6515a6076826d0ad219ce2d085b28ad309b41bb836f010e247c44088590f6e256c14c830d05d61f5c2448473021e332a0b8c01d001a05c40d2c105019d05c6076858f034a09b404382890ad217043be86af02e221cc14c876882e309b431c830d05d605c22b4c58f034a1814339877d0ad21abe425863910c115a604382890ad218e44a988890a1e0a6407b893a8ad3021c1448873053215a2339c0ed04da0bb418641a584a61704303888d034a212c322883e834b094c2e08605010e0a240d288730f52226414785699236143c07b8910834b021c1448645114a1e743cd850f113a03de0ce88b881db069407b80ed04a617042b487fd1236168c27284e7122a19cc48845d58b22089a2b4c0f70c8a03b40d28253114a17043d9432582ce08bc70086ae84a7209419240ed831a03b2127c1331709069607680f7042a094c127878104de0bb42b481830fb606922b4c2ed0b4609bc07f88151c6a18ac31685690baa093240ac36700420034209841706511f6e2d1837706de15642af862b105e121235ec2f30fb519de33b86bc8433081410c47ed8b46170431347098e9e1c2233cc6790d9209ea3f2c5a510f11f6e04387bb8416173414547b181be037448482770fb50b6e05f844f021e318a076c0f701da209416d83259162191449342db81ee03b410a82db0b521eec3fe891b09ce1ec445e8911084e0c9443647cf8db21efe3a0873e8f7703dc10a85c10c8a22943d9c7ed0b46139427388a1113a19ce29584a309b2090431440ed81ee03b433987808f63168c27284e7117a2454488852b09460ce426b478d81be037447b82770f9d1e063c089270c66248a3c0c63f0c72257a339c24f04a619cc31f877503f620da3bac085101119ce04281fb1012209a2eac01f002a14ac29881b6849f246c31f894e81db03dc16d824f05860b040768673001a0074067877d0f0218e43ba85d510951e063c688610bab02e40cb85d48efb1ea431c87be8ce7003400e80cf0b460bb42e086290efa19cc27287b30a561ec23bec8570a5613944294673832e13942ea80b90efa1e022eac087010631c462c812b16c903b6006801d01ee0b6c12782c30582033c3fe8639102a0bb42e0830701d9093e04380830baa19cc31f86391076093c40887e9102a18242e0884f0a1e181c0ae88010b221e4c3f2829d033a2172127c6730c7e18e441d85d5049e221444482ed1121093e339863f0c7220ec0c5886505da22443dd829d061a0994127819710bb021c041885c9123168c30485c10a1e18a429584e509ce24aa432c08701061efc4af829d0c12143c49d819910bb33ec654812b171d213e00e800d0b82181c2c7859101a920ee1bc836712a6253c30485c10a2a1e5e2c686068ce7062c2ea8873010e1ea414e867304ca1da618682eb0f9e043c65c46738f521ff400e800d1096033c0cb88b885b70ddc1b382db08c6053407b82db06ce0ddc231867303162092339c36706ee11843ef84630ce61ff4427836706ee062c23146c581f21ae671687428ce7191433985c1031622c2339c08705121ae42fd818b114a143c3398229841208a235cc087051218142c8858d031619ce44887ed0ed2219441f8e1f017a0a5c63442db81ee0fc41f683ef0f2e054c16d85ed0c0219cc0c788250d8a19143f688a51162168c17c86290a561ae2362c0f7104a1ff449385a305f2246c314852b0d89209631c863b11311fd61e4854e8ce70b04181830701ee1fd431c86730ff91fd607681fb0fe9202629881f28feb021427284e7098624ac415893b125e14ac0f940ed803e00543b087e5101220543c985a30c5602e431480ed0a5614c40db8a5504991e5e42e88250baa22b431f86390fea20443f28809102a117c3cb85c10f26181445c850f033a20023fac1a50fea1e5c67245d5810e082c2ea4797810e117c144879b0f2e0a7441d47f5832e388442b87f510c123162e086049173021c0418c691952048c5c748ad8ffa1dd4439884b032e0a5c63481a50172117c3d4485d842a217431c864511621fb445285c10c0a143c273889c90bb1ff4427c20111312096104826504491fd62e0850f0c091e6e15782970f351b1627289148d731394450467389ce130c48842db834a094e3fe863f1021093e425863f10b9085610a89230c82226210ac63f0c8a22b20d2c4e509ce069431f8911109e24520d2c937109e251207bc6c501ee069442c87f5042a061c48f8785049e))) (q (ReplayFast.packedGroup 6 0x1fc6ef4905808a0caa245c083091509ce2d2827283eb168c0fa411d810e047208cc0870231047e043811e868b0c541a2433d862a0cf204cc0850131189e2d186268517082c145462f8b4618ba314c5a30c51046e043811a87b30c5c1ec408d81060232194c313065118b62d1862c8163083c05842258412089226dc5a509b5137e2d284de89af169426b456d8b4a372226cc5a509b10d0e18a8342867f0c5419f44ad863212b2193c313064d0cbe189832e865b0c4c196432b86260caa0c8c20d032110362d3840c8ac7158c2b649018cae15a247ec3131b951cbe1ed84628e331cbc38c48f78dc619f2479c3af06f5223621c888c905f0e0c41748ef875a1eda306c0850c191cc638d873091d70c4c1f6832e91cf184429348e3876a10d43d4405d808a0e0c18983ed06a20ca202dc05b00ba093246dc3b3086a1212341c6d30d05228602987fc911b10dc2b7485d90ba0e6c1ce8db68d8f08bc36f86c69087199442186668d571d24355437d86260df41944825911a20941cf88a1183523460ee8ba0919b071c03946878e921a1a464c31706f522e66be85d71b0522d61058dcc915b226c45986391155223644680a311591c5638a872f0dcd22c621a8462915b20941cf88a103b607645ae48a991522f7c0968b86915304a409a8cde8c1b05ac30648a58b9618aa450c09f111907b630f81ed0a750a1e10582f1050d22661058286912b07645d6488d904a0e4c69e882507262232448c6870e9219f4444488d83b6359a1e7c3cf0add22260e38de68e6b1cd42aa4885808e050405680d68d631c84358488188ae01d638986fc80e701d4000807290f3013c3e1487387da1182387c7410e1d0a16105828490df10d4233486d86f621a628185010add2196208866290c30c4c02283510655217642c8da90742369a42cc397072a36ba42bc02506f5214e3128488909f187429d484b8f2206143cf48438b0a182a41fc3190add20ee2488458906709b4186482f87da118a389c7490e25209669d81db1ab9205624a83c48c1b02b4306448d8b4e168c24648118b4e168c241456d847a15b426c480d806612dc0e287278e4e0c82402c1c7039a27023fec02d00e11fe630e84888fd3011403d45e78bce17cc2b747e380be0d241a047df83de14f23edc5b108511f5e0d981f08f9304143e3c3f501a11f0e0e38070860b0c14185824c8f63083c10680288d6b1c6c35a47a982ea1212352c0390d49007600e800f071a0232396c71b0e59122e1c3808c890f122c1b584868f1b0db41ba84848ec3168c179880c8c57168c31546bf84ea073a062c209018a09a41124283810e082c141468f8d1e1d1c33d42158ec2085435f4789846e08cc0bd4785848e09040bd46f98df20d723c0c6e30df91df61df868d8d1a1b4c382428385e20a0a3bac1bd019d074604281d08cff1ce433f476d83de06cc29b472b8e921caa00fc631003d1d9e328842884fb081c087827c8eab081c13e47538eaa1d4a3b0c21511511d46219816102211cfe34886e38e921b8a352c6a501151b761f884628d4b0c7c33cc68d0da61baa192c6f10e721a4a111c7170e8e1bea076c22301da1dd435286bd064a19e410087e28d930eec053467983fe1fa414a85b90d921f0c36e810f0f26061c3b0825b060219e436a46dd810e3312364c37706ce05f423387930ffa11446b846a5902207fc41b45b38dba1b7c3a842238446020c04283c900f2029a111c6a50446168c13a85b30b1200340de801d0d92383c06a88b50eda210c05e8c8a8d9302940e646a58d4a0f2436488bc8d4b088c2d182750b6616242b881bd0d7a02140418e0f014e01ac03c86a5052221a2352c76d0d4a1b2632188d08d4b096c3c680f90d4a1c8435d88db109609de05e8218844709dc11142c38eaa1b22111c085044607f441942778d7a02141118325058609dc1e488d104ba16642b985ab0e7e1d0436c82ab06010c9616982d5103109de161825d0d7a020c0428e0f014e01ac03c83250e7e1d0c3a087210db21a9413b87670f120b4c14a830084ef1af407c80df1bae1ec406e829510de09dc3e343258b3216ac2b988d085870bf410a42b9835607bc11981ca85330bd40f74273835e136a129c01d001a20120e8c2e90f0103de3fc8218803f03b400f80f70ad2094a07bc01f01da09b407b81ca82e3168471c40f786f20dbc1208249035606bc29c81f5053238e44a5401f81da05c4136801f0a9a02940e8401f81ee05c4076826d06f20ddc1b78021003e09cc2f585fd0a1e072c11e8241049206ac0d7853d095a18ac2b78403030a1212139c0f702e20b0c15c80ed04da1df41bc836f0a9e0c0c05281cf034209240d581af0a7a1704315846d079206340c288690f421db43e4820705ba043c2cc826301ba0c920b8c77d01da15a407b81710f52090417c82730f0a168c1bb836f0a5622543f687b7880e1212139c2c5031e09cc3d9c109031d1ea6076856902e217042d1877d01ee0de41bb83670042007c00e86290a561ea43c282670f660f641f585d48f0b15a40b886bd0b821e1416347a981da15a40b885c10b4618a4295877d01ee09dc3c2818f082620543ef886d0f511e160a987850f511ece2e085a3041216443d9856f0a1e12b23d9c5c10b4608242c882c50ade180c256846307da130a3d4c7a90c8a227427088a08f53) (q (ReplayFast.packedGroup 6 0x3b6e1cc8094937b12d44de4ed987320f0276bc78107813abe1e0803d1d5d3b560e381c116093b4e1ba836b1da316942d185369d9f00c4766c04f00e13b2e0338340991700cc6454ec99c561c866ec87208673103419c842a8a870eac2a183ca9d8f13cc1cb869a929f013c4a7868488fb057c1fe847c9d8b057c2424ec3825610c40884ec18d0e3ab26fdc1311d6637ec22b4ebf885e0e541ae4ebd88220cfa235c05906691196232836308d53aee308847a86670164199429b90b2030414d845a92a710c44a94eb98e2a116a75bc71508ad3ad610e80ce9d6700d4098808a9d63014c1994eaf8f020c7a756c12b0a3700e404545138a260d9428d4eab81f2126c35387229d53037c12a80f50d3e1a84705882307fe154c10c45c581ba03e22e1c5c30b8a0dea753c4c50982390602583471c813a96171861484ef15f412d82a704ed1ae62bb80f50d7216aa507c63714130b641804a058a5618b24e1c2d70601031616280c4850f045414349bf940a270c4df84e11379281650484e709ca2812504ca0f09c62822751c395077a088c23b4ea185ae1f3e320825d0b561f3c1804e9f87320f0438280929d3b13ec28b4e9b87020f2a41dc42f10753a6621a83b306f53a5e44685e908c13a561cb83c09d271c144844e9180a63a3e4298e790e7118be17c862e8f1b0db43c6848305f218a2746c3750a293a2e09f843b08c53a261ba846282af011c0ab808c9d0f0f9c1f78e24821702ac1df40ff821603fc12649578766255a742c94f0cf53a0e09c816f1059388628d85150b86388270cc4411c313a064a786fa8e0b1a643824e7f8d361bea336c0311bd21ce4055c6830e09002600480ab0cd939f630e84869ceb39d419a4e7b8bea118273cc6c30dfd1a36346808a9cef10c41ae4e7589c6379a436c31510d939ce25785d30a3122662e388989ce31a0c0384e6f887e10f47304e6d80b20e7c0484e6b8dc637f2734c40b067d39661fa8e5890db0ebc4364e6783d20252732c05f062a0d3438b4ded874a37b2731c1e912121a4c361885285e7173417986289b0700f46c14443888a110c730c4bb097a15ba72fc67b0dda214a72ec5250e621a5a72dc3ed1cb30d1c1944e51836212a40c84c5d808a0c4c1c28905065212ec62e8e5107e5395e2c684c09cab0e8434d4e5384d20892728c44506f5393e21a84609c9b19f434387f89c97022c344867f1bd139260e280729c8f38941bd4e45870a28a2721c04b1c830e141fa83289c6b0c5471a4e178086385a71fc069049938ee0568e3980860fc408380d09c6f100c1ec4ddd81223774045494589f6021c4a246798cf2022a71ac4fb11e538c60f48e2a9c5f09b40e54e2b8746058404a4e29819e165c0684e278b8e0a1a33cc6790641389627f8e2189fa15ba700c3891c01387e2cb8e1c9c3716541144e1982de046a70ac0a902461c82708c33503ce132c29c4e0f8ce213ba703c88d0ade13fc1bd4e0586260e141bd4e018a2a14642fa854c9bff0e8c2f047c780961f1a036c91b0d1e01b26e5c3a31b95036619a83251211034e06c800f01a537ae01681c5170e23dc3fe4ddf82d602626e9c4430add23262fd85e9111a23242b74dcf82d624526e6c13107c21a9256cc6910d261b8c33f8ad88f93012c3e44dcb82c202426e4c32b06520dec25d84bd07a210fc2b74dc784ea072a6d7c5ef0add369e2fa85109b070f8418f4d7d8cd2199c2e0862e99fb0bcc2e6862e99bf1bdc3504ccb89461362662c64b0c0d214e1ce885299230fd4197491b874a246a645c1c700e223dc18f4c5d89fe13f41f9c3e907e615ba5c7c6ed0dc12e1e25b832095b300e44508a7b83320c8252ac385097a14642c7832e945301141fa892692bf1bbc343808a92b7163c30349578c3a120a4a9c0a9024e04424a7cddb012123ae024838b11d5252e2c983fa928b0ecc6f549418b261302493c3510651248e02f8028923f101c19e491b809e37b248ac13910590cde29e848709960ff419b474f82721d3a486c4410e6923461f0832290bb161c25184c090b310c4054811290a7133c19a46f38e621bca368c6d104f520b6056811a8ff300b404543f98706012c1fc832e8207013c04840fd81fa040c126475d875e0cfa2f0c04f012516ce2d985e08ea30ec403280988e9f02b4068474d8b9a0bcc142474983d224223a3c1610e4200140484727861e1c9a352c07d0d491d062d38dc68e730e4c1e0473783b623420f6c3b703d91cd61d987f88e530ecc429472181021d4238dc5a310591c5e1d68e04863f0c3c18f4323861e0c8a18ec30f06390c86187832087ff167c1ff46df8b3e374a2d5c5990b5510062cf84008c2f166c30b46138b36184a30ac59b0c290cde188833682270204089433586220cd2088c0810221025603f8094842f081410b421b840a086a048c07f01210cce1888332811701f4045460d82721832369c85d07262162368c6df0da11a9e36f86a6845f1d0411746998da61a621aec74906b900263a480088d671d2435946ad8e421ab237bc74f0e6902ae3a780aa8deb1d3c3a646f18e361d72337c7390cdd1b0e39c86f08d371d1c34d466b8e8e19aa360c7470e2d155639b855489f31ca427c435d8dee0d7234dc6f506b908be361822e8cdb1b0411740ab8d3602aa004c66d001119be33780088cd719ac0044909873e) (ReplayFast.packedGroup 6 0x3b861348ee0818b16440624f739ede0f027a4c3891e913dc621d88f29edf1e041904e3b828a38ea7b6c43b027e119a7b5c2e903ed3ad619087811d29385e02f834d1c2e0c540218087015a00a40d48eb49d77124475d416d827205b417582e7031d3da674183db1eaf3b5c18f4efd8dfa3cb275ac043015a040409c807b019e099c0e54e83808604043a745618ac214da738c4a30ad903f607e8eb49cc70d3470b472f9d8a1cbc28d46a5861e1a92245c0490915396e1a489049cab10e47304e5380a63bf267ac16f088204f408d4c91885e37ea49dc0591cc524de1d48f209267133c393492f815207a4764492b880e238a488c37b107f0c5c41f48fb838e15446fe435786ae0efa46fce110cf523060328716913b012c648487788823a0a415c43b027e20ba380c457072a37e43804801808a0d2419447d3838a1eb60188f328ef30e0c72d476d837e3cca36ac04907da3c4a35ec407084918561d180908c27011c04645519ce21baa20cc42f1ca90c2e1c6808c85d702b408c4289898a0e1426042838c5a1d8417682cc83a3165c0648e5281db021c0e8893701da0a34144887705220c2c44e427b84c615da076c30b113a0a0c43b82d305d61b54161827b06162274141887705d61b5416186d90f7e0b4c07681d1126e18c4325893304ba15442d5427b927616f413d430b81da074449b865b125d0bae16981d1126e03b4318830104ba24cc32b892e8507074449b80870b8e0a2c17781fd1055074607681d10506227432a892e8507074435e887705a60a5414187cf12650a0e0e880ed0ca224ba0e8c1d1113a0aac07681d10ba6198c488889d127616dc31882830456096c3bc841f0832237c47d8dd51dbe382c3a542838506074444e8a0f12750a0e07681d10ba6198c488893b113a0b6436a82830ea6237c7ad841108de23ea141c93b03a2227416c85b701da18c436a86d70ea61bd47ad8dd508e60a3414a87d3050621da0e8c0ed03a220ac18582ea83a324ec2db80ed0c62021c04281d105d220043b6865d126607cc0f7857304c2147412385ab0e761d4c30a861305ca11b47ab476d85d20de41b780850eda07ca175c93b125e0b8c2db80ed0c62021c042865d122224cc2b987ad100209842d5873b0ea6185c236847308de1f4c47d82eb01d205ea3d6c0ed0cba24cc48886310f5a3a943ac87bf0e1e16ac11582630ef2230420e841711be3b7c47d47ad8a4224ac0d781ca81db33d400f893701da3da449d40ed99ea007c35e887701da24dc1bb8367010e062c0c287ad0fa62444233810f08a232fa076ccf5003e2274076892e9ed318d448846a381ba096c35189c29ecf107c0674cf599ea020c0ea8bb08aa3154413d4f658afe08627b1c2651ec3164470e4f5382a63d4a12bc57904ad3d7e0418ab89ebb0bdc3164f5b8c6e3d662db8616929f253c3fc4f5782f61f4a264c3a509913d563828e2a8f9f15cc3e7432388d212bc1ed83229ea717e42334f518b7a185a726c02d009e39340384f4f84ce2b927a6c4af0cf13d2e13582249c230e7c7084f498c02145a7a3c5870ed13a4e74987389aff35fc0ec8bc49e8b17e44328ef88ffb0e6402781c70ff93d0e2ff856e9e8310d41d484889e7f12543be4f3d881613541264ef39bb63bca081c3a302053cee219849308f13ce62b7886906323a62797c3730a79397e0298e5f0e71148e03287031e5e1cc41ad8522923f0eb448f44c98992024a788c4071e2139fe02c885280eb01d422c46979cfe0ef2293c0ef031d132634b87310a4d006600c84c9068137a60188de89e6f017c1a04f358946135a799c399009e0f0472fc0ab00e11ff61e080ab0ff9379e0298e5f1bcd3cc60a5830905a11df63be8eb29e5f0ec438186fb0e621b0423d847702be0ff404c834503ce132c2944f2d891e0e541e14f2b86121532746c3631d193ca6022832c9e4f0edc03284d3068139d601986fd0df61bfc37186ed0cfe39d41904857810e1114140885686670e7c1994f259dae3bb2708c0591bb61bb47088092924f01041c389269e4700cc18f4ec580720c7a199c6ed1bb60164199809107fa3b12790c37f079537ae0278dea9e3f0e241ba850d08d11cbe090872e9e3b378c13b4717862a0d1c38b4f1b862a1c5a78cc5f70a253c5e21a8e7b871239ea26ec25509b903ee07086de81e703ec11580f29c7f16dc309425784ae16aa085c02d0215019e0338e3e9e2b162c1358e1c9e270e1c1944f11886a0eb4241410b809e0e64085806e9e1f041c2154f0d8e82108a380c701077d3c2e3be808a91e70c544794f0980ca0ec419f485790ae047a783c347064d0cbe1c1832e9e0b00fc5c34f03808a0cba780c3fd1dff0e7c199410382c2040a61dc383064d15de2bb85aa8b33166460584b31829166625b84b518750abe1c5815b011908be2cc826301ba08ba14ec2a9055e0a744f04e85809e3a140384bb999fe2ee2770c0c91dc13bf6019806e9df70e640494ef982a63bde2fc84649deb07044e84cff83ba33fa779c6fb07811d1e3548ddb07461d1a778c6871ddf1bf41e04eed89660c82775c53f1d393ba603c81cc9dcf013c02c8abc91ef23dc6f34679807219e2772c0e700513b8e2698344901b0c3c4064ee18b2e089a67fc1d903aa33fa5dcc737177219de0e98b9a8aab19dc2aa4edf88de1b7a76ec7530e39)))) (q (q (ReplayFast.packedGroup 6 0x2df67bd85108be3021c62e4403886a255c30e84030be23eb24c6c71700161de2356c1050d7912a62fb8eea836306c425484da826f086409b86ad0d75262e32e86728437095405e821a931307640ea8cf6853b0a744c689890522262a4c6c2a3052e26325b4cbb716d2049c5be4ebd88363af280ac3890bea3baa809c12b0115039e1ea80e7016118560278614a02313ec6a9500f80ca0ec41a0500b829a041480541118d5604427eec0430412083c0808fdca01b082410781a49be7010c6f9500b87e2034a804c60111ed401e1c681490c2540160e38f32a0073a54382891a94a304fc7f84a3989f60e2474c4a2d94a228b47ff823d047608c411f80a1147129465288fff200528ae0e08a2aa00708f411d8231047e026c51c4a2d945a1f4c52f5001809e024c349867f1bed3ffe0ea8a5e9923123c6484ffd872a0f027fdc02f1cbf071c72f420d8dfa1ce2020c083008208327fcc0490ef13fde1c48e349feb08f411d8231047e28e27f9c61d0cc9248e01a8f0a841b0834107831512453fc621d8f888e4b1c941a044a7894e136277ec3971f5d3b1e76386fa9d7f3afc77e4e878bea0e247c58e870a21395621b8e549fdf014c4294fed8cfe37a23d8c313008a1ec251dcce703c62e8a01bc037006a31aa51cca3b147209327bac31906c20dcc28b8f750a293ad601f8eb4926712dc4994feb872e0e545f34cc982463322631c5a7084d1b2e3658129026a318a0a3c389028d3c7e01c86870dc6022c190831f02423c7a7a1c5f50cc9051e30081468bdb17b47a14fe98296180468b4fe78dca1bfc76c4fe5886a23ba778c0391de2022a735c3f11cd53f8e1bf843b0db93f461ed8e8319653d36190831f1e3f12bc1ed8f1e98f70e4c1df4b4398f6077c63345e18712144c7cb8f4d08cd0b8602f834d00f61da4215425f874e3f420d1c25f009e178404881a305c12ce65a18b3909262cf2357c4350d5d20ee2ed883a9fc30dd42344de1872e31423dbc3a70f6d0b8606e82e11bc13d360908f4c9fbf02b47eec139019d3dfe7bf83209fb718041c485189fb304ac6534fd7804600440684e6380be398a7eac2ed0a753ed61ed8fb49fa70e9c1a58f209fa30d2c1e54fcf8ea6185a7e6c135025233627e5c44706f517561a58340858f0b342ea82c68687017c1a14fc986fe119a284c4f30a113f1e2178454812b0e6476c870501293f16097813519413ce6082814d07e23ce468b4f3d8b42168c333461f875e19a433285b10c3e019c19f8f3d06813f0e0338f1a9f83106c3344fbf87b63be27dec62f031d3eee0958e4c8e5f1a1c371872e8f370fbc3cd4fb995ce0f8459d4fb586fe393a77bc1ab0d7d39ae0ac8ef69bfb0c2409e818e9a2f0fc42324ce3820a0534232818f0582034a05bc13f0876338a030c10507e20182037c0b700dd28fe0e38de69257163426348e38c2e3b7424c4005800a077447148f782a61192471c5dd000920960ea8d168e5b07545824725882e0d1238ac0391e4917760ea8cf08a6b10d439440058136001204cc3b502ea0262002c005174d12360198dfd038e23da1c8c48f1b061c5421883e1024e115a002c09b00090d6637f8f2c80c7019403140c1899e13aa030c14d01a100167da8061175a0e441ac8e6b0cfa1bf439283c5175212540eb80331bfa12cc0e386e90dce13bc038807303b61cb434e8263000a014428485dd08a211342d5873d0e86208c7168217018203d21c8cfb51f5e2eb2031c40702ea121c1a28535013101867da8bad0722018403180651f5e0e5c1c98395104a2f3c5e98a43147e054c0ba84350e52093407f8fb887233ebc1cb8393072a0e445f3892b17a50e461ca839307222eac0ba88e3086a123404c840708121ca40f58825147e03fc12681531f730c1c0c74fb78c9e07d27dac09d15713ece174830c9f6316842144f399ec2034a71bc2ed0c590fae1f58e368be317942f88f389f5f00cc7924fad88c2104432f4fab89aa0d1271bc0af1c6d3ea609080d29f3f132c7cf466b8cd619f27d3c34509961c9a73ac3931ce93e9620189569d8f02047634fa383ae2bda7d0c0651f3f101c1a2466b8dc63c1205bc0b70cd539d60298e750e713b1e2188ec69f3b00f41f08f809ddb0f0437e86e3007a3bb27cdc61d0ccd3e5639c87818f023c124d5c20103fa26aa7b8c4810cc522361d88f9487170e2c7b845ff9f32118c2ff888c9f33119c23283ef11193e5e1b183750a2d3e562d285a700ca0d12671c16b023933366668129026a338a666cccd0256362278fc3890a263c7c28c4eb787c23adc6c14f939f2633ca5a1c48f092a2d0a7c9c1df1a893e461c9839516653e3e24084269f1b16941a24e078712381a7c5c3890a220dd42304cdb886210bc66d4f89841e082c08f4f8789260efa7c2c6010702051e0a3843b08cd374e2228dd29f07076469e4f81863e3dfe3c083c494bb075452e4f7d86c60dd428c4f7b8ab215942624f798b4e03a41264eb5896e3ad27bbc3890c02054c43748e78742239a7bac58d09893d8e01c8f6f0e713d6e3c08f2c85071fb414146b984c61ae2750c5731d4137361878dcc91a300f44684f5185b23d6a235c39f08d50b7e16f8f509dc70ebc7714e37887a38da72cc04b1cb124360b7890c90b3049c42c4179876a05e417b809882af0e2c0ab42c185823d8a789c0491e25) (q (ReplayFast.packedGroup 6 0x269a10bc2a30af2191412e82570e7a1d0c3a288231c5a207c10b8dd701f201ac0df81cd138d0bc622f855a857b037c46c4115822a0bc415e40e181c211c4322906904ba1b643df870f20f1160e2c38582a0f70fb423247e986a21fa283cc3ff0aa616aa83bc58920cd059e12a8f64821f043c0b35075817e02ec3b2416781ba059a4bcc24f12f104de05c857f056604da839c537036614ea7f1c385065106c60d884db063200a20a2c1451fc51b761bf86dc9cbb246c0f483a51cb941c60ea8ba2a0b707a46a950439f6214945d64fb18a4a416a7cccbab03ba35ca7aac5a71f6133067aa8f2c943b286c50e864113ed23de1f688f699730d342698f36824707740918cb9198132fe2958662997304bc0918cbf1972017465d4cb9997200d48214933838224ca2ffcf990bfe0f9c2f6506f82460754653506d8b4e169419e4e559caa3df2824c6010bf2151a65fc131024632fa821cf770c0223dc1ed8f57072a07546584fe18c023f82737ce6f20851d5635485168d9f00cc7b946b18bc617bc41f46a98bd617f441f42258b22089234ec1bf00623fba14dc0a908620f846c186e10dce1aa434e8df90535038e071904882cf0b743aa81670d621b3a4d1c2d50f9d14a630888e70a520d6c265847707fa0d0a1abc6e70dca37e437f835708a91c06247842f0e012026247877c8bc317d42f0427d8b7209f20e4c1ab03910f1e1d483c706f5025e04b8808932f1c8408141118206058421980a902221a424cac997134618f44ca49978c7619144cb4a7b809e29ec3498efa9be3123c4e448eb870237c226ac06909aa0d02440cdf5087210dc73088ea877b22041de4fef809e3b343478dec864b0c947f7506b80a6237c038484f876614fc42748e3889a18d4471506984ba270a833c2710ce516ce22885b3141d236610d88d909b9419621f84829e97037c07c40f184b61a8436b8dd701e13b962c58f4a9133162c135822681d703ac77242bd857a2262831c5c90fda145a7fac399072e2d7a37cc4f3074a1be2020ca4700822a6a421c61d108537ce1ed86a494573ffc5168a7901463fd22b3c02d147d083e104820f1be511e60e38a2a84470e5424983c3044611e2240c48105f203a431585670819244625e8910a0c314e431444a58a161292263c31306c2145c2634fe19fc23d22144c2890989417e5d4905d83aa33b282dc1d7171941660ee8d0a9e5f0e647764d279a4e2f840eb8b9696f30ddc1b88028933b28ec6a84999872a1e024bec97d0256049c5bc497d97ca048c650497b86c20dcc28c48e38b6e11cc17288e284fb0b7413e47a388e60b947ac47a18f421e8c014497992f225f44ce4979933225e4270897a93331394273899892ff0da4797497392fe11cc4b94fab871a1442664c35f06c61222454c8a91a812da603483af1f551b2e1b0837108c5093e1278b690d9604c46644b69849e2da27f0c3651fc103ee23a80faa0af16842d1865ea0ab415445c8d42a0ab176c2ec8d98a0a70c4c25f4b718626143c25f4b63862a136a4cfd0531299093e4cf824f16c604b45b8424f824a093a4cfc12f0d9525f64cf84e312f9414e273880aa0a3114c22888dc941b281c4e084e3141935fe6bf81db03ba2eca824c417068210320d6c1ad20913de60d580971ef1413e39c8e791dfd4136095870485130a2419441f18a6207c2825c43502a220ba70ac0591c2a214a309c43b0c2541260d480288b9317243135047871210d42fa8f1708ce0f6c09086a4976f151412f44a7875a1c5c1a38bb700d2129c48f4f0f87ea3c3a6fdc3e11bf53a6e2a08e9a9beb02141db8df49d130d947444fcb8382071c580456b8ad6159422344ab804e06442b5856509563f2a309c315074e0dea0aac1550c2541160b08e849c8f013c47dc03311f524461898e6f1c8d1c161c98ef08bd339b43828c7a8a1b17a428685fb12211abe1f886ae92bf00b44af846aa08713ec1d98e04a0830e14400503f837a10aa70ace791db1376670a8dd9020540f61ba8e10a0770ea41e54613871a184a335c66b1d9927e60d589f893c319447d9429f85620a7c4f049e385220aac15189e28133019404c5039808a0d2402f807a9eeb071c0e08af8860718ec1814ce386263dd2031c3ad00c5262e1f88ce28717021c1c5458384e2262a10dc583043540de1c684a8806f00e401b453582ee14d268bc14d1a2d2a9e5168aa6866f0ecc19b45238742148a81ac5c906f540ce0278c8a9d9302a40938ec893b307cc4ec5031820a40be023874e9d030e640278e81077d036602c861d076614ec29b81e709960362816c3990f031e041e0502b807e12dc7bf50198bea3e5c80c4ecf837e3b3a53dc0330cfe1b9453d8ecc898315ac26050298ac207ba813c5370ac22292812c5451d354076025901c9ccf0e9473346d5869e1b52811c50f1cad1bce1cc8f2500023a7a2eec1dd104914960ee85dc873b39fc37984cf09e60e742924fb38a620bdc3144d2783aa07746934f7985ea07da4fcc2f51ef10c0e319863913f10bbe1368fb2858f08cc18182ef058d408625984b7173540761a7901ca03f05844a98dd91cd940761fa837ca03710ec0a284628a6714cc0d984a6a03317d4233406f805e01ba252c4a50981405e1d9853d0a7218742a74fad89460fca6e4c005014d31762578512976f0c4c00580151b91) (ReplayFast.packedGroup 6 0x6f42d08a2b03560c4c42a82710ad216143548807019a065c52d88a284e306ac4a3820106e60d8413888a30b061462138c0910c86245a100c0910eca06ac18c8315127e136c11e82350482236454b88a7061a1aa439f41ab840216bc1388a9904021d942d7827112be132c1898931129a229c13688cb03560bbc11e8a2d0f3a2a220d5c09106e60c4c1b489510c663dec0e58955048206ac830476586e60da476889f485df0dcc1898369062a1aa43b282ef11aa25544ed883092bf25f44a6427191b209c445345af84022a742d087df11b216bc4af4aad92a22aae321891c953f138c4054a9d84022a5a54cc4e112992a5e4a680910c8a247254ac5a30b8220fa543c3c9146129d645584e1113d285649c86431225080610081cd142a29d403c89fc94eb080450a837306c2240428c4201942a28ac189897b0402200c270880f0b4206f40b886a90fce09c40ce87ef14b70a8c67b420189c6139449a817104e2080444f4a15942a282c287809106320c4c0098025062a29d426285950b26296c2728a5910b623b41aa8077032e1e1c06a80bd18d5296e52d809094eb0f2452c8a5b9026203c31f87fe94b313944674a53889a1eaa519c95912ba18d44904a3186260c5403c8354942f26245d981d3172128560e68f470a1e024403c88cf11a618fc45f481d919e234c31988d68433086440e4a11977a133c5e34a0b86320c4c501c587098927f646184e1119d27d618a831909ae0c4c5438a95099e24fa4edc5211aa5271e4a6893f12fb1394405495f86c20c641898317098a388246cc37306c205c433985870a211f7e118855f0ce51d961b98361063200841b488c90b821e5a3aac64312411cfe48e89510c7e2532397c84d0c7a218a1cdc2730fdd0a4614882971081048e2d282450492168c3ef4091873602441898315024602841aa81cd0e5e07043f9472f9a461d5468d412382462ec2246ce4d12be138c33c41238e5e271c246873f07360dc41b08013004a276c4f4812107b603440918d4708c63f12091c9c7004a0e6c39f848d13b6048400989e907b60344044808f0122029c0918a5914b60d8418c876518ca17fc4be476586e20d84012811b19ea057c65285e91d16123c46c412382420dc40128123025e02fc05d811f1a8e1d943b782b700f21dac100876293d30e7c01c8f5693b70e7c77849c781121cfc04780911c19123639f8315012236ac1cc8a9f153a0e6c01c8f73091a1b1425786a912f51d5673a8b088e7f1cbc61583151ac20e6c04e8e7516351cbe0488d6a8cfb0f84757448d83ba36c2048c39b014a0c54051809113b6123439f8bee891b2b2451f8bd48123027c1cd8091014a0c5401c867d0e5e0f244f489c706e60d842b38ab1155e12346e287550d891cbe05280910736027c33e83150e5e27a659a8ad712762d1a397c0a501220e6c04f867d00720c5439789c7988e36cc450c1c71fdd1cbe18a80a501220e6c04f867d0632135c46384cf1af119f64e389e900720c5445b89f5117e1cbc33e88a08e5f0dc41b086870e5e077428d844f1b8527a61b98369062a0f244fa89e90cf607746d88e1118a927d60ee8b44938f271c33e8b1b13d300e418a88a1838e22824e3c0390dc60c8425788ea91433b344508c4681230294048839b13b60c544e380a317aa2b2451f8bee93b700cc0518ac8938f0e6c048873f814a0dcc1b48315013e028c5b08bd5159200cc24681c717da1504835429b824a0a6a1cdc3131aa902461ed8013004a024403086c506e2054c7e4860106320c5c1cd85ed03ba2ab21cdc37102a63f241cd8ff114b241bc352439b86320c4c18b8a97153217b2048c6c501220c4c6ce839b0626343c0528313165a00b418a8e4b1b250e6e1898a99152e0dcc1b08369024204c40958c97138e334a048c6c5014a37cc4ed809103aa34aa048c121026204ac04881d5196d02461ed837306e20d841b48025062a3e2408d809f10ae057c0488c9917fa39b439f8ec48123009467a831507ee20fc54f8aab14ea294c029839b15b202424edc12106e60d841b48b3d146628c4098812b15d22bd44e3c3f710ae20fa14dc03d053524461c289108cd70714335438387060fb478349af810e10ec7fb49ad8dca1bfc63d49a787c240ca4c7c1c71c9925ae1ca8f8691b332842498c9e91ab41cc3f285368f9f123c50043d98016003c20283d906d60cfa36bc4931401108e2d084228d8b07646a346bb8c9605c411981f48ceb39bc1c2832a8c1726bc3f289ac836b017c0da84da8af317042c2864b0c0908b623787531c163d641168ede8ab7171c30542d78b0e12fa10cc8390c8220d210bc5730f9e16ac11686c481eb02e415282190d76208c71686d71bae03d20e4c0dd05ae19d20d6c5730c7e16aa07bc255017215fc15980f6819b196483340c3819a285410b89e901861d1440f89f51406191412e855b05560aa450b80c5131d03364fa80cd0402271a066c21713d2099c50189f512d628540618745103e1d0c716864504ba03341468e1d0b2e10aa066c3011bae0b5407c89db00d60722061c9f51406191412e88d711aa15dc4fe85ab0aea282c2bc89c71e9e099c06180cd035a072a2bcc25d0b5615d45058573142e13945098a110946408a10bca15140627d43228257142a27d4501821712d60a8c322825d0e8a207c2adc9c30302))) (q (ReplayFast.packedGroup 6 0x2ab441487d1035609de13b8a0b122509de3ff876509c6245a0d5c2d50122190c18c8315037a1da4139884d0b12245c102825111ba16740d388bf08421ddc13b80dd1bc505c618c83150b5d035e83a884701721dc205fc091103a02fc06b81598eaa15a206bc0d7035616840ac812106e20d8418c831300260c5c012858502e228ac41f85ed0b8e047c04681fa8737222c45341fb83f641bc5d9812516fd07ee6468c5f02522daa0b8c1ab0b0a035c0ac812102e20dcc1b0831306d2182430188570f3e31f206bc1fb035605640908013004a035a05fc1ab037a06ac0ac81210026009405f80d79ece035a05fc81d08d202fc42088af03560564090817101220c64189831712fa41541658e230b12224c229839a88d306ac2c284638fbe2a5205fc1ab02b204840b8837106c20c4c009802503f6118c20f846901ae141c0ac8121002607ec01281ab08c6107c06b885f11e202fc302446388c6056409081fb00260094067897d02e20c4c283cd510122175c0ac82ad062632543b088b888c7056409081fb00260094067878b10be02e430241fb837a06ae04881fb035607ec0ac850708c60242283c1fb115a218c2ec85070412164454a4863833607ee40e8091115607ec40e88ab115a28ac54a858d113e139c27082708bb305640908013004a176443148ad903a0244177c2ef115907ee0fd88ae8bb3207404882090b222a542ec82090b222a54177486381ae0fc40ac81210026009406b858f103a05c404886030b820bbc2ecca971135141e048831906260c5c31d85070b1e0fec17785a30b8228ac3cd450782b205c42ec86090c0a141c3b0c15902420dc4012879f023e33d43b0479f862635340938cba8c0b0c4c63e45d982b20484365450791ea02fc431446382420dc41b083130026009417789210b461704515883f0b1e164423180d711da216c227839b817e32520cdc1ab012105664ed879f03360e6c78a815911310e6e0cd85070f3e05c404885d90c820e6c04882c5118917660cd850713b61e7c0b880910c0a1764462c591118a0bba302c31302b626722ecc09102e20c4c6a889590bb234e20cdc19b0c0a02440d585068e5f2474322894c8c0b0244283819b0f3e276c17785a308be181418c8317145617b4397864510b606741778361062633dc14788831d1622d2397c9210e5e139c3ff472f86320c5413984e1122d0bbe17789290c762482177c6450c7a25720cdc50702e20244177858503361cbc2bc87690ffe18f440b488b92aa18f448e472f8b42276c18c83170fbe17b20cdc2ef13b61814257850702e20244189819b0332298a0cdc5850b420c6418983170bda20fc2bc85c70e5e066c67b828f10ea18f444542ef85de234c4ed837106c2106c23042ef8c0a141c4ed809106e20d8449e8aab05de118427187650836231a49ec5070122190c4ed87ff06e20d8454446058a0e276c0b880910c0a24f416b8a14927b0c4c26189390c8224d2302c3190626181449589130c8a24d2302c319062e168416b89130c7a267c49e450782e20c4c261881d06320c5444f8a330a0e22bc30287ef04e6240453a88a28c0b207444f8507115e05c41898d511456276c3cf8319062e181452d85ed03322992302c81d0a0e22bc44d86051082066c5014605903a05c404885911e2a181445585c1152f18e4459450782e20c4c2838d5095131da42c4846094b70b1428388ae9467207445349db93b602440b883131aa2175c6a64a038626339a4edc9db14050b5e18c831305ad280e4a881710fea234a4edc9db0f3d27d618c905293b705c430483131aa2053c51d479f903a05c4048879f13b627d43dc87ab0c8618f43de87c10b0a170430149f5903a1e7c4fa809093b720743cf809113b61ee44fac6450f55276e40e879f12fa05c40488319062e16843d5863d0f82267e51585ed0af125f61b8836108cd236631c894c85d30ba47ea479d86c2004c3ce48518f7a1ee431f87aa8ecb0c6418a8764906b267c498481d831605c41898361002602344ce48079466201c49486331249201e31c863f12c1043e3e887ab10ea043c3bb479d8316023226fc319062a14b426f4199832e0664428475585de258431e8924835706ac1cdc9590c8a249210cc37306c20c641898a030a2107d617c81f48423416c60e4201945a2a220fdc63f113506ae320875482e30c6418a81ab040205c410881fb04320e6c27385af918e09cc3f941fb86320c544a184d704e614b440781fb10690e6e100821103560c6418a821909ce0e6c2d787658a56135a2d7cee9100d0e6e5158091073618ec31c8271122e169618c83150b4a136c3548235846a380a1cdc319062a2524139881684e30c6418a839b114508662878a2b01220c6418a892d0b4a135c26d852b0d5208d4120893d061a18ec44f421182e208040d5809106320c54108827109ae14ac10c85af09ce24e4319893c8b5f28cc0484219862a0c640d5820102e2084413884d70a5a136c2a0852b012220742d781fb043116be189831506aa091c1b88319062e0da408481850912103421385838b261312138c271012108460b882010356024410882719286251c31f891684230c6418a84d706320c54139852b101e204c319881682e30dcc1b08319062a09c426d8211046a05c428c4569915e22cc31a889a85df190c31b892884e3) (q (ReplayFast.packedGroup 6 0x163438e41718cee255208ac6cd0cce024207dc0fb125211a43f040fb81f61f4423787cc81f711cc23a88f881c30c6418b871081930c2433440c78b1a2a52062ca2b018d025e4658a2b0192031404b80c78ca219840ac40978192232c062888f117e233c322825d012219344698097018e06b43a2881f01c21f2c4e1828d054e074442240e18192232c0628181012d031e46788d3111e097445f8645116e11342bb87430e3e22fc18b8315093211b478640978856223c45f88cf0c8a024432688d306320c5c04b82a7052a211443585971c45025e45f88cf111e1914048864d11a63a844d187cb012e2082062ca2b111e22fc18c831311ae18f416c809102e2233c331825d018a031c3b7842b0b1e0c0436c8f550f7e1ac42838575097e230a063c8bf11ae031c45b8413117603840c087ca818f097431e85770e8a207c50440c5917e235c0b888cf04ba18f45158371062e0da418a822b018e22dc2bb873b1c16095c0628845051e21ac08a84890f961d0407d88ba84af009c009801b004a0aa43d040c7851a009c009801b004a031c0e887a1054a2112115c319004e004c18b801b004a10ac2c78f550ade171c435828f0526211406587a082e318f4048865711a60aac31e80910cae234c0b8875b103e1d5c37a85b71baa22dc507825b083e1dba0b8cf51057a11b423787cb0ad222ea064c0c902e206345158a950b1e16142154171819222fc46b88cb0cb6024431c80cd119d0326469821b0192194c46785730c6205c40c6876f0a0e1cec1618371004e004c00d8025030a062c3e587a1023609f445a886a82e3234c184821a8193234c10d80c90fe608ac0b888c6845708ac469821b04ae235c45f88bb08de234c2db821b0c62233c32f826109be06b4410873b05c63f3a115c8d311ae16dc10d8631117e08ac4638257119e197c13084df035a208439d82e30ea6185c15e846d0ad21f2a12bc65d0c0908ae469821b02e3296432e88ca8193234c46b85b7043618c445f81b904da232c515865d02e2233c2b980c904561cec3a984b1057a20844fc87ca8457141c0c6876e8193233c2b9821b0c6222ec23782e50eb21efc38781ad04ae141c11589fd108a1dbc76f8f4f019222da172c5b7043618c425882e51c7e20843e5851d1ef10b9617284751eb109c64558a75113e139c138471d86322dc2388c2090b2215ba385c5a118c51b7e2e085851989187e47688e509c22382065c0cb0c3d1b3639788a68d6f16842d182ee8d4f225c23788b28be317c440b43fb802600943d280d1049d06961898013062e00940d283fa8cef236448e46618b0a2a52063c0c70b1e187a31ac58f1529187e189831708be0fea302c319062a175c26b452192aa148449f45f18be211cc3e24249849208f43584603926a139449645f188da11bc2b487fa8bdb11b4239846f0fba15a448545d9901e138440145d786e6004c010801b06d2009418a9073036214da2eacd4319fe19da2d7c5a10b4619822cec94d127e1384498458986322d8a2a9c1e918410ffe06f869f0d4e382c3a283ff0aa6141a2b4c317062a03a4206455586e20da40b784888a0f098c2d544dd84c6096c45544d5843618c444d8893089a08b438e849889631484752448182b20c5c18a80e91ee210320acc159043622ba0cdc21b03362582234c471121d0bde1ba878c83e30bdc0f8422d8c6a08b2228c3511e1d0b561c08bb6853f0aac14f42bf80720c8215ec6350f450ad61d78cb885430e9c2ea427d854209f2159c3ab1d3509de1bf88b0819b16140664251875e1352117c2ed1f6d086e2e980f6840b3cf430f40d9873e03620d3c3510be106761c4901883330c6418a8272821f0664401819d0fcd03de07b81bd02b203dc08781a70842223a0d3c8411416227c05f876b034e224c4478415112e12dc15e41a78836223a0c1c0bd1d51043e07b8a0b12f61e7482140f7812203dc31f81591136024407b863f06e200940c48121100e1cfc1768185031a1f4408d8777056a060c43a82070b720b7413e810f0d9a11b41178e37140a14c448b81a7105106260c587aa82cf0b9c13282b7061903de0cd81591156257417680f704ca0c343ce82bf0f720dc41b0892108ce114482f40f790b6056445580f70566081207bc1591156216c07b81890f0e059c05c820583161ee20c4c159031a22aa0c1c2ed0f7503de0ac88ab033625741768371004a1adc16180f70f0e060c0c487d902361ee413e87bb110503de0cd895d062a03dc06e80df0fb2120448340f782b222ac42d818b01ee1ee20cdc0910c1e066c40341ab89ce24e20cdc19b0356108420d878b082a24940de88f11216217c23780df017a095438586de8357234c0cdca0b012218d448985b7012218d42cd80bf0af606ac210841b0eee10540de88dd11f2066c42641ab812218d445f419b879a081425b84b10aaa086a0acc09105fa066c30781588337066c5058091155a06ac4b08765128e16740de885f040a0944469841b11e209dc3b4841508421564485878b13c2037c41c84dd05aa069c38842779272138c40941ab8122190c0cd81ab0eaa2ab47d985590ed209da0d5c19b035602443218319062a1d54414848105aa23e42cf8469037a1da4139884d0b12245c102825111ba069c45f84210eee037c78e446981222ab413b87548357066c04886430eaa) (ReplayFast.packedGroup 6 0x6ac18c83130b0505c6010895081ef1e9406b875f017a1e62065c4271f1e15a2048c09111e21ef422789248123414452987a480c300841b88361002600940c6818b08c203440308309043623c43c587bd124a02ec2278c8280c3062c1b88025030a046c009818d01a200841b0846100c2032c04b811f049e214404886550f69032e0c58371004a061408d88b50026063406886531dca03dc065411f86260c54051811e81970dc4012811b06c2118447887bd110e24943ee82db10bd018604b8313062a032c030811580ee0d52030c0cb00420dc41b084610626004c0128315031603440308354821f0c5469e8c691f2a323a030c19b05fa0dc401280a10612062c0c2811b049e0fec0c480611095033e2d0837306e2004c01282090b1620fc2e882b71dca062c06840cb80420dc41b0846103360dc4009802501460634184818b030a034408d824f07f61e443d580618f82238c3de402180c2032c04b83c900420a94066c319062a1674139883480c30334125806101220e6c06580c78792025a030c0610b42032c18c83170cae179c11e823106c20da41e58353039e11e44054061844a161401080cb06c20da42bc80610cae0f2c4fa841b082a10844aa86050b36247443f893111d21e0c481893f040e16f42c0849f01be11bc71e4061804202442bc822507362404505824300421824009802500c23b92010c0cf0496008404880cf0b46032c04b83c90d9a0bb451580c70d5220cc41a4021819e168c065836106d2193432582490d620f2c1a98013004a006c0108315036208c40e789c6819f032c1b08369019e15142f183cb0492043c2d08659044a0aa407083530836105421086bf08f21ffc3f587fb0fde1f9c3fb87630be20a3c0c1410f8196033c2a2824906c20da41e58605022a1ac4118810e822b18141b08369079608e4087c9c700f2073a067c0cb0122033c04b83c902e1033e04880cb012e0f240d240cb8ba60dc41b08313002600841b48025062a025c12b81d101960244177839b0d6e2404505841b044a28ac1aa81bd00ee043c14880d50a9e14343548cfb1a7a0a4c63440cb83a2095c06581151e7a033c11282450bc61ac40708a2d052234f2122c25703a2032c08a8225012e0b8c03c80cf054a3c54121c291021e3392112c20b0b8e0aa2067c1d101963cf412b8115019e025c18c8317058a17dc2f382d7054e01e40878a5e8197033c04b8319062e28ac51881ad01960b142f3810f14c1032e04b8313062a0d54067825706e20da4065817d0911032e04b80cf02420894002825700260c5c010801b004a0c540658245081a090c12381b10a9207bc4bf42618c06139c2718942848b033c12b817d01f5032e04b80cf0242089432b8d41012e01dc0d681d1019e004c18b80210036009418a80cb084e103411b82470362001412b837306d209140f3853d0a91091604b8a311ec2043c6968d1f0de6304a065c58f01960bc42e38290844b28c4515837106260da418a85f50d62143c1aa8239102201dc7b0870b021e0f6c5368a6f0e0229aa0e8c18b019d0696066839a819f0c4c18a8097019e047e0508354819f025c06786cb0836033c08f809704ae0dc41b08a2b034a02447a9809704ae069404885f500f21b2c2c780251c72074411c82c3044a043c51b81dd14e106960d282ee83a30dcc1b0831900420da4464883f0bca02443fa8170834b18c40b88a2b0fea0dcc1b0831900420da4464860104720914186411f85c6025a067c257012e074404880cf031a108417740cf812e0c4c18a8355012e095c0e88261023e063c1b88025023602440098079019a28ac0b8871d0a9e169416080cf034a1c2c3548978823f02441b8831306d2009418a818505de28ac33982a9082a0d5411b82330b8e120c04e811f02f5098612b81d101220dc41b4858505de06142448257012216140b882ef0b1e0c5c18a8427081a08dc121830d0bfa153a0e8c257012e004c01282e50cb6195c51882e300ee063c0e8858f0b1a16442f98e29021e109c2b4855504c20fea0e8c2e50cb6025c18082e300ee063c0028a2b06e20c6418b8369004a0d5c0e885e7048a20440bd811f05760694385435786e2009404b82e50602156c08f871d1462195c0098357081e034412787b90f2a139c3d7435785ca195c213837104ae0da424182e50cb6063c04b83010ab606941b88025023e00143c48e1e8603195c5158313062a17dc2f786b106aa169c11c8f6100ee069421342e584ae0dc41b4830105ca178c2fb85ef06ae04540c2848914561ac42d380fb11521ed21abc0130b420aa40708a2d201a069452b8aa1049e0f843d2430186e200947c4811f0236171c0c282a902290b963da80971b9201e403b82570c0a025c189831900260c5c01289c70b42161420d84bf01a224c412784b3154e179a171c313062a0d52161c58d06320c4c26242a98b42161441f42918522219c151883c854f0d840098dc9011b053c04642a586320c4c495429387c2360c24a835684fb28b453442578b46170407080970626004c012831506aa28c403b824b145620fc31a80c701aa095c3268765021e187c2a785fb0d520284130d05f07c22d0c5b24257812e28c41258a2b018e20d2125c5850c96118a11fc23f115e0ac4420423f85560a8c42f422b8626130a0e8c319062e08fc12585e6835b))))) (q (q (q (ReplayFast.packedGroup 6 0x9e0488077003602fc3258319062a135c0138079011a025c1a98ef700790246046801300ee025c00d837306c20c6418983150a22363c20d84d7099e251c2be88e4811b01dc16180130ae208644fa4079802615c403b85a1012e006c05f8313040220fc012893113ea178c20d89510afa23a2012c01300ee025c2c0841b11d1004e03b801b017e009400986590cae229a009c077012e006c05f8079011a194c20d80cf0316004a046c025115e023403b85a1012e006c05f837106c20c641898317062a106c2d6841508c2224c44d8665112e0f342268e230b3e0f8c6c58a8d1516219c383883f0b721ccc01084cd09ae228a046c077012e006c05f837106c20c4c1b4865d0ca2226c457841b082a118444986a7090611346cb407980ee108404b4025804a0bf400d80bf00ee195c1b9809106c214543258097062618142eb808d1b4600f401380791ded023603b801b017e195c1b9809106c21454046409180ee161411285a1003602fc4fa85e301a20384148402580ee006c189837306c2282c28c80dc8027009400980d506e20d84230801b0626024203bc07701e2035c00d80bf0cd21d94331407781e2035c0658097003602fc3188313062a250c4a388a30ae6097433483c906aa16ac03580770e861dfc71685c51e961f5424088fe81e3035c07880cb01a203dc45180f90412082c42a828f10f503e606580f7122e03c400d80bf0bde0dc418983690d622a542d38811129223fc2378a8e81ef03c400d80bf0492162206bc0f1003602fc18a80d70cb6092407b81990fca20d207bc01b017e035c32d80cb127d035e06b80f1003602fc32a80f681af025c189831501ae045418a80f10196006c05f8631063203dc29f84d71286251c4a4877f122e15cc283873b0ea60af40c287d481ef0dcc1b0851681af025c00d80bf0792197a048c0d701223252078c01b062603760468d5081af035c07b40db805a41aa065c0cb01b5023600d831301ba34e41b0801300360c4c046899c81bb006c18981e119cd036e26580970b3a098454385d88197006c05f837106320c4c065822b01b6037449084c50b26165473d811b10b6065c68340dd819606e40d6895e81b7139406540d1803602fc2fb831314fe2a0435840cb812e006c05f863106320c4c18a822b19c60f2454381ad06aa204c40780770ae61d8c28382630e7a208c26285930b2a1fdc3f380bd05623d92063c211121101862d38422804f14844184021803602fc30c85d68037006c0108079012d008604b801b004e008403081590cd20b8c20d841501a20c6433283170b5a388c1dd84210c62036c474844d0f06032c12d86bf093a068448180c710fe1c8c2cf80df040e1b1a06dc02702e10346013891c819b123c2f440cb804e018445340c786320c5c16c82d312aa388c43f40c59cf20cd200dc02100c2056401385af00360c6418a86690cca16b401e84db09ae08f430c883e807b24c454f893e804f009c0c480cb00c2009c06285a11456006c01081590c6216b441f85b5019a036c01e88f511c21fdc47888930f4a15ec12c80f0807b018401e80cd01b60094077801301a200840ac8027012228ac2d080970b5a20fc2da8371018a0da420a848306c2118431880dd0afa031c44b890f0f4e096c078c2ad0b6503764b087bd0bda02ec64f40c781b6033451580270b4200840308159018e025c18983150b5a20fc2da835500d6105401e80c50c62037445986a709a9037612d8f4b0d3e1a8411686f50f820ab46ea40db804201840ac8027019a02441898315018e025c1aa806b082a00f4318889b11ba249447c87ab0afa0f3415680bb07ca1c2407840cd80420d841b9801b0a32025c013841500c20dc40628369090605f407d811f1f31032e5438096807b00840308159004e031400d8631012e108420a841b0f161ddc3c7877b0ee61dc42be844d045a16dc3a584b30bbd009e00d8313062a025c1e48a3106aa01dc01e8061003609c404b83c91462018401081590cc61d9406580970036009c207861e804f018426e809706260c541aa806b00ee009c01081590cc6033400d80dc819b008403081590c62033410b8743051a0a541568e2d1e96171443887a70f9a173414340278036008401340cb812e0c4c18a835500ee018401081590cc60f6c065842700d6006c318810f09ba036c3a1827b01bb098440740db8e3e38b4010806102b218c418b831501f203cc06d80dd07c210343e8846d0931043e04b8313062a0d5403b801b007b1e1c3bd84e70ec5009e40981ab12b1006e010806102b2282c3348a0b012e0c6418984c50b2a164c26184af004201840ac8013004a0c541e4853f06aa08fc03b80d500361b4c01382c919fa198a013cd3d007a043a00dc0270036282c04b83c914620c54010806102b20c4c261853f1e6a0c64262859306aa01dc21384090aae157c2ca82790cc6188412681b7013a07ca08dc8ed089a256201ec03d1ee50336010806102b218c42b985070b5609743b5406183160c4c18a81830436033432e809707920d54030840f083a1954010837106c2119c1b88369090601ac3188025030a0c2405080fb023622a43d387b90ebe098c1ff8f4a819b018401080cd0b260dcc18c84c6819b025c066841b00c1060e0308021030625640c4c41b012d060e0108061012e05c41e48a311026) (q (ReplayFast.packedGroup 6 0xe4c188812b086202048098001000600947618113099a16fc16e811e833703340ea8af700a6017482f40cd8336075413982a7072600e47ab83db1ec61c1439c86fd0d0e0aa4066824885531ce437d86ed0e061bc40298e9308d607f4270905f092a114c32440cd80a6417c6e68ead013a03347418bfe84e70aa4139819b03aa0a9c156803907261c147b18f57095e0f6c15b8d2b1b9a04ac63c8cb71d062c2215bc53f1e310a9e0ea8ce684e7066c0ea805307260eec69390590e2a0a9c6e68b05209a27a47e88c74833709cc0ea82ad0336339a156c1d919c909ce0ee8272855307540ac8d0d160e07540ac82ad1a52373463b839300721c147ab812b07b60aa2156c1d502b20e4c38a8d330072066c68087051eae04bc09483db18ee0aa67418cb48403180447b4183896e3dca0acce151d223a3c0008e9503aa0aa437e868703ba05640c183850402027457b4201959a30445148eb317e1060e582809d1829056670a8e911d1e00040ea82a919ce056404e824882b33a5437e86e31d1e000418f83db0d0e385428e8393030608041158ead1d060562154ce950dfa1a1c371851d011604841dd81dd0552339c02e83ed160a40240ec8af885530c7c19082a707b612bc7448e008347376c0d1418981520622153c00518290a9604e8ac685272d6c04e8ac285231a14759428f89f6213a131c53f0bc63a720e8c0591bb61bb404981d11cd900860e3802080eb10bc24780751e5908ae6058d8317e1060e6058e751599014e02987390dfe19fc115809b0142098c7fd8ace80a7014c0c181d707260a3c7768ce6851f08ac633405380a609a609d848a830709a4115806b1ff6060a134c26901422c5c050804904f62bdc143c1d3161509ce39c86fd0dc633c47828d5084c30f8407d424b8cf6394a0acc261180503365f88f9517ed014e125809b04563fec5f9824b1ff60e4c1e086fb0dda3ac41fe80531bb6033411581711cda057c0ac88db1911092e06680a115d6026c050824b159d09c60a8848a84d30284124c249161909765948f771639033605080cc822b086c42140cd819a09747fd8b12819b09a406680a104e23fec57b8115013609ca08ac31107261ce437e808109e23fec37d86ed077624ec80f8e9308d62c6408a8b14819b09a406680a1050e3fec57b80491ff6074c13d8b0a850f3fec57d87390dfe19fc6f48b0c84f7053c18542738cda2b3a138caeb0cda329a134c0a104562b7439c86ff0cfe37a4633426397e237a4565418395ba1f4c633415998b6372c64240cd819a05641c98eed04b903360ac83931dda03341158c5a819b05641c98faf02b2141411583bb000a03340508aca819b056406680590622060c282822b07260eec39c8e9f0dfa1bec0f380810dda13c419a84cb190a405c644425d8456320a0acce7502b1062602c818882b3026c1c9815901420972130c78117fd09763c08acc82b30e4c0ac825d0f0232ba12ec22b072619f462d41598142056212cc78119d905661c981590f022c020acce150726096414d8159078109661158adc84af3bcc081424f892602aa125c0591c2a2c6439c86fb1bb61bb47368dcb1dfe057c58a83fd11b509267ca8af6848b1abc121c98b0f123ce211cc13b1c3108d63708d82845708ac11a8149047108fe0eb81d31a8505260a4848a8473028404d8c0b0cda2b4a11ac0a1200e08ac11a805906621ce401286fb0dfe132c6ed867f1cda057c1dd8149091607341aa8afb098628340e389bf0a9e01cc32e8526846b05240e6900704560eec19881c10fa6122c1aa8b2b098626f2115c0a1045508b61d980d684571ce437e86e31e0a39d457b421b8766086a112c43f035508860198f32843710fc28181aa843313ec6d3421798ea06dc639420d8bea415c74340ab815637da0a1c601055e056c0158f4c820f041c05681430f8d082e132822084130014613420787663b4c40842019a52385460840ab81560f120f0d02f110a09a47b040f189e203c2040c0811ced07460af81e7066d004e00983c681d7004c07541cf802637d20e4c013128906de0098a388363004c70341af8026170a0d6c0131d3106ae009837a8053004c01441a5876a24420cdc6010335068670886e083373c7c106419998ba19e20cbceb90639063621783bc83131c846e541839d8e3a520b8c1e91d3d0566188843101021bf437d86ab06ba1bb442c895308d60b742df84a1023f1b4427c411b87c20c3c38986e306ba116c46884f11ce504560f384cb202d03360b080cc821f004c1c3888081f704cc38040f9885e123c22c40f7807e24ca078c5d31f5501be01886fd0df61bfc371867f06420c7c038819300dd0386092811081bb00c433540d78c3a2352068c37906ca100a067c55d088d032e2f18dae818b04e417540bf8b2e099c1134097835e1f92048c161074604ac6ee408d8b260f3a03cc4f31cb901de11a8f6a807b004c45290350c55009e12d81c910f900961c980c50e7100860e08b06803732fc3344013803602fc04b80770026195c20d8a0b004d004e0098571004214144fa80251261009e0098027127216044784027802615f42bd88e0804301dc00d80bf004e008432585d68043009c009857100ee168400d837306c20c4c04685111522008441f402780ee168400d80bf06e60d8418980271b462a4c358808d0a21) (ReplayFast.packedGroup 6 0x2e545eb8bdd17b22dbc25b81c109220e8c21783e111a21ba437086e70ce21b046fc84e908ee18cc22a4081806e02046a542eb806e088e69e81d905d501067ff8040806f0ae451682230712060c01b82b9145a017c0408e65069a0ad43ae840b080a032c19a8b4d16a62d6c5b08337807e12dc7b7896a806f0ae41118389145a00dc0c1c153075e0d3415a906d0bfd00de15c8223135e0e2402f8081202a39941a682450eba0ff419b8037142e060c1988ed920de1a3219bca1707320f0437e86fb0dc61b047828b7b173e0dec5cc433183b231a2111c2b90102088c1988361069a09441b98367066e0dc66e6837086cf39941b3437383aa302a178c13105e10dc60ea8bf086c30cc41118a2d0572017c1b08e6502120d3415a875d04a20ff4205840501960dc41b9803907323dcc76c84b70df632bc6928d2b0d820dee0b08f3a86e700e41cc8dcd1eae3dcc76c83db096e1bf43438ead0a3631640908e6301a608740e543719c2e417c1b4c039073237347b984b718cd0d86111833105720204732834d04a20d841b3ce630296385c0e583070f121eca1b0c36103aa341a1b0c39906af0754684880918d50cc611182b901020cd4516805f142e04241a682b50eba094420584050196047c1988e630396099c01c83990d8a3d5c24a83db1f523c2a19bc1d518210cd60ea81d918110cc61cc80391b9a0754362884918d204d47854183873200e40c14223945a0ae41d7805f010239941a682b51e6e1d7426583fd081610140658335066e088c1988b4c844740b45cb8b7b173e088c5cc433796a62f045e48b7f1786088e218816104450cd670b8ba306622e5c5cf8b65092a3e72198c03f0661032e1d7906d04a214fc18280cb04090cc625b81c10e4d06460c8836700510c4e0ea81d919f10ae6124831305720924040808d1a9200e40ea8c0d07323d5c0ec83db201233e215cc24905720c4e68881d517950ae61248081011a085401c81d5181a344c1cc8dcd1eae3b6463683db0dfa0424021874f0d0e3ab4656421583aa340a046cb55177a40b45c9408180ba02041a4805f1e360204189838510020d2402f875d1cb612ec25e83af20da09443f1804509f6104c81c8dc7039608dc118823304da0aa4046817b1d4e063c0ae85eb0572006c10a8bdd063307546914313870a396c25d84bd10020f6c1d7834920da094402f875d0fc6011427d8a2d055202347328ea71d7a042420587e9039609b43c4818f024205742f5801b057208546b8801b062607546988c9118f10ae61d784fb05710c4e00d83af09f61c045f48215057302c447940818492355c1248d59145a011427d8313076604241a880cd1fc612ec0408f5507e619d431180150a7a0ae43f44313849201141c2831506a228a47f183db03aa0c4a18bc1d31a810c561248ba4862731b46488d1486070e541cc8c42860301141a883e91fc5007e1c4801e85e312442178eb685df04d40958c0084333dec10c862b11a90bb61c282290b2e12f478142eb83a62e52172c3890876073a171c12d17050b7604780a685b707647a48d3c854b345c805810507e217d481f4273829e34f205dc0bb1d89098e1c284fb14aa145428c853f0549092613982630092000c124827b05b3074c69e427384e6098e16c826284e709cc050800304922c44018866b1a9509ce13982d980060b5e0ea8cea85a7027461042c19ef60b02162c20309de0bf4320864506062882161c44709560f5c01442c18ad6111c2ae84c4857b071c0e08ab6856f02bc0568446846b384411a42ada05214e2139c2ad04e6028c15b40cf835e033c30342b780063082156c273169d0aa60438443035509ce04d8272854b06bc30340b1895600a41eb80b08527071c5884241896e0902140c1d319d509ce04f826380062e9a124c00319d509060198551064108968388b90843309043f28560836b0f8464541a5871213ec80a83b7204e073a0cdd0111e9105668378922823f076469f411d87760822089c59b0b3e3a8a083c3f30c46419206bc3890a7e0862060c3330cf6222204bc48f1f8d020604b81b50fd1014e27f822480070204001805317190206336800300a62ae40ac80c10102413c39c87030ce2033425783510212035c0e084ee81af0ff42d484288183041c040800300a60cc40608113023a0114516835101ae027451a8b5b117a19d206bc0cd09f6125404e829316c20ecc29f80d6823b3cb438186710dfa1c4c217848f008a0d447f183db0e02115404e85d30242033425d84af008a0d447f18385145213ec5168a3516920fcc0e081d3024e13bc5a88b4b034e098c140844516c2174408e86410a5e06144fb41138006014c7ca811e8183044c0ac8045010228b4001805306a203347f183e901822d7c5278be7010a0692060c081019a12bc74a87030ce2070406041598006014c7ca8ba2823f02745a94113820e0204089848f0006014c19880cd1e6a047c1528b5e823f0d4426789fe8227041c2478113135a3c1200fc1b7003e393a083c053020e000c55c41138006014c5d141078006014c39c86fd0dc63c145d1805d175103361c288608103075c0298bad0007000c0168e5e804b0e241f8901b0489000e06681d503362bdc39c86fd0d0e3acc1a881d502b207740ec8003004a390c633402599fe31d40838cb280071ce437e86ab0d0e))) (q (ReplayFast.packedGroup 6 0x2c9a0a0c037002200f405880cb206e2ce40a08183161905068158b28822f026c62040b1802200f405880cb809209ea058c011007a40dc05881c10136073c0188f331332312a058c011007a40dc018809b022e401460e403d807a02c41248037161d02c6124803d01f200c40e99005185d00260378008807b03e401e80b1075e28b427d8123002900f601e8011006e032c05883471e260f6c72081d3164235045768adf024e1c02065c01104d202c601b803d01f2074c568902d163901c629f84fb03da0044041838d1c6a223403283af1dd614542f78dd309463c9c77185370a721054327819680830504065403d81f200f41d78a2d09f6048c00a801101060e3407c80410a7e13ec1d78123007a086c516840716d201c40ac860680e3004407c803d0162020c1c68e35038a101c5b484fb075e048c21e8031145a1464257894b019e03fc21385a90b0e1314771804d00e2383c340415992b6161421380ff019f05dc31284868163401c00840818c860a546a340418022020c1c68e3509f603e401e821b080e2da4040828f053239f201ec03700220784020853f071a00f407c8083075e38d4067856b09f6048c0e68a2d068e3c4c1f985cb0916062c0e380b102b2124c18b4159834626e2058c1d31a8d010601b8011071a00f407c81e10092390427d80831c6a0ebc0e6804100d205641564041875e01042e583470a6e41cc3ae8e5101d602c20f0c03d0022020c1c68e35075e078429f80cf05823df20f0c03d0022020c1c68e3505823a320acc33b038a2702020c3af0081020628a87971f2d00f60088269007a14fc0088083071a38d422080f902b202020e7cc371b2e36740ddc04f049d0566018811703823ccc0d240818fa6020208bc031096e3dfc7b9848f092a0e6462940e3808e050418540cb911a01941d780cb1ba63c9c7718417081e40ba065c44508820adc0238e2916f23944392403d802213ec1c681bb007a163428b403d81f20044041838d1c6a0ebc27d8ed1145a06ec0ac80e30242110401880371ba6128c2b08537007a073c327830b0016011c77183410452105c0c7815f022e0a746a08f75072a3a1461680cb1861073e1c68e9c83770044041838d1d1a38d207cc09b0021038e1d784fb1da20044041838d1c6a1114220842d145a00dc28a8f97095e16342e98797039a374c25185610a7214dc0f386df0c9e065c07c80e314f606960e98c30832f019479381eb1dc6103c20b840b03c20934114827881f313ec7688a2d0552374c251853903ce03e41cc900081f330dc03a8c3881c700c419086e71bf2174c0cb80f907b60f840f0866b17f50046071801119d5066e0cd8c208347273431b89ce83371d1c6b240fd829603f20acc347070a0ebc27d8ed1010e0aa4702851106560c9c005858f0682134c6e940e38022035e0ea8ba68023092400880e3172600dc57e8a6703460e24516819b1a061ff46068085039e0b940db8439086e3454730839501ae227468d815918d9066e1248011006e038c57e81a306360d540e681c713821fc429f81b71a36345424989ba81c700445c68011006e2bdc00881a3006e038c053802d135e0e245168085111a073c0db8439086e066c29f81a50c02395467341a5945a285c36281c31cc2124c1ca83f91e1641bc198419b8712073c21b8439111a28b428e81bb1cc2066c4c440e3806e068c00880a7005a26bc1c48505145a13ec0428065111a073c21b81a50a7e038c7ed84af0cf23dcc83783951fd2085a071c1b7005a26bc1d78389145a13ec36281c3072a25ac2498f731eae1bf478584af07b63c7c090906f11920cc426984ad1dc6038c7eb41c383b235020d2c085036e22341d7838909f6145c0d284d31191056624981588023075418a8037014e070c0ea81a30712073c21b8439145a223404283af09f608947308e5511921174269832f002212b20e1c99906ce07540d18085036e2eaa0ddc3891bdd068e01b81bb15ee06ec67681bb03862e32085c399005a123c6e683bf02161bec0d18f328387070c0dd824919d1070e01b80a7038606ec01b82bb091e07340e389bb068e339a178c1c709d5070e0dd81c30ffa301a0e1c02d05e23cb437e86e3064212bc79183db0d0e1fe409a81211b9a0d646338ce5020a05ac0628dcf0386034a178c037014e0aee0318cee83870aec7be41bb83aa2ea40e181bb006e07140e682f1091e0dcc1bd439387fa11da1bdc1c305e200c4065907085e300dc0dd8367038607340e2806505e22e8c1bd84950e2e2fa41a3853f13810dee1b381bb006e070c0e682f1174607141b9c34713750bc603182f086cf00dc05340158e2e0d1c00580150ce90d860968746838700dc55c41bb83aa0c520c9c135191d05963e98c4282c71f4c620406f82c2123c7404009861e00c4027807f091e3cb474086fd0dfe01bc0b181650dc619fc79183211d9a0f740e181bb032600221acc039072a123c7ec8f0a866b00fc25b872685e33c143728359175500de04e803685d70d343ae42c39cca30e215cc2c10a3206bc0204183807e032e7ad8b86806f028401b408183a630b2020c2c3088e0f4c5b44037857200dc0208389044628ac0c140418572017c1a6875d080a102c1fe83af1e6e132c12882b51cca00dc12482eb010201040658367066a075468e8d231a3e0bc4637433596ae) (q (ReplayFast.packedGroup 6 0x940dd8ae71646084c17f89eb041627da04bca2d000e3d247f081bb09fe13f4517879a801303140038009187a0cdc60b400994fa08946a9809703a63624541800901422c8a04bc39509260f0c37e86e30e260c3c03f8155014206ec5738b3b1f72234475f8097095e03c2112c07f1a1a34a41878f2d1d7e1bf437d84f10e261b8c1128d010bb60d8441d8097196a04cc1ed903118ed08961c681550a2a31dc25788d0818b03141128bc316b640b45cc4225818a07160ea8cee818b03140e281d5169d07168169070818b001c06281c5180e0e5424983c30df6376c3818731071207a46f688e7000213c47a48515142e12bc7b941c599e608940ea902d178d0316062810b99de07545d540c5818a0cdc10b40c5980e085c08583950926001c05381e907861c0c37d87311bb61b047338ded1c5600045c6815f092607a430883950c623c2c09081d920be071450f8cfd0506031465441c580060e54249877d18da0d340e2410b800e0cdc085422583aa2d7a085ca7d072a124c5ce8d29182e29cc08580390efa2c1c0018f0b18ee34640958e171969085e8388ce683df418c50f41ed8c22287a0f5c5c90c4e1fb45be41e19f2e119a0e7c62d0c4e08cc2ac867281d70ed43d4400f801e03aa0e2c3a10a51005600a84a681eb095407a41b78a0a3ec209bc255026d04b603f86f88187067c09a812d1701010606180410c7a27ca0d1ca2d1535067e5da8cc7025636120cdcbb51b0a35ec6e68c8e825304a40978c60832f065c5e68b6d024e2e020cbd06f18fd060e69d81d9174903ae1ea80eb081905660c5846682830ba407741258922358a08bc05f069a38ca087c05f021e0d3408b4123875e0944836811780ce39a41264071838e01c2073c0e7005104461fb80d2821f169c7c640f99a7a350436b8d4681df41cc0f7853a816302c469e40cb85f20bd429d40b19f9a0b8c5eb4041943e286c31d89f6806f278c14f89e7052e27c2008c2b105562792003c0070492355c008804101060e3471a843909f60e2c01b815502b618047ed80ab81560a2c055823305ce2b9416840ab859e0b341328ae4806f001c01b8b11000e004402084fb0716020c0db80f91a7a032c05880aa819702c465e8c21190204446b240b1871a0912055ccbd024a3202020c037000e2c440038011015605540208d1d18de03e4607827b009e01240584041802202ac00380f904f6012402040b1836a3412055c00719d6001c16c4073833632f2038c04f07463b3434780928083352c06e8c20800f09240208ce9008200440418007036e00dc12484fb00e20abc7ed802b009212bc0398f911ee62c92039c4fb1fb612bc1578049005640dc04181b701360c0c6ad8f73186a06ec6c94071849200440038041010606dc03883030f0209c412481d31af501c61248011000e01045168071072a1e046a48a77021d01c600880070082020c0db82491ab5010601b804115ee004404184fb000e0e2c07c8041036e071c0558073072a01c46558257181501c60e3807080e734241108c12808300dc0088007010606dc02080b1055e01240398b0c816300dc020828680e71e041ca8b1480830044003808309f60e2c1d781b700820abc00580490136071403981c50062353c1ca8cbb208a3072039c335099640241a0840f068901060088083000e06dc055804100e502ae0088ff9000d01ce0e98d38808300c425b8f73072a0c5a003c01100820554003803701f201cc5808acd15b60e6413d80490cfa2bea039c0f9000e0044020903702aa00dc13d802b009201cc7e58f33182101ce03986e50dfe20541e08399183101ce802822a80830924003804119d1011e2e782848083001c01b8af7000e03e40088041200e071c041838d1c6a28b421e821b075e13ec091804700e601c60198f33180d011e04180491cc2098a020c041000e00dc57b4041800e33b4020801109f6012452a848b01060ebc1318007006e03e40e690070452062c0e38047091e31cc01780aa808f12bc1e289b51372272438182a3135607f429f850f0d6a19c46a38531058901060038ced0022001c02090070161010601b8007039a28b40208ce7145a00cc023848f092a35046398d31053601c465840479f020f84633404180ca0044041838d1c6a0ebc27d804700820ae2058c073006602ac79686fd200a1b8c11540aba00a304a039cc6b1816018e0179004807b00cc8024007806e09240038b0f000e004401e80b1071a072401b8249039a032c1aa803100c6362c335811680c7055404d814f038a1f4c4ba8bf9024e3012003c007007a02c4039803701562c9c3c0839900c62b52055c037002200f40588073000e07341c681c9206e055407c827b005602ac5708b2d15de070424a8127029e25da055c4b71ee63dfc1cc849515ad001e01e800700e7032c008400781620ecc008803d000e09ec00580ef1a99001e0188011071a13ec04180b1076606ac21681c9007a40dc0aa807304f6002c0e28f3301de30fc5fb8c03092a02ac40a8127000e1bf437f87130d6619fc22b84591c92174c05e8f7d095e067a077cf9f101901ce008803d01620e3427d8083076606ac21e821b02aa28b44468fa10996134c2b785fd0a2e3df429684af1296161c3a8847f038a109c07780730d0219c417840b1806e004401e903701622ce40a0902b0196) (ReplayFast.packedGroup 6 0x27b20fccd6703f2001412a8c2082cf07a40b340d581aa084c6b64249872a3bba109c1650492035412c848f0425096605080d502ca0924099834d0f9d06860d08f04849303546b341ef839a130c0f740d584b2018c06a82490142098e0e684c303de071c4e8809b0b310926124825900c603540508ce70fa62c320f7c1ef15f509661248165072a0964124816500c6123c26184b31431095e26184b306aa281a124c0631a9600141248c20824b0c3c092891a8493092412ace471621092605080d4842b085411bc00317790856001821481ab078406a825483c704943a440d583c60354031834d098612cc50341e380c62e8c06a81e102ca018c6a6806b072a123c2178f2d0efa075437d8c6b1a1e1b0408081d9049233da06acdc900c628ea057c3af04a21d741a081cb046e099c13a80d5015e0ce2099c003104a2f42031c13300c6078c0b1c0031ab904ce09980a102c5084e0e68ed51391058e0318347039a3b544e041338266017409983ed07060d1c053900f0946217472b842b030e1192099c16303c6018c553816504ae2f8479686fb1bb6123c04e8b5d06920114084811712da084c6a183611712385c5ba81330e020f6c05e8f291e9e27aa109cbed021225b4526806b051a0c2410989f717d61a8c733425784ae35b2109c05f0eba0ad4202821284af10bc2478395078607543be86fb0d8207646a1806b021234d4124c30913ee25b435180f304b611ec71686db1411058e03185d5014e078c0b2839502c6018c1a3900f0456012c1fa814b020a0cb406984a30b2a0a22115cbad038b35b43be8c8682c7078c0318165091e35b2031c063014208aa031c22b04e2078c0018063161e078c0b280630456000c04d8163091e07340e241639662058c6894063845601243bc806283db07045844063845607b40f18165039a0e1c72c8063049237c20f6c1ed045509260e381c115ed018e6118b1300c6320a115c16503c60924115425583ba093e0018ba4849302740ee806b072a042412783c30df6376c0eb81db0e6e2e7c1248b4c849f01742478d2684930c244fb896d03fa1a8c76d4245800631fa05fc3f5017d08ae115823383ba2ec2115c1e302ca08ac119800303ba07345e682bd1be108ae0b281e3045608ce1f68ef90e6d08ae1a3822b009604141fa842b065a217480780a6845708ac0e682bd138108ae0e6822b1f962702115c395091e1df40ea89c9038e2b6a0f1c1e31acd089667e82ca8427179c10241e383c60782064c5f90191082e2ae84c083f302840f040bf86a202fc22841ef896a3bd20f1c1db04e6122a05fc04510020cb41af885d0fc5008e77080bf00f5003e011800e83c3075c0ee8b9482cb35940fc816503c2367c0f78b3e83c305940fc81e10136353c58a8e47184907860fc80a702ca023c0ee817282cb35cc0f18d6503f2000c0e681e10136082c59981651a29078e6b281f9039a07840f1820b868e27020fcc0a11f31078e0018bcf03c634520f7c0050066401462741ed868e23f4789900f094625020f0c1c703822c0a0b9cbc3000a2d6a0b3c1f313b904b673381258d3204b204bc021001218c4003812502e6184404b87ed00ba073414989d2812f001c318809700120e140b386270b9621ca0e2c1c71391059e3188a270c8618fc4fd8167144904960b986110042001c092809682e700fc010c0070926025c3088173000e02840e68021139105ce00380090926000c04b861102e506ee1808e61019905ce0b98347140105ce5e981d51a31059e83b9067097a3e2a04bc631012d04be2e486270b9606aa062c3890072146c09085131f2e0c8a05cc007175d02de1d880650c220e5424986fb02e6148c36081e709961d4423e8344812f287c71b87ed039e2872004c0090136025c5d581c5012f07840dd8097018a18440048631000e04fc04d860d016e0bcc4d081471a7a0bfc4fd816705ce0c344f7826f025e25c405c8b6e825f34f40978c8083c3031400481e1018a3e0c0dd80c50c62001c0f685c905b507b606281bb012e054c30889a120de3fa464041bb837603140f080088377025c062800903763e0c0f68d57013a159c58841ed8c2218c40038065076207b46ef8f5d1ac6124450f41ed83da358c2488cbd025637ec640814b132507b666d843319b1078604d8ba6837703146a541738762019424983a10c221c0c37d85230e621b0426588e7068a0d6c1c940c58376025c0048631000e031431687ed1eba02740b9875103c20e840198c5d1ee507860018b0e837700243188007018a18b47ae81730ea203c60018d48818b025c24981ec812f00fc0048007013601dc0ea8337178d01de0038cf2801300246b280090c62001c0dd80c50c2201dc0788d3d05fe07cc2a981e080ef18442a98631000e025c69e82ff03c23d7403b89fa83c3277c71b89d4812f18c40038155029e025c05082830922277c59b8d1d058e06fc0fc89d28377002406bc0d719d50316004803f800e35a2004c007018a00240dd80a101e2350401f81e103a6304a01fcda11a5e31445a0803f0ed906ee0048c25000e031400481bb0142078674a86fb1bb6246c58a41bb9a5e36fc628849507320f0c37f80a10cfe3b3c5a040f182a20e3430081e0801300243088493018a18c40038097871a07ba004c0c5000e002461480070142054467980970926)))) (q (q (ReplayFast.packedGroup 6 0x1c49d8bda818707a41ce40b1805202746b580c3021211b403580b1051a0c240f98d690aa627744ea89670936096c3918eab103e375a061c029013a0ecc10380c31ad629e430e8d630a6a034407740c38052081c1d98e65013a030c6b5861d01e60c247cd8ff30b5a174c53c811101de039411680cb0e52033c0908cc9085a1054482811501b104661cf81d081b32d5c06c8bca822b3acc3458df908b60f846a5411186ea3e9443440f3805235ac48680c3016611240ae8d3d005203cc6dc81e517b903ce69e82070766027430e80e50a0614040798365008a0d4419483f303b2291a079c09d0766187407283750e6a0de4224838f030a0452072c0ef0282032c3d940c3990200a41f582070766042404e8d6b0c3a02c4184814b0f66083c039817710d203ba058cd3d03b62252039c21f022100a6050802880b70e646f0402980c600a402e8045070a0d445148fe307b6016c5d8831903aa34c463c8c911a55016e1a8809d0212001c7aa8073019a12f425d83850602016c51680b080e70d440848f55019a12f425d8301070a40e402f8e711e6e0db41b787b100e615ba02dcc2100b60334257800703d2030c118823b047a068c13e81f70396133c0e0860a81870e1406684bd09760c04058c56f1c4a01ce2f1851680b7001c1dc8385145201746248da91b6a36dc64e8aa9203e069c66e402980b600a40588073179202745ee8b61205a2e7a039c34d00c60c6404e8389000e07ac061807314023ad45098d31183211cc064c1e9012902c602d80b117922fa45ee8be51e5a1bf43718f05173d02c602d8029069a018c18c809d000e02c4061c1d51a1d02c603980b1072e1e0469840b194023ad42478d2a80e7315c8168d3680b700a403180b100e628b41a68109000e030c1c485f500b60a941068f6d013a03941ed80c9178e2f0c5b58b5303f624bc5bf40c9800e3fac2578ed70639030e0398007013a030c5e08bc7178604645a940c3869a030c0648feb01e62f7c33e8b7281e70d34500848f01e62d6208cc48f02cd03261a6809d1c2e3fac06180c916b603ce0f489d8819328041e0848f0df62d645c28ddb1c61030e5f387cf17c502c6031802900e6017c084800700d6030c14683090bee032433486650b5a16c467e8047016202740f9812101e608444b389d502fa1a8c4d240f38a361a2434386e50dfa03cc74a8dbf1b06328a079c51b0d0e0922061c063005201cc516834d02123d5406183890bea083407283e707de389428b40e58bea0e241a68f5508c210ac1b58377086e16b479b84a30361030e031802900e600a41a681c31402123c08f40ad8072333404586870dfa3ff476c8c5080e72e9c6a580071f060c242fb86690cca16b42d88cfd008e02c4090813d013a00e404580730d09011e18481091cc6052c04e8e1703961e140c740298052011c0018d608053011c10a8063008e00a42fb83090cd216c42d680070cca33f4084805b0da602b40588121027a3bc40018b6d179a2f3c1c88b80815b17dc184814b059900a60148237000607646bd4029805217841274029815a00a40018bcf16da2ed41308bcc80530c3c00386d3021201ac0598003179e290c5e68bd3148228f4247842f0052030c4b689190d2e0ef407984f509ee0f7c1ee8cde815b001c36980390006039408c80ad026e123c0e141379e161df40c9411981ca030c77840e583b23612056c0070da63da2023c063008e36546d580071b7603dc69140478212001c023822300b70e247a9830902a610e47de8f42808f011c02d83090bee19a433285ad0b62352c00380e5013a02b2072c05b000e33f40588121033102c611382ca80b7001c02d40ad97b62f2c5ab8bd716de360c5c78e7e80b734f404e81d917b62f2c49d8b56808f016c023807b97b2075468f405b9496415c2fb8f82808f011c003809d00b6052c03d405b808e0424107809d0086001c03d83090bee063c33287890c5e0be402d856509fe3dec0bd8511048e03940c8407b9a7a01ec0ec8bbe80f702c4610807b17b624ec5e5407b8a361a146ed874719aa1d2466e4047827200a42d385a314962a8c82b85f71a7a04d409f8aa480533f74084816d1d0602b40218fdf010e001c023818502d235f4135841b00b6093403d81a90051011e0b680ad027204644168dfd008d043602f82ea81ab15ac436404b868e052c72c804b020a0fd43e4835f065a10ac00b885d0681032677c80d50191003e0a5810106a20fd43e38253001e109206acebd06be0dac7a9406380c604346a8813700c6059408680d519ce07bc3e9826281ab04dc08680d500c607b40fc820503ba2f22102cef9019207740018bbd0762019475e41f9821a018c6bf41ed814e059605081b6825b10cc0b0812c826f018c6a5810d800a043461381f9021a04dc01e8b16826f04340028c2703f2059408680d5026e40b469a413781420e543c08b9b00723d5c7df85d4821b05940fc8137072a018c08681cd098612cc4e886cf03d9043603180d5021a04dc0e684c30966095c4e8847902a2084c77c8309019217e47e083f1040a199444c8224842712cc0e689d103b63dd209bc0a1021b03540318dc9021a1cdc09b8232827f264c4c8846f134104de0a985f90612199470982cc821b1cdc11980c90bf204fc0868449021238ec26184b31132288c4b7899b026e) (q (ReplayFast.packedGroup 6 0xaa200ac3ad20da005201cc0031abd008e1d98023068e41b201bc003183d008e1a38251075e101c48f80cf09a603fc08386bc801f0ebc1c38083068e23f4789906d0416164c4a0800f01a9006e48f80691995003e1a38f1311fa0e1c041891f04363eb2004c3bb000e354a000c04b0072006c1a4805f001e00dc000803f0612011408b8009000e17dc82080cd004639c402382c88013000401f803700121522007c00f0097399401cc0390142093c03d400f806e006c1a8800f1c86012a01cc01b00ba000401f8037011a15242fb801b070a0c24022805b000202342a4803f003600dc01c80730bee0c240228a2b02120d447aa81bb1fc6186c33184111132121c0be82d080e700e403d808d0da6000c0458073091e075468a40398036000401c808d806e000401f800900f6000c00385dc80e7000c05f405b80be0d248208e410046396c25d8e65022e0b242b6804799fa21941a14037813a00da021c48f031900e67228548806f006c02e8351008a000401f80430142045c732804700b6001c0668e411fc60bb42878e7107b60d0c2088073174206e402e8037007202345d4403985fa080c0e98038811b1ad43818f2d03a62e62039c1d91a8201cc64881d518d101ce0ea8cfa80b702845dc40378cc633f401b40478142088a021c043008e02840018bb503a62e4a023c0a1174e010e7c18003062500861ca805a8037028400d8ba3054e006e050809d00362e9c5c6902d169d006e01082d70036000401f85490bea0e247b681d5180e33cc65381e9208e02540b08cee8043028400390428037028404e801b1a9a006c5d1807b0036000c0218047187a30d41cb802700422fdc3be848f05850086000803f000630d40ec80211859011e00d807b008e03c41cc8e6506ad011e021801b00f603c47328e17008e07a40ea8cab19823422023c1d51a19010e00d8007004f07746a8401ba0be006c03d80270086001c7fa804700e619f45a440739fea19f45bb81e91cca0d345b981f3091e275a023c0030cfa2db2021c027003601ec021804716ba2d247768e650189011e1cc867d16cd010e0018b6d16aa3cbc5e8402780f6006c1b48370801328ac1d7834d1e6e14ac29680088037009c03d8043003600040808007029600fc0468f2b008e063a00dc043004e01ec080814b00e60e3c0008a2b007e152404684c32042385c1a6810d01da3d54202801b10d9010e021807b004e001c001814b000200fc79587b302be011c04b80d8808f385c7328789008d025e003800303aa032468c404380861524000404380f6009c0a581010086000401f8309031e025c70b81171cca0d343c482510395025e00185dc804f009c5d48027023d022e001805783aa344a013d043000e040402180b300f6022c70b81171cca0d340dc802703e62d3c02a89d7091e2eaa02ac1e9175d00e65ce81e91699009e01c8a5d015a0e5c0ec8d41091e3cb42178f0b0e061bec17786b51bb605c4089896903d2080c733805700aa009a045c0030305006e1d7805f0202010c08b834d1cca043405783d104a23cdc20884471c5e06bc00d407b8142035a01fc54f000e1532010c5f71cca398c7988267008d002602f834d0eba169c2058251060a10141d78341056a179c00d85ad0b6215bc08781cb04fe398c17d889902fa0b2a000c00900ba01ec004808b007e0e1472d84bb097a001c0008349013a02847328ea70042016c04b80d117bd025e0ea8c731e7e349203dc03f011600040508e6500f5002601f808b00023994004403f813a025c01f80030142039204bc08b000202c401f80a100060e1402e8a29019501ee04b807a8163022c0008009016200fc00180a1174a000c7bb83128163028405840e783d2357a058c03f0006027405880e596aa03660ea8c0c816300fc00180010116002405880cb974a000c6ac83990006125405fc77d03aa31b2058c00310ee2e9400181d51a26340c01c8399000612540ea8f0b025632b201fc2d3011600fc49d8d56811702c402e8001011602c406581650142399406c809d017e0394062822a81cb03940ea8c1481cb0e640e240d9892a124c6de40cb8142022c0b28132818b0e641ca8b5a8163028405880c5178a075468540c58162022c00280c5173640b45ae40c5811602c40008133069a39940ea86d71a5902c60ee8ba303ba03140458001019639941a680b10dae05ca058c34d1cca18c41cc80b101a3125450040b1975202c47768a0109262dca065c1dd049e022a046c0030119031604580010c62076c0ee8003176a39941a680f88117028404540b182960424039804307e20b82045c1e11acd00a60f48d6e80030284058802901a200a405880cb145a00041a88385008a0cac25d8fe302123d541f9861b0bc6197c3328411030a121a000c0291cca02c412780b10006032c0038029013a022c1228001186a37348238c408003000c08480011db205bc6fe81d90dfa066c6bd86870dc617d4062408b805221dc05880cb000e02740008003186a311460290471d2a310476086fc8003000c76c86fd0df61a1c6ed80d902e2399c000815f03b2022c090819d0f660c240cf40d98006364466b85e11d5a36b2065c0b10052000c0db80ca81a3000c7328d608197032c0018e651049032e7328bd080330cfc00c80e68163028401482d7016202747328b571796) (ReplayFast.packedGroup 6 0xc16b40ad8006125a04ec0031a7902660018a44812f000c5ed409580062922046c00314f1022e0018abe810b000c6b3408380062f5a03ec003154101ee0018c8080ef000c64d4075800632f2039c00315e501be0018b1080cb000c6b140618006355a02fc0031a95016e0018d6480a7000c6104051800635a2025c003165d01260018bca808f000c6d2404180062cda01ec00315fd00e60018cea806f000c68e401b8006348200cc003177d00560018ba6801307d4241400380060eec00040058a92018a001c0091f4600240ee8003002a00145d140038012077400c8003002a2e9200cc0150776029c0e380090a0a0eec46083471e12403c205801904a23c24205900f111a07344028a2b007e14b418289a903fa26da00cc5490ac6018c4e0863102fe3744316826d04ea010200ac0150006011c00a80030031005601b801b0fa6005201bc09b0036001460e401b80921de401b81c70036002428283bb039a0e1c1d783471cb223f4789825120da201470d8e09128228ac01f89b3138a128c00786310afe3b2c19e813b060a104c4ba89b701ea258a01bc14f0915006e00d809b0006002401c8e950df6376c48d81d71819006e04d801b007a00146a9401b80920e1c1a3832b00360eec00485050a92018c0e681c7006e124c4e44037801200860eb8cee802b00146734009800600540048b0e802b00240b1800300120eec0038d5f002a002402840198136307a00ac0090006017c5d24009802a002458b4015801200540108ff9003100560108009145a005401b8b13009209ec1a38e411e260f6c58a8b0b01f62b7200ac0150031010e0ea8afa806f002400c40218012011455c4019800a2c32008c1c70041002600480190096309a004c00900223fe40214011803200240218a2d068e390400a83bb000e23f40e681c7009209ec4e0850b04d2122c01b81210316061c00840438d92006604d9043001228b41dd80070086012400c4043801228b4021805b20bd010e0e681c7008600241a389bb091e042a00cc3471e121014720838500ca0ec404280190655010e4608008807b001474a86fb1bb6246c60e4009800a00f410b8d51000a0eec00382110012302c0278efb0d2619fc3e1900700e5002600280090d3a307201ec09b000a085a01bc0370f5a00f40308fef1a5100f6027806f02e232d201bc7ad1a5e31cc010c02f1fdd00461dd80070042295411480371826004460840378776001c0108a5504520c5c0d280118086123c03a89b512ca004405e8bf4800b00dc0028fa2806f014c002c033200a00f41dd8005006601dc03d80371e4a0e54612403787760014001808300fa0eec002803680fb00cc20388fb0966071c0268fa680f700f408e407780ee00f41dd800500f501de03b807c80f701ec567407d80a601ee01e83bb20063bf4104407783d21bca029cb17007b0eec003803d163200f475a8af6808b075457b403d808a00f403e4045807a0114028c09b0006400c60f4045800600f40288ba4807b0eec003803d071201dc029804502b6050c30086e510de1bfc01083c0808b0eec0038077008a026467940778136014e028807b008b0114801808a808b026c74a8033072e3d5c1ed86cf095e00f4028888d145a0eec0038053175602dc5d885f51efa39ea01ec051008a00f404a808d00ee05541dd8007012e06fc1108c28812b011404a403d808a0eec0038095007a0eec003809900a201ec8038096813306fc0e982211865025e60b8c771fce360a04ac05100660e5c8018f57012a0f846114095969e401c5f9404581360eec003804500a22eba022c09b00a2011201ec03d1899023601983bb000e40145af408b9d6a301a03dc3bb017101de1dd807a80a3014403b407d8776001c01c40778006017e0ea8ce880a30eec003805100ee017c74a90030dfa076478f8601183501de0288a2d0776001c446807700a635d41ca80330776001c7ab83db20123e4a03bc88d00a228b41dd80071d2a1bf40ec8f1f0c0217d436280b700a63502028c08907760144053405f807a30a2028c05103aa0eec03b405180be417474a86fd0d0e1fe437f867f0e0619c41cb86cf00663d5c2c081d50df6297403e8003061e37341ee844b089e0d7427a84f7038e1f0c466805119de02dc08986b90dee13b438684010129017e02f80650776001c0ba840701d6121c045843f02f217dc314405f8776001c0468f9300ca0ec474a86fd0e061bfc0ec86870d6a19fc6a087f90242025c0b58ddf03ce071c466805f0405025e74a86fd0d0e1fe405b86ff0cfe1c0c338839700663d5c0ec86fb00ca0ec403e906f038e1f0c46680510d7213b4265834507fa34fc04ac30f0832123c217851f1d45023603283b10776001c04c8175080e121c1a281790fad022e1da8007080e02644778fa1090e0d8c0d981f1199614cc288408387660eb4622407b800e35ba022ceb517190066022801880e700c40178c6a80c300c40178c7080a70e241d88085086a014c0d584fd080e1e6c78b82f680bf0bf4293405b87da1de41a3838307b212ec25e83ed070a018474b8e608047008c02d4045a0da0e1425e804480370d1c00d871680b70d1c1d68717080e247c836800b00d2332c26c832b0aca0d8c477848302ee18a47e180ff0fb500561c283470029012e3e98cf0808f1f4c67440459c4a))) (q (q (ReplayFast.packedGroup 6 0x961d98001001601dc03e8041005e008c02380c111120dd433d80251c2100fe1d980eb004b046430e803e801f015c00581490002002c138801f000e01940128a2b001e01ec02d81270152407c4cb804a804b01d400fc08f003e0224021401f801609a400a400b803e00941d7810500ce0fac203800b0175019e0438025075e035400f808f01760d2c06480d9014e013c01680e9017e367c6cc83cb074602441b18cd1122a019c0af8d43026a253a053c0cb0175021e00f8105004a0ebc04383eb080e0314005c34b001641b4356891f08520d8c21f83f709a6150c3ef856e810f0354012801f018a0d2c06480d101a6035c04380b9014d021e047834b019203646de8ce102061a4c33f808681af391c06840d3869603240338cfe81a30314065c02501aa0d2c06480a503ba1cb2033c10502da0ebc1a58139145641b40918251014a019c183821d01a6073475e8278818b001c06a80890002372205fc0bf1aa1009601280bf01c9029e0ea8cb280af023c021c001014d00960128d4901ca001c1d584fb01aa03d401280d10085009607680f501ca001c06a801f004a031406d805703aa2bf465680b9838e3eea012c0e5003e03b406a80f5011e009406580b901ae03e409a81d519f103e64c78b1f03be2bf206bcb311bd6344a012cfe90049032e06b80ca81db039407680d481eb0394052800681db13ec00383ab021103a60ee80d481cb149406a40d987e2036c1bf901b01b2090a00bc08905b9002e1a58f1b0016005c082840708521edc4ab817d0ee9036e0a683f104ed035605d80a501460eac06a82bd01b62f1455d8b9109f602fc1c0803104be3b3446f8bbc81b702ec05280a3057a0eac06d84fb017e0e0412f8ee701ca00cc766867b1c2209045c940e5956e068455e40db8176028c5d680d58176028c06a8ba281b3052c082900b07e21b744c58e6b037a10dc213842b01d20d2c20640d5817602940518e47157102ee0008007010a03b40374087806621e200fc0bb003e03e40038381075602fc27d825f01aa036407c808701aa031408580ba81ab03e40038381017e097c05180d4810f02ec00f80f9000e0e041d580bf09f6028c12f80d501b6021c06cc0d11925021e05d801f01f2001c1c083ab09f6376406c808701ca362c078c131131d039605d80f9000e0eac05f84fb01a1036e07c8007017e0eac051838104be035405d801f09f603446c640d98176007c07c8007075602fc27d80d1199d035605d801f01f2001c1d580bf09f62dac5de802f020102ee07c80bb08da007c0038381075602fc27d903b04be0d4c5928ae11c221a140518abb1d66076412e8b268177007c07c80070176029457040bb803e03e40038381075602fc27d80f1014a097c59280bb1c220a4459340bb810e3f4c06c8aef20de2c940c48b28803f03e400f80bb01b603140038381075602fc27d825f01ca022407e80d51c22065c4c740e5800e0e0405f825f0066028c5b680f51111036e07c80bb003e036c062810a81b703e405d801f009e001c1c080bf04be028c07f8007017e028c1c0825f086a2e9400380330756030205dc0e50176007c07c8007070202fc12f84fb017e001c1d581c701b631fa07ec00707020eac05f84fb010e3d240e38e4d01b604a464740e58176007c01980f9000e0e041d580bf09f6028c12f810116d902ee00f80e501f2001c1c080bf021a097c6e68d59000e0eac05f84fb1c2203f437080bb091904360038381075613ec043810ba0de263a072c01f0066013c07c8007070202fc051825f01ca03fe07f81b5179903fe01980fe81cb001c1c083ab09f6021c07f8bcf17020e8c07240ff800e0eac05f84fb020103f600383ab017e13ec07f401f803e03e407e800707020eac05f84fb014a097c57181099c22035637080d481fb03e400380a501462aca06cc3531e41007e07c800707020eac05f84fb0212031481d80a501b241bc6e6851b0d0a384400f834b1661007e00380bf075613ec28d86851c221a941ed80a5208e001c1c080bf04be007c59a40d9800e029427d80fd1ebe0362084c0f901e2042400380a51b9a2c4a084c00707020eac05f84fb1e42021c052906f0a361a14708834b16661d1c57840f181f203c400340fd800e0e041d580bf09f60294051825f158208d455e40f981f203f46a840f58cf60ecc81e80f481fb077407e80a301f22e8a080c8df111103f602f80f981fa321c08080fd01f2028c5d68dcd1ada0dfc083c1c7206639341ed8e8b20dd040607e808481270e8c019804f0dd21b8437586f11bb61bb4341861501263bfc766847108ea07fc32340ff9c22092a07ece4701f303e40798b1681f3077407c80fb814603ba07cc0f3157103d61d5833281e7029400040f1814a028c55c40ef800201ba076ce4700bd019e005801701fa019a075c39f062201fc34d84f11c2103960e3904481b30dfc0d640d581aa0afa043c087087606aa06bc007075602fc27d821881ab12bc06540d1838e036a067c0870c250336018802f16c902e605c84a8819723ac00340c98566001a062c0b9039102fe2a0800681630c440f1842d016102f648d806e81730e04003406d8062013c0df806c816f00cc45040b389661cac3718509063a174c7da400980121212058c4f303d201643a484c90d26183c3618f010905000e0018280815f) (ReplayFast.packedGroup 6 0x1e430785bb0d221a4c78886e30cfe1b0c0248e531dfe134418f832101be0f3425c8de48023002c006801d000e00247328011012e030c0244011803a001c0048baf001600347328003001e004400e801e80170074002801280070074002800d0012000c0eb8b988007017400e80070012002c4c680970116000c024400f801200740028bc3003200340038bc7014a2aec03c84cb001e284200ec01d001a075c36a802119cd00760138021003a10d404e815b105e017a010c0a3001a075c0508e470079007600280210019005e1a5802f1fa5004602c885301661bba002c025014600a4006804f11f600a40358023000a4074016801d1cd60042002c023005600a400684f3002e184423680048057001c0048097203a2f1a014c02300020024014901d0056020c02e808a80570fd480e8001124e055c020402980460034003800901f600a40168145014a2aec5638ab5061e04b2014c0fb001203cc04540238046028c012c46d001a001c28280250a96018c02880f3001a13cc30881d7002e00f2012c46d0c620034002c0070a0a0012011c05700460094004893b17490076006800700122f1c279801c804703cc0168fd308da003400385050012151c0118ac71c8e2f1c1f6882b1df200aa011c00d01e6002401184cb00f2075c55b402383d2003427980070a0a00b47e9854714560d2c1d3906d05420cf4765804d00d21324182860f1e8a1cda008c00d0012076c5d9400d801a028c011400d801200440038beb00022f84011800d00522f4407b8bc5203a01745ba8ac5007628fa014c023014a008c004801100022f841bf825f000e2fac0068ac5047e02dc0a9904920f62f12008c023005200b47c28f77014a001c0068009057a00445638b8b17ce00c41d19044802300a40168023014a0804008402d800200245d4402b80122eec5638b77171603845f3402980122e84013c1d30019008e01180568037002402780590035008e0068085000201940a8838d03a602743008155028e119c21c80ab1ef9003601c80a300122e32000c00d0146000200fc0091749003682180070019004e0048baa801b0024009800d175500460048011174500760048bc91576184400b4013800203cc0118009011e07a40098545039a0af40f989b0802703cc23680230012004c0048bb08027184424881cd057a273c0e787ed1c6e272c4e686411371004605b8ab880070c9448d400180ae009c000800301c60212000c01300ea001c00e846d003e000434a8719074a05840088004800307a448d8e2b000201ca00ed0070005004e006805a8007000c009801f03d2003402d807b1d9201d2009c027010a01ec1c6827b002609a4015801d0002007c0148691017900a600f83a500fe1b8c014803900de017c027891b00da0c3c4688693016a065433740298236017a013c1d700710076217805a8037022c7328048801b0074003802700360032013c0f3003a01ba00dc0331142037400d401d8146003400e803311420096003802380122eba00ec0a500122ae2006c009003a02940518ab9001a00740518a2b004600940048ba5000e009c7f68692804f002402a8908804b003400e8a2b0046028c0038009203a2e740e380cd1bce2e4a00ec00d00ae122c0a780038006027200bc04f03d21322009c13b003a08e2007c34b123d00360048ba30146017a004c025005a228400380f3001e0034004801303aa31da009c01f203a354a008c42f1d7500366f58cf280170d3c0064009804a00240358016801300940038009001600fc0098eb30d0a376c0088dff1ae90046005803f000e35d40128009001600fc00880131d661a2433f8035000e04c43428ddb1bb218540af80271112039a013c2d5074e0e0403581cd038e009c3c98977025e25ca013ccc319e604f40e98d448027001c01a8dbf005201c2008c03f000e07746bb400b807e002c0038d53000e28ac0118d5f004a00d4004801111223aca008c0071add002e01f8009000e35bc4d380248013002c02183a9086a003449b837f008a0044003808f008e0fbc1f381f304220024437815902a605f47a0874d00264094013401394560ea440885471c4a004c41b881b103202044134009886a112422f904900c21934025841300110186244848302de0614713841120de260c4c08987130a265416f8edd0159012e326822f03ea063a023c37f04ee393c0be81871e821aec215400d926e10d41bf83ed18760df4727800d0b1a129400940438022001c01f81d51a5d00be5158fe5123e3c4401781770e363f0a017cfe51e22101c0c08766802300bc528803f002100be0128dd9000e00fc661401186fe001c01280351eda3a2c41585d307b60fbc1f381dd0022051c2fa81d906fe2a146c08d471c4a033c6c38093063d00460038d768017010c017802503ba00441a7800b1b45010e0178025008601161bf81070049010e6e6831b001600440ee8dc0805f00bc01fc011004900be1a78007004a00bc01f8dcd1add00fe0788d9a805f0d2c1a78007004a00d4047802f1b22222433d8ddb018d00be0038f93028e40248378df2804b03bc0528044803f001c028400f9632001e0058007069e03240519042800f001c04281dd001600540a4800f002a002c82580250766000400f806f00ea10c403d808d038e00bc01180611d9a030433d8375007d)) (q (ReplayFast.packedGroup 2 0x45a7400380a6000600280a30006003400081d7006d00160168003801a001c004801d0006003c00880051dce004c47d8ac6800b002c21a80050752204400380168027007400f800d001600141d480b0800b0044005800d0006003c00e8005000e002404b80950132006c04584f303d213246f68033024a) (ReplayFast.packedGroup 1 0x8007015e0052000c09f000600140ea8000800f026c001c0a3000500060008c06800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24413 : (runProg 6 (evenMask 217) (s24413,get4 s24413 0) p24413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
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
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h52 h56 h72 h80 h82 h85 h88 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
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
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4290,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (R (R Z5770 u36 36) u56 56) u112 112),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨(R Z2194 u44 44),Z7057,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3204⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4502,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1483,Z6496,Z1483,Z1483⟩,⟨Z2427,(R (R Z7219 u21 21) u85 85),Z2427,Z2427⟩,Z3357⟩,⟨⟨(R u80 Z602 80),(R Z4634 u56 56),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1629 u16 16),(R Z6800 u82 82),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u101 Z2738 101),(R Z7520 u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3692⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5103,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1934 101),Z6923,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2954 57),Z7695,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4106 u56 56)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4384 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1354 u82 82),(R Z5852 u112 112),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2269 108),(R (R Z7099 u21 21) u85 85),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3247⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4534,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1510,Z6606,Z1510,Z1510⟩,⟨(R u57 Z2499 57),Z7282,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3433⟩,⟨⟨Z671,(R Z4664 u112 112),Z671,Z671⟩,⟨(R (R Z1735 u36 36) u38 38),Z6833,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2824,(R Z7544 u82 82),Z2824,Z2824⟩,Z3763⟩,⟨⟨Z936,(R Z5189 u56 56),Z936,Z936⟩,⟨(R u37 Z1972 37),(R (R Z6960 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7761,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4428,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1387 91),Z6067,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),Z7139,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3277⟩,⟨⟨Z484,(R Z4566 u36 36),Z484,Z484⟩,⟨Z1539,Z6725,Z1539,Z1539⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R Z7329 u21 21) u85 85),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3574⟩,⟨⟨Z702,Z4698,Z702,Z702⟩,⟨Z1814,Z6876,Z1814,Z1814⟩,⟨Z2888,(R (R Z7583 u21 21) u85 85),Z2888,Z2888⟩,Z3861⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),(R (R Z5378 u36 36) u56 56),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6995,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z3132 121),Z7840,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4466,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1403 27),(R (R (R Z6352 u21 21) u82 82) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2376 u112 112),Z7179,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3312⟩,⟨⟨(R u27 Z531 27),Z4600,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1570 27),Z6754,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2649 52),Z7385,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3632⟩,⟨⟨Z739,Z4732,Z739,Z739⟩,⟨(R u101 Z1890 101),Z6900,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2935 121),(R (R Z7604 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4058⟩,⟨⟨(R u22 Z1113 22),Z5587,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2135,Z7024,Z2135,Z2135⟩,Z3181,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4298 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5776 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2203 108),(R Z7084 u82 82),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3208⟩,⟨⟨Z247,Z4510,Z247,Z247⟩,⟨(R Z1498 u85 85),Z6538,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2432 u112 112),(R (R Z7225 u21 21) u85 85),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3375⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4642,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u80 Z1648 80),(R Z6805 u82 82),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7526 u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3708⟩,⟨⟨(R u80 Z815 80),Z5115,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1939 101),Z6929,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2975 121),Z7721,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4396 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1358 u82 82),Z5963,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z7105 u21 21) u85 85),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3259⟩,⟨⟨(R u1 Z411 1),Z4542,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u22 Z1514 22),Z6622,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u121 Z2529 121),(R Z7309 u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3441⟩,⟨⟨Z679,(R Z4672 u112 112),Z679,Z679⟩,⟨Z1760,Z6843,Z1760,Z1760⟩,⟨(R Z2831 u56 56),(R Z7555 u82 82),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3809⟩,⟨⟨(R u91 Z964 91),(R Z5330 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1986 101),(R (R Z6965 u21 21) u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z3052,Z7774,Z3052,Z3052⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4438,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1391 91),Z6071,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,Z7150,Z2329,Z2329⟩,(R Z3290 u56 56)⟩,⟨⟨Z501,(R (R Z4574 u36 36) u56 56),Z501,Z501⟩,⟨(R Z1548 u86 86),Z6730,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R (R Z2593 u82 82) u116 116),Z7347,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3589⟩,⟨⟨(R u80 Z708 80),Z4708,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1848,Z6884,Z1848,Z1848⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z7588 u21 21) u85 85),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3868⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R (R Z5399 u56 56) u112 112),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u72 Z2056 72),Z7000,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 Z3142 121),(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4474 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1423 91),(R Z6370 u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,(R Z7204 u82 82),Z2380,Z2380⟩,(R Z3316 u112 112)⟩,⟨⟨(R u91 Z557 91),(R Z4608 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1584 91),Z6763,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R (R Z7492 u21 21) u82 82) u85 85),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3639⟩,⟨⟨(R u80 Z751 80),(R (R Z5014 u36 36) u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 Z1894 101),Z6906,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2941 121),(R (R Z7610 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4078⟩,⟨⟨(R u24 Z1158 24),(R Z5616 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2145 108),Z7030,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3192,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4306,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,(R Z5782 u36 36),Z1307,Z1307⟩,⟨(R u108 Z2252 108),(R Z7089 u82 82),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3219⟩,⟨⟨(R Z322 u8 8),Z4518,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u22 Z1502 22),Z6558,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2438,Z7242,Z2438,Z2438⟩,Z3384⟩,⟨⟨Z640,(R Z4650 u112 112),Z640,Z640⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6810 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2800,(R Z7531 u82 82),Z2800,Z2800⟩,Z3722⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z5168 u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1958,(R Z6949 u82 82),Z1958,Z1958⟩,⟨(R u121 Z2979 121),Z7739,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4408 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1378 91),Z6026,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),Z7122,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3264⟩,⟨⟨Z455,Z4550,Z455,Z455⟩,⟨(R u22 Z1518 22),Z6712,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u52 Z2544 52),(R Z7315 u82 82),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3465⟩,⟨⟨Z689,(R Z4680 u56 56),Z689,Z689⟩,⟨Z1765,Z6850,Z1765,Z1765⟩,⟨Z2841,(R Z7560 u82 82),Z2841,Z2841⟩,Z3824⟩,⟨⟨(R u91 Z977 91),(R Z5336 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1997 101),(R (R Z6970 u21 21) u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u108 Z3097 108),Z7795,(R u108 Z3097 108),(R u108 Z3097 108)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4448,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1395 27),(R (R Z6118 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,Z7165,Z2345,Z2345⟩,Z3295⟩,⟨⟨Z507,(R Z4582 u36 36),Z507,Z507⟩,⟨(R Z1552 u86 86),Z6737,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2606,Z7359,Z2606,Z2606⟩,Z3596⟩,⟨⟨(R u80 Z712 80),(R Z4716 u56 56),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u108 Z1859 108),Z6890,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2915 57),(R (R Z7594 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3879⟩,⟨⟨(R (R (R Z1041 u82 82) u88 88) u116 116),(R Z5404 u56 56),(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116)⟩,⟨(R u121 Z2096 121),Z7006,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3155,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4484,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1427 91),(R Z6392 u82 82),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R Z7209 u82 82),Z2389,Z2389⟩,Z3326⟩,⟨⟨(R Z586 u16 16),Z4616,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1591 91),Z6770,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2700,(R (R (R Z7498 u21 21) u82 82) u85 85),Z2700,Z2700⟩,Z3645⟩,⟨⟨(R u80 Z757 80),(R Z5053 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 Z1898 101),Z6911,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2946,(R (R Z7622 u21 21) u85 85),Z2946,Z2946⟩,Z4088⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z5661,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2156 108),(R Z7039 u82 82),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3196,(R Z4274 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4374,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1330,(R (R Z5839 u56 56) u112 112),Z1330,Z1330⟩,⟨(R u108 Z2259 108),(R Z7094 u82 82),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3239⟩,⟨⟨Z352,(R Z4526 u112 112),Z352,Z352⟩,⟨Z1506,Z6568,Z1506,Z1506⟩,⟨(R (R Z2458 u16 16) u44 44),Z7264,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3390⟩,⟨⟨Z665,(R (R Z4657 u56 56) u112 112),Z665,Z665⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6816 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2804 u86 86),(R Z7537 u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3754⟩,⟨⟨(R u22 Z896 22),Z5178,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u37 Z1962 37),(R Z6954 u82 82),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7756,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4416,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1382 91),(R (R Z6050 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2310 101),Z7132,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3270⟩,⟨⟨Z471,(R Z4558 u36 36),Z471,Z471⟩,⟨Z1530,(R (R Z6718 u21 21) u85 85),Z1530,Z1530⟩,⟨Z2558,(R (R Z7321 u21 21) u85 85),Z2558,Z2558⟩,Z3564⟩,⟨⟨(R u80 Z698 80),Z4688,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1799,Z6869,Z1799,Z1799⟩,⟨Z2855,(R (R Z7578 u21 21) u85 85),Z2855,Z2855⟩,Z3854⟩,⟨⟨Z989,(R Z5366 u112 112),Z989,Z989⟩,⟨Z2009,Z6989,Z2009,Z2009⟩,⟨(R u57 Z3112 57),Z7816,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4458,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1399 27),Z6230,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),(R Z7174 u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3303⟩,⟨⟨Z511,Z4590,Z511,Z511⟩,⟨(R u27 Z1560 27),Z6748,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2642 u116 116),Z7371,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3616⟩,⟨⟨Z716,Z4724,Z716,Z716⟩,⟨(R u37 Z1880 37),Z6895,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),(R (R Z7599 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3883⟩,⟨⟨(R u24 (R u22 Z1109 22) 24),(R (R Z5547 u36 36) u56 56),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z2112,Z7011,Z2112,Z2112⟩,Z3173,Z4244⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4494,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1446,(R (R Z6418 u21 21) u85 85),Z1446,Z1446⟩,⟨Z2404,(R Z7214 u82 82),Z2404,Z2404⟩,Z3341⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4624 u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1598 91),(R Z6795 u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2722 u21 21),(R Z7513 u82 82),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3670⟩,⟨⟨Z770,Z5082,Z770,Z770⟩,⟨(R u101 Z1903 101),Z6916,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2950 57),(R (R Z7632 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4098⟩,⟨⟨(R Z1200 u85 85),(R Z5736 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2161,Z7044,Z2161,Z2161⟩,Z3200,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4292,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z5773 u36 36) u112 112),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u108 Z2197 108),Z7058,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3205⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4504,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1494 u85 85),Z6527,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2429 u112 112),(R (R Z7221 u21 21) u85 85),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3359⟩,⟨⟨(R u80 Z603 80),(R Z4636 u56 56),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u80 Z1635 80),(R Z6801 u82 82),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u101 Z2740 101),(R Z7522 u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3694⟩,⟨⟨(R u80 Z809 80),Z5104,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 Z1936 101),Z6924,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2956 57),Z7696,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1355 u82 82),(R Z5858 u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z7101 u21 21) u85 85),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3251⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4536,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u22 Z1511 22),Z6608,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u121 Z2516 121),Z7285,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3434⟩,⟨⟨Z676,(R Z4666 u112 112),Z676,Z676⟩,⟨(R Z1737 u38 38),Z6837,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2827 u56 56),(R Z7545 u82 82),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3764⟩,⟨⟨(R u27 Z941 27),Z5191,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1973 37),(R (R Z6961 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7766,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4430 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1388 91),Z6068,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),Z7140,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3280⟩,⟨⟨Z495,(R Z4568 u36 36),Z495,Z495⟩,⟨Z1542,Z6726,Z1542,Z1542⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R Z7330 u21 21) u85 85),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3575⟩,⟨⟨Z703,Z4700,Z703,Z703⟩,⟨Z1815,Z6877,Z1815,Z1815⟩,⟨Z2893,(R (R Z7585 u21 21) u85 85),Z2893,Z2893⟩,Z3863⟩,⟨⟨Z1003,(R Z5379 u36 36),Z1003,Z1003⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6996,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z3136 121),Z7841,(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4468,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1404 27),(R Z6362 u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2377 u112 112),Z7182,(R Z2377 u112 112),(R Z2377 u112 112)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u91 Z548 91),Z4602,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1571 27),Z6755,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2651 52),Z7386,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3633⟩,⟨⟨Z742,(R Z4942 u36 36),Z742,Z742⟩,⟨(R u101 Z1891 101),Z6901,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2938 121),(R (R Z7606 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4060⟩,⟨⟨(R u22 Z1114 22),Z5596,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z2138 u44 44),Z7025,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3186,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4300 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5778 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2205 108),(R Z7085 u82 82),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3209⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4512,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1499 u85 85),Z6545,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2433 u112 112),(R (R Z7226 u21 21) u85 85),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3376⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4644,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u80 Z1651 80),(R (R Z6807 u21 21) u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2780,(R Z7528 u82 82),Z2780,Z2780⟩,Z3716⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5116,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1940 101),Z6930,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2976 121),Z7735,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4116⟩⟩,⟨⟨⟨Z35,Z4398,Z35,Z35⟩,⟨(R u27 Z1365 27),(R Z5974 u82 82),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z7106 u21 21) u85 85),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3260⟩,⟨⟨Z429,Z4544,Z429,Z429⟩,⟨(R u22 Z1515 22),Z6688,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u121 Z2532 121),(R Z7310 u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3443⟩,⟨⟨Z680,Z4674,Z680,Z680⟩,⟨Z1761,Z6845,Z1761,Z1761⟩,⟨Z2837,(R Z7556 u82 82),Z2837,Z2837⟩,Z3811⟩,⟨⟨(R u91 Z967 91),(R Z5333 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1987 101),(R (R Z6966 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z3075 u44 44),Z7775,(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4442 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1392 91),Z6072,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2336,Z7158,Z2336,Z2336⟩,Z3291⟩,⟨⟨Z504,(R (R Z4576 u36 36) u56 56),Z504,Z504⟩,⟨Z1549,Z6731,Z1549,Z1549⟩,⟨Z2594,Z7348,Z2594,Z2594⟩,Z3591⟩,⟨⟨(R u80 Z709 80),(R Z4710 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u108 Z1849 108),Z6885,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2909 u88 88),(R (R Z7589 u21 21) u85 85),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3873⟩,⟨⟨(R (R (R Z1037 u82 82) u88 88) u116 116),(R Z5400 u112 112),(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,⟨(R Z2058 u112 112),Z7001,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u121 Z3143 121),(R Z4216 u36 36)⟩⟩,⟨⟨⟨Z141,(R Z4476 u36 36),Z141,Z141⟩,⟨(R u91 Z1424 91),(R Z6372 u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2381 u112 112),(R Z7205 u82 82),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3317⟩,⟨⟨(R u91 Z558 91),Z4610,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1585 91),(R (R Z6766 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R (R Z7493 u21 21) u82 82) u85 85),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3641⟩,⟨⟨(R u80 Z752 80),(R Z5020 u36 36),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u101 Z1895 101),Z6907,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2942 121),(R (R Z7611 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4080⟩,⟨⟨Z1193,(R (R Z5634 u56 56) u112 112),Z1193,Z1193⟩,⟨(R u108 Z2147 108),Z7034,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3193,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4308,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1324,(R (R Z5785 u36 36) u56 56),Z1324,Z1324⟩,⟨(R u108 Z2253 108),(R Z7090 u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3232⟩,⟨⟨(R Z323 u8 8),Z4520,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1503,Z6562,Z1503,Z1503⟩,⟨Z2443,Z7248,Z2443,Z2443⟩,Z3385⟩,⟨⟨Z643,(R Z4652 u112 112),Z643,Z643⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6812 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2801 u86 86),(R Z7533 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3743⟩,⟨⟨Z887,(R (R Z5174 u56 56) u112 112),Z887,Z887⟩,⟨(R u37 Z1959 37),(R Z6950 u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2980 121),Z7740,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4410,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1379 91),Z6028,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z7126,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3265⟩,⟨⟨Z459,Z4552,Z459,Z459⟩,⟨Z1519,Z6714,Z1519,Z1519⟩,⟨(R u52 Z2553 52),(R Z7317 u82 82),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3489⟩,⟨⟨Z690,Z4682,Z690,Z690⟩,⟨(R Z1787 u36 36),Z6851,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2845,(R Z7564 u82 82),Z2845,Z2845⟩,Z3833⟩,⟨⟨(R u91 Z980 91),(R Z5342 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1998 101),Z6982,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z3100 u116 116),Z7796,(R Z3100 u116 116),(R Z3100 u116 116)⟩,(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4450,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1396 27),Z6168,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,Z7166,Z2348,Z2348⟩,Z3297⟩,⟨⟨Z508,(R Z4584 u36 36),Z508,Z508⟩,⟨(R u27 Z1554 27),Z6738,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2632,Z7361,Z2632,Z2632⟩,Z3613⟩,⟨⟨(R u80 Z713 80),(R Z4718 u56 56),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u108 Z1862 108),Z6891,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2917 57),(R (R Z7595 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3880⟩,⟨⟨(R u24 (R u22 Z1106 22) 24),(R Z5414 u56 56),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨(R u121 Z2102 121),Z7007,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3158,Z4230⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4486 u112 112),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1428 91),(R Z6395 u82 82),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R Z7210 u82 82),Z2392,Z2392⟩,Z3331⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4618,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1592 91),Z6771,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2703 37),(R (R (R Z7499 u21 21) u82 82) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3649⟩,⟨⟨(R u80 Z758 80),Z5057,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 Z1899 101),Z6912,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2947 57),(R (R Z7624 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4092⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R (R Z5713 u36 36) u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2157 108),(R (R Z7040 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3197,(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1331,(R (R Z5847 u56 56) u112 112),Z1331,Z1331⟩,⟨(R u108 Z2263 108),(R (R Z7096 u21 21) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3240⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4528 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1507,Z6570,Z1507,Z1507⟩,⟨(R (R Z2460 u16 16) u44 44),Z7266,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3403⟩,⟨⟨Z666,(R (R Z4658 u56 56) u112 112),Z666,Z666⟩,⟨Z1712,(R (R Z6817 u21 21) u85 85),Z1712,Z1712⟩,⟨(R Z2805 u86 86),(R Z7538 u82 82),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3756⟩,⟨⟨Z898,(R Z5179 u56 56),Z898,Z898⟩,⟨(R u37 Z1969 37),(R Z6956 u82 82),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7757,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4422,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1383 91),(R (R Z6052 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2311 101),Z7134,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3271⟩,⟨⟨Z472,(R Z4560 u36 36),Z472,Z472⟩,⟨Z1533,Z6721,Z1533,Z1533⟩,⟨Z2573,(R (R Z7322 u21 21) u85 85),Z2573,Z2573⟩,Z3569⟩,⟨⟨(R u80 Z699 80),Z4690,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1801,Z6872,Z1801,Z1801⟩,⟨Z2856,(R (R Z7579 u21 21) u85 85),Z2856,Z2856⟩,Z3858⟩,⟨⟨Z992,(R (R Z5375 u36 36) u112 112),Z992,Z992⟩,⟨Z2011,Z6990,Z2011,Z2011⟩,⟨(R u57 Z3117 57),Z7817,(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1400 27),Z6232,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),(R (R Z7175 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3305⟩,⟨⟨Z512,(R Z4594 u112 112),Z512,Z512⟩,⟨(R u27 Z1564 27),(R Z6750 u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2644 u116 116),Z7372,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3618⟩,⟨⟨Z717,Z4726,Z717,Z717⟩,⟨(R u37 Z1885 37),Z6896,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2932 121),(R (R Z7600 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3886⟩,⟨⟨(R u24 (R u22 Z1110 22) 24),(R Z5550 u36 36),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z2117,Z7014,Z2117,Z2117⟩,Z3174,Z4246⟩⟩,⟨⟨⟨Z191,Z4496,Z191,Z191⟩,⟨(R Z1469 u21 21),(R (R Z6432 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2406,(R (R Z7216 u21 21) u85 85),Z2406,Z2406⟩,Z3351⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4626,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1603,(R Z6796 u82 82),Z1603,Z1603⟩,⟨(R u101 Z2729 101),(R Z7516 u82 82),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3689⟩,⟨⟨Z776,Z5083,Z776,Z776⟩,⟨(R u101 Z1904 101),(R Z6918 u82 82),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2951 57),Z7688,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4100⟩,⟨⟨(R u24 (R u22 Z1202 22) 24),(R Z5749 u56 56),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2168,Z7048,Z2168,Z2168⟩,Z3201,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4294,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5774 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2198 108),Z7059,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3206⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4506,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1495 u85 85),Z6528,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2430 u112 112),(R (R Z7222 u21 21) u85 85),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3372⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4638,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u80 Z1642 80),(R Z6803 u82 82),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2753,(R Z7523 u82 82),Z2753,Z2753⟩,Z3696⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5108 u112 112),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1937 101),Z6926,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2973 121),Z7699,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1356,(R Z5870 u56 56),Z1356,Z1356⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z7102 u21 21) u85 85),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3257⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4538 u56 56),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1512,Z6612,Z1512,Z1512⟩,⟨(R u121 Z2519 121),Z7286,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3437⟩,⟨⟨Z677,(R Z4668 u112 112),Z677,Z677⟩,⟨Z1752,Z6839,Z1752,Z1752⟩,⟨(R Z2829 u56 56),(R Z7552 u82 82),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3794⟩,⟨⟨(R u27 Z945 27),(R Z5231 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1974 37),(R (R Z6962 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7770,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4432 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1389 91),Z6069,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),Z7143,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3283⟩,⟨⟨Z497,(R Z4570 u36 36),Z497,Z497⟩,⟨Z1545,Z6728,Z1545,Z1545⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z7331 u21 21) u85 85),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3578⟩,⟨⟨Z704,Z4702,Z704,Z704⟩,⟨Z1817,Z6882,Z1817,Z1817⟩,⟨Z2899,(R (R Z7586 u21 21) u85 85),Z2899,Z2899⟩,Z3864⟩,⟨⟨(R u52 Z1005 52),(R Z5380 u36 36),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6998,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z3137 121),Z7852,(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4470,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1421 91),(R Z6364 u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2378 u112 112),Z7187,(R Z2378 u112 112),(R Z2378 u112 112)⟩,(R Z3314 u112 112)⟩,⟨⟨(R u91 Z550 91),Z4604,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1572 27),Z6759,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2656 52),(R (R (R Z7490 u21 21) u82 82) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3635⟩,⟨⟨Z744,(R Z4945 u112 112),Z744,Z744⟩,⟨(R u101 Z1892 101),(R Z6903 u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2939 121),(R (R Z7607 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4072⟩,⟨⟨(R u22 Z1115 22),(R Z5601 u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z2140 u44 44),Z7026,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3187,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4302,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5779 u36 36) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,(R Z7086 u82 82),Z2222,Z2222⟩,Z3210⟩,⟨⟨(R Z298 u86 86),(R Z4514 u36 36),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1500,Z6546,Z1500,Z1500⟩,⟨Z2434,Z7238,Z2434,Z2434⟩,Z3380⟩,⟨⟨Z618,Z4646,Z618,Z618⟩,⟨(R Z1654 u88 88),(R (R Z6808 u21 21) u85 85),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2781,(R Z7529 u82 82),Z2781,Z2781⟩,Z3718⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5127,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1941 101),(R (R (R Z6946 u21 21) u82 82) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2977 121),Z7736,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4402,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1372 27),(R (R Z5978 u21 21) u85 85),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2276,Z7118,Z2276,Z2276⟩,Z3262⟩,⟨⟨(R u65 Z437 65),Z4546,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,Z6708,Z1516,Z1516⟩,⟨Z2537,(R Z7311 u82 82),Z2537,Z2537⟩,Z3456⟩,⟨⟨Z681,Z4676,Z681,Z681⟩,⟨Z1762,Z6847,Z1762,Z1762⟩,⟨Z2839,(R Z7558 u82 82),Z2839,Z2839⟩,Z3816⟩,⟨⟨(R u91 Z970 91),Z5334,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1995 101),(R (R Z6968 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u108 Z3090 108),Z7785,(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z4166⟩⟩,⟨⟨⟨Z88,(R Z4444 u112 112),Z88,Z88⟩,⟨(R u91 Z1393 91),Z6092,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2341,Z7161,Z2341,Z2341⟩,Z3292⟩,⟨⟨Z505,(R Z4578 u36 36),Z505,Z505⟩,⟨(R Z1550 u86 86),(R Z6734 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u52 Z2597 52),Z7351,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3593⟩,⟨⟨(R u80 Z710 80),(R Z4712 u56 56),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u108 Z1853 108),(R Z6887 u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7591 u21 21) u85 85),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3874⟩,⟨⟨(R (R (R Z1038 u82 82) u88 88) u116 116),(R Z5401 u112 112),(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R (R Z1038 u82 82) u88 88) u116 116)⟩,⟨(R u57 Z2067 57),Z7003,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3144 121),Z4224⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4478,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1425 91),(R Z6380 u82 82),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,(R Z7206 u82 82),Z2382,Z2382⟩,Z3319⟩,⟨⟨Z560,Z4612,Z560,Z560⟩,⟨(R u91 Z1586 91),Z6768,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R (R Z7495 u21 21) u82 82) u85 85),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,Z3642⟩,⟨⟨(R u80 Z753 80),(R (R Z5038 u56 56) u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 Z1896 101),Z6908,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2943 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4082 u36 36)⟩,⟨⟨Z1194,(R Z5639 u56 56),Z1194,Z1194⟩,⟨(R u108 Z2154 108),Z7035,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3194,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4310,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1328,(R Z5787 u36 36),Z1328,Z1328⟩,⟨(R u108 Z2257 108),(R Z7092 u82 82),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3233⟩,⟨⟨(R Z324 u8 8),Z4522,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1504,Z6564,Z1504,Z1504⟩,⟨Z2449,Z7251,Z2449,Z2449⟩,Z3386⟩,⟨⟨Z647,(R Z4654 u112 112),Z647,Z647⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6813 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2802 u86 86),(R Z7534 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3746⟩,⟨⟨(R u22 Z890 22),(R Z5175 u112 112),(R u22 Z890 22),(R u22 Z890 22)⟩,⟨(R u37 Z1960 37),(R Z6951 u82 82),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2981 121),Z7747,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4412,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1380 91),Z6032,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2304 101),Z7128,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3267⟩,⟨⟨Z460,(R Z4554 u36 36),Z460,Z460⟩,⟨(R u22 Z1520 22),Z6715,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u52 Z2554 52),(R Z7318 u82 82),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3550⟩,⟨⟨Z691,Z4684,Z691,Z691⟩,⟨(R Z1788 u36 36),Z6855,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2850,(R Z7565 u82 82),Z2850,Z2850⟩,Z3835⟩,⟨⟨(R u91 Z982 91),(R Z5345 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1999 101),Z6983,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z3105,Z7806,Z3105,Z3105⟩,(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4452,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1397 27),(R (R Z6182 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2350 u38 38),Z7171,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3299⟩,⟨⟨Z509,(R Z4586 u36 36),Z509,Z509⟩,⟨(R u27 Z1558 27),Z6742,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2639,Z7362,Z2639,Z2639⟩,Z3614⟩,⟨⟨Z714,(R Z4720 u56 56),Z714,Z714⟩,⟨(R Z1867 u116 116),Z6892,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2929 57),(R (R Z7596 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3881⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),(R Z5538 u56 56),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨(R u121 Z2106 121),Z7008,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3161,Z4236⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4488 u112 112),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1429 91),(R Z6400 u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,(R Z7212 u82 82),Z2401,Z2401⟩,Z3337⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4620,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1596 91),Z6778,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2712 37),(R (R (R Z7500 u21 21) u82 82) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3661⟩,⟨⟨(R u80 Z759 80),(R Z5078 u36 36),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 Z1901 101),Z6914,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2948 57),(R (R Z7625 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4094 u112 112)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z5716 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2158 108),Z7042,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3198,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4380,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1345,(R (R Z5848 u56 56) u112 112),Z1345,Z1345⟩,⟨(R u108 Z2264 108),(R (R Z7097 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3245⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4530,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u22 Z1508 22),Z6598,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2461 u16 16) u44 44),Z7270,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3417⟩,⟨⟨Z668,(R (R Z4660 u56 56) u112 112),Z668,Z668⟩,⟨(R (R Z1733 u36 36) u38 38),Z6829,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2806,(R Z7540 u82 82),Z2806,Z2806⟩,Z3758⟩,⟨⟨(R u22 Z901 22),Z5180,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u37 Z1970 37),(R Z6957 u82 82),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7758,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1384 91),Z6065,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2313 101),Z7135,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3274⟩,⟨⟨Z475,(R (R Z4562 u36 36) u112 112),Z475,Z475⟩,⟨Z1536,Z6722,Z1536,Z1536⟩,⟨Z2584,(R (R Z7324 u21 21) u85 85),Z2584,Z2584⟩,Z3570⟩,⟨⟨(R u80 Z700 80),Z4692,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1812,Z6873,Z1812,Z1812⟩,⟨Z2858,(R (R Z7580 u21 21) u85 85),Z2858,Z2858⟩,Z3859⟩,⟨⟨(R u52 Z999 52),(R Z5376 u36 36),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6992,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z3118 57),Z7834,(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4462,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1401 27),(R (R (R Z6349 u21 21) u82 82) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2361,Z7177,Z2361,Z2361⟩,Z3308⟩,⟨⟨(R u27 Z518 27),(R Z4596 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1565 27),(R (R Z6751 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2645 u116 116),Z7375,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3619⟩,⟨⟨Z722,Z4728,Z722,Z722⟩,⟨(R (R u37 Z1888 37) u38 38),Z6898,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2933 121),(R (R Z7602 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3891⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),(R (R Z5568 u56 56) u112 112),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z2122,Z7015,Z2122,Z2122⟩,Z3175,Z4248⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4498 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1470,(R (R Z6441 u21 21) u85 85),Z1470,Z1470⟩,⟨Z2407,(R (R Z7217 u21 21) u85 85),Z2407,Z2407⟩,Z3352⟩,⟨⟨(R u80 Z592 80),Z4630,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1606,(R Z6797 u82 82),Z1606,Z1606⟩,⟨(R u101 Z2732 101),(R Z7517 u82 82),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3690⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5085,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1932 101),Z6921,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2952 57),Z7691,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4102⟩,⟨⟨(R u24 (R u22 Z1203 22) 24),(R Z5760 u36 36),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z2170,Z7052,Z2170,Z2170⟩,Z3202,(R Z4286 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4296,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5775 u36 36) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2201 108),(R (R (R Z7082 u21 21) u82 82) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3207⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4508,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1496,Z6536,Z1496,Z1496⟩,⟨(R Z2431 u112 112),(R (R Z7224 u21 21) u85 85),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3373⟩,⟨⟨(R u108 Z606 108),Z4640,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u80 Z1644 80),(R Z6804 u82 82),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u22 Z2771 22),(R Z7525 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3707⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z5114,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1938 101),Z6927,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2974 121),Z7703,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4394 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1357 u82 82),(R Z5871 u56 56),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z7104 u21 21) u85 85),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3258⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4540 u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1513,Z6618,Z1513,Z1513⟩,⟨(R u121 Z2525 121),(R (R (R Z7307 u21 21) u82 82) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3439⟩,⟨⟨Z678,(R Z4670 u112 112),Z678,Z678⟩,⟨Z1759,Z6842,Z1759,Z1759⟩,⟨(R Z2830 u56 56),(R Z7554 u82 82),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3799⟩,⟨⟨(R u27 Z954 27),(R Z5276 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1985 101),(R (R Z6963 u21 21) u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7771,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4436,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1390 91),Z6070,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,Z7144,Z2325,Z2325⟩,(R Z3288 u56 56)⟩,⟨⟨Z498,(R Z4572 u36 36),Z498,Z498⟩,⟨(R Z1547 u86 86),Z6729,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2592 u82 82),Z7344,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3579⟩,⟨⟨Z707,Z4704,Z707,Z707⟩,⟨(R u108 Z1846 108),Z6883,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7587 u21 21) u85 85),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3866⟩,⟨⟨(R u52 (R u24 Z1008 24) 52),(R Z5381 u36 36),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u72 Z2053 72),Z6999,(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R u121 Z3138 121),Z4206⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4472,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1422 91),(R Z6368 u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2379 u112 112),(R (R (R Z7202 u21 21) u82 82) u85 85),(R Z2379 u112 112),(R Z2379 u112 112)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u91 Z554 91),(R Z4606 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1580 91),Z6762,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2662 52),(R (R (R Z7491 u21 21) u82 82) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3637⟩,⟨⟨(R Z747 u16 16),(R Z4975 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 Z1893 101),(R (R Z6904 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2940 121),(R (R Z7609 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4074⟩,⟨⟨Z1148,Z5606,Z1148,Z1148⟩,⟨(R u108 Z2144 108),Z7029,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3188,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4304,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5780 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2251 108),(R Z7087 u82 82),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3211⟩,⟨⟨Z300,(R Z4516 u36 36),Z300,Z300⟩,⟨Z1501,Z6552,Z1501,Z1501⟩,⟨Z2437,Z7239,Z2437,Z2437⟩,Z3382⟩,⟨⟨Z621,Z4648,Z621,Z621⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6809 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2790,(R Z7530 u82 82),Z2790,Z2790⟩,Z3719⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z5156 u36 36),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1957,(R Z6948 u82 82),Z1957,Z1957⟩,⟨(R u121 Z2978 121),Z7738,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4406 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z1377 27),Z6024,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),Z7119,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3263⟩,⟨⟨(R u65 Z441 65),Z4548,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1517 22),Z6710,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2541,(R Z7314 u82 82),Z2541,Z2541⟩,Z3463⟩,⟨⟨Z688,(R Z4678 u56 56),Z688,Z688⟩,⟨Z1763,Z6848,Z1763,Z1763⟩,⟨Z2840,(R Z7559 u82 82),Z2840,Z2840⟩,Z3823⟩,⟨⟨(R u91 Z971 91),Z5335,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1996 101),(R (R Z6969 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u108 Z3094 108),Z7789,(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4446,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1394,Z6096,Z1394,Z1394⟩,⟨Z2342,Z7164,Z2342,Z2342⟩,Z3294⟩,⟨⟨Z506,(R Z4580 u36 36),Z506,Z506⟩,⟨(R Z1551 u86 86),(R (R Z6735 u21 21) u85 85),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u52 Z2600 52),Z7353,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3595⟩,⟨⟨(R u80 Z711 80),(R Z4714 u56 56),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u108 Z1855 108),(R (R Z6888 u21 21) u85 85),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z7592 u21 21) u85 85),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3875⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z5402 u112 112),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u121 Z2093 121),Z7004,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3150 121),(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4482,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1426 91),(R Z6384 u82 82),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R Z7207 u82 82),Z2388,Z2388⟩,Z3321⟩,⟨⟨Z565,Z4614,Z565,Z565⟩,⟨(R u91 Z1590 91),Z6769,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R (R Z7496 u21 21) u82 82) u85 85),(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,Z3644⟩,⟨⟨(R u80 Z754 80),(R Z5043 u56 56),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1897 101),Z6909,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2945 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4084 u36 36)⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z5649 u56 56),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2155 108),Z7036,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3195,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4312,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1329,(R Z5788 u36 36),Z1329,Z1329⟩,⟨(R u108 Z2258 108),(R Z7093 u82 82),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3234⟩,⟨⟨(R u72 Z334 72),Z4524,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u22 Z1505 22),Z6566,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7256,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3388⟩,⟨⟨Z660,(R Z4656 u112 112),Z660,Z660⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6815 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2803 u86 86),(R Z7536 u82 82),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3750⟩,⟨⟨(R u22 Z894 22),(R Z5177 u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u37 Z1961 37),(R Z6953 u82 82),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2982 121),Z7754,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4414,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1381 91),(R Z6048 u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2307 101),Z7131,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3268⟩,⟨⟨Z463,(R Z4556 u36 36),Z463,Z463⟩,⟨Z1527,(R Z6717 u82 82),Z1527,Z1527⟩,⟨(R u52 Z2557 52),(R Z7319 u82 82),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3563⟩,⟨⟨(R Z694 u16 16),Z4686,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1791,Z6857,Z1791,Z1791⟩,⟨Z2853,(R Z7566 u82 82),Z2853,Z2853⟩,Z3841⟩,⟨⟨Z985,(R Z5363 u36 36),Z985,Z985⟩,⟨(R u101 Z2000 101),Z6986,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z3106 57),Z7810,(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4454 u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1398 27),Z6202,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2351 u38 38),Z7172,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3301⟩,⟨⟨Z510,(R Z4588 u36 36),Z510,Z510⟩,⟨(R u27 Z1559 27),Z6747,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2641 u116 116),Z7368,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3615⟩,⟨⟨Z715,Z4722,Z715,Z715⟩,⟨(R u37 Z1879 37),Z6893,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2930 121),(R (R Z7597 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3882⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),(R (R Z5544 u36 36) u112 112),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨(R u121 Z2109 121),Z7010,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3172,Z4242⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4490,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1430 91),(R (R Z6416 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,(R Z7213 u82 82),Z2403,Z2403⟩,Z3339⟩,⟨⟨(R Z589 u44 44),(R Z4622 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1597 91),(R (R (R Z6793 u21 21) u82 82) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2714 37),(R Z7512 u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3663⟩,⟨⟨(R u80 Z760 80),(R Z5081 u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1902 101),Z6915,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2949 57),(R (R Z7630 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4096 u112 112)⟩,⟨⟨(R Z1199 u88 88),(R (R Z5734 u56 56) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2159 108),Z7043,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3199,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4382 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1352,(R (R Z5849 u56 56) u112 112),Z1352,Z1352⟩,⟨(R u108 Z2265 108),(R (R Z7098 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3246⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4532,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u22 Z1509 22),Z6600,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u57 Z2490 57),Z7278,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3432⟩,⟨⟨Z669,(R Z4662 u112 112),Z669,Z669⟩,⟨(R (R Z1734 u36 36) u38 38),Z6830,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2817,(R Z7541 u82 82),Z2817,Z2817⟩,Z3762⟩,⟨⟨Z907,Z5184,Z907,Z907⟩,⟨(R u37 Z1971 37),(R Z6958 u82 82),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7760,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4426,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1385 91),Z6066,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2316 101),Z7136,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3276⟩,⟨⟨Z478,(R (R Z4564 u36 36) u112 112),Z478,Z478⟩,⟨Z1538,Z6723,Z1538,Z1538⟩,⟨(R Z2588 u116 116),(R (R Z7326 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3572⟩,⟨⟨(R u80 Z701 80),(R Z4696 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1813,Z6875,Z1813,Z1813⟩,⟨Z2887,(R (R Z7582 u21 21) u85 85),Z2887,Z2887⟩,Z3860⟩,⟨⟨(R u24 Z1001 24),(R Z5377 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6993,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z3123 57),Z7835,(R u57 Z3123 57),(R u57 Z3123 57)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4464,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1402 27),(R (R (R Z6350 u21 21) u82 82) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,Z7178,Z2374,Z2374⟩,(R Z3311 u112 112)⟩,⟨⟨(R u27 Z522 27),Z4598,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1566 27),Z6753,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2646,Z7383,Z2646,Z2646⟩,Z3620⟩,⟨⟨Z724,Z4730,Z724,Z724⟩,⟨(R u101 Z1889 101),Z6899,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2934 121),(R (R Z7603 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4052⟩,⟨⟨(R u22 Z1112 22),(R Z5583 u56 56),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2134,Z7022,Z2134,Z2134⟩,Z3179,Z4250⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4500 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1477,Z6494,Z1477,Z1477⟩,⟨Z2421,(R (R Z7218 u21 21) u85 85),Z2421,Z2421⟩,Z3353⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4632,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u24 Z1621 24),(R Z6798 u82 82),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u101 Z2734 101),(R Z7519 u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3691⟩,⟨⟨(R u80 Z806 80),Z5087,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 Z1933 101),Z6922,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2953 57),Z7694,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4104⟩,⟨⟨(R u24 Z1206 24),(R (R Z5769 u36 36) u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2193 u44 44),(R Z7054 u82 82),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3203,(R Z4288 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24413 ok24413)
