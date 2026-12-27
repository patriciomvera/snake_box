import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s25783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927928028200990) (lf 57349) (lf 57349)) (node (lf 1026919682362613922) (lf 1112519960850972708) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15906480269) (lf 882795692287361060) (lf 15906480269) (lf 15906480269)) (lf 16980549813)) (node (node (lf 85771571798148) (lf 1008922877850550356) (lf 85771571798148) (lf 85771571798148)) (node (lf 11879702695) (lf 8117261021547782684680) (lf 11879702695) (lf 11879702695)) (lf 1810651) (lf 70927023611969)) (node (node (lf 10330428900450345598984) (lf 6862945485923151052828) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466519) (lf 8117288045344570212364) (lf 1466519) (lf 1466519)) (lf 13134604257418382180388) (lf 3391803)) (node (node (lf 88521357615255) (lf 1144050660901109880) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 1071934785230585870) (lf 12819325087) (lf 12819325087)) (lf 139104396091627) (lf 3252619))) (node (node (node (lf 873787397950718084) (lf 878307492130979886) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515783) (lf 129749620326451) (lf 15503515783) (lf 15503515783)) (node (lf 14295916691) (lf 882802289357127728) (lf 14295916691) (lf 14295916691)) (lf 13872528070710259515448)) (node (node (lf 927828394321764486) (lf 1035953271707844708) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450033) (lf 738665111048454152) (lf 1450033) (lf 1450033)) (lf 12839366271999406669852) (lf 3195149)) (node (node (lf 102815008792731) (lf 9297996768450533867548) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 107761535320076) (lf 8120639529) (lf 8120639529)) (lf 134705543946405) (lf 3162443)) (node (node (lf 18144022470681) (lf 1062947927477813256) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115624272032) (lf 1071941381091983386) (lf 106115624272032) (lf 106115624272032)) (lf 140203907735727) (lf 107212853870620))) (node (node (node (lf 13221601413) (lf 1116999922052169780) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 16577822828) (lf 97318121808009) (lf 97318121808009)) (node (lf 188024407908374) (lf 14764703804) (lf 188024407908374) (lf 188024407908374)) (lf 17114816699)) (node (node (lf 792721505079378060) (lf 810733704497758236) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 864788446912512144) (lf 882780299124572168) (lf 864788446912512144) (lf 864788446912512144)) (lf 15101288607) (lf 3375385)) (node (node (lf 6241361947) (lf 9150611967044938924060) (lf 6241361947) (lf 6241361947)) (node (lf 1126004372998078618) (lf 7231817309306648477710) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16712081637) (lf 3539287)) (node (node (lf 88521223381137) (lf 882803942785318926) (lf 88521223381137) (lf 88521223381137)) (node (lf 8412634141899923931268) (lf 7231916398394055458848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 111830139851395718072385586) (lf 138551552508028))) (node (node (node (lf 9740205152082650513412) (lf 1026927930309902400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288637453) (lf 630578719991365640) (lf 3288637453) (lf 3288637453)) (node (lf 14295834777) (lf 14764703824) (lf 14295834777) (lf 14295834777)) (lf 1139548161054703836)) (node (node (lf 10182981046451145162756) (lf 1135017066924834888) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 93091568025198314593337380) (lf 78074720927756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1843421) (lf 3457321)) (node (node (lf 121506840682651) (lf 9371846808334429126708) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570810909) (lf 9529950222) (lf 68723570810909) (lf 68723570810909)) (lf 7449976939) (lf 3408231)) (node (node (lf 11208532131) (lf 16577200160) (lf 11208532131) (lf 11208532131)) (node (lf 1695949) (lf 130852622024736) (lf 1695949) (lf 1695949)) (lf 2007157) (lf 878304192388087836)))) (node (node (node (node (lf 548883) (lf 878304193193394216) (lf 548883) (lf 548883)) (node (lf 1026919682362613892) (lf 11812134960) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7449731087) (lf 11006509092) (lf 7449731087) (lf 7449731087)) (lf 9298276040562678857908)) (node (node (lf 112160656171140) (lf 1117009268907638868) (lf 112160656171140) (lf 112160656171140)) (node (lf 131403519221927) (lf 6051252706886319079432) (lf 131403519221927) (lf 131403519221927)) (lf 1794259) (lf 70926620958785)) (node (node (lf 101715631349897) (lf 9297915703657241051164) (lf 101715631349897) (lf 101715631349897)) (node (lf 1368215) (lf 90169349013516) (lf 1368215) (lf 1368215)) (lf 130307497681093) (lf 3350935)) (node (node (lf 10805829783) (lf 806229004821676040) (lf 10805829783) (lf 10805829783)) (node (lf 17114325151) (lf 8117288053041151606810) (lf 17114325151) (lf 17114325151)) (lf 1080994218402152652) (lf 3449251))) (node (node (node (lf 2483101701) (lf 1026927929101942830) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 13154803780) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241820755) (lf 129754184122416) (lf 6241820755) (lf 6241820755)) (lf 2056315)) (node (node (lf 79724190736521) (lf 1144039662764933220) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477609) (lf 738665114269679624) (lf 4362477609) (lf 4362477609)) (lf 139103322218709) (lf 3326221)) (node (node (lf 837756402579759250) (lf 9298023790048298139676) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622745) (lf 9395896332) (lf 12416622745) (lf 12416622745)) (lf 1612353544697692198) (lf 3211601)) (node (node (lf 10625612834976808796184) (lf 882803942651101196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 565315) (lf 10335420442) (lf 565315) (lf 565315)) (lf 8855513644349823500462) (lf 107214464483380))) (node (node (node (lf 1543626759) (lf 900827140340645946) (lf 1543626759) (lf 1543626759)) (node (lf 11342749833) (lf 1466496) (lf 11342749833) (lf 11342749833)) (node (lf 14430150857) (lf 1062970465587003452) (lf 14430150857) (lf 14430150857)) (lf 70926889607277)) (node (node (lf 221203) (lf 1134993977180651550) (lf 221203) (lf 221203)) (node (lf 8855301943827497287824) (lf 129751499767816) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1144037465285902542) (lf 3244315)) (node (node (lf 2214830093) (lf 9372080982320913285148) (lf 2214830093) (lf 2214830093)) (node (lf 68723839311931) (lf 720654011073822734) (lf 68723839311931) (lf 68723839311931)) (lf 16711983273) (lf 3244381)) (node (node (lf 123705863938193) (lf 135800021286938) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120437257) (lf 8707655924293503942688) (lf 44535120437257) (lf 44535120437257)) (lf 2007251) (lf 878307490654584856))) (node (node (node (lf 110511187435657) (lf 1135014321366990912) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315267597) (lf 630578723212591112) (lf 7315267597) (lf 7315267597)) (node (lf 16711950489) (lf 129757136912476) (lf 16711950489) (lf 16711950489)) (lf 70927023726655)) (node (node (lf 2080579607) (lf 1135032460087623780) (lf 2080579607) (lf 2080579607)) (node (lf 134152566751396) (lf 639588121490604044) (lf 134152566751396) (lf 134152566751396)) (lf 6913040483) (lf 3440943)) (node (node (lf 990879889489084556) (lf 1135039059573309492) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592287) (lf 882783597659455502) (lf 4362592287) (lf 4362592287)) (lf 15906726115) (lf 3195245)) (node (node (lf 1859747) (lf 90163980427300) (lf 1859747) (lf 1859747)) (node (lf 1695939) (lf 1071944679627030560) (lf 1695939) (lf 1695939)) (lf 8121131061) (lf 963877533110681628)))) (node (node (node (node (lf 1335429) (lf 963877533915988008) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 96765009854512) (lf 6912548903) (lf 6912548903)) (node (lf 1513262256791076936) (lf 11006902308) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 974951)) (node (node (lf 9961593097067773902854) (lf 131955758227542) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11745419407) (lf 720650712538939400) (lf 11745419407) (lf 11745419407)) (lf 16846119067) (lf 3326211)) (node (node (lf 828750302635278472) (lf 7084360458003596869660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543157) (lf 792710504258076684) (lf 4362543157) (lf 4362543157)) (lf 15906676933) (lf 3178821)) (node (node (lf 87421577519247) (lf 74774777135112) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862567473) (lf 792718200839471130) (lf 70922862567473) (lf 70922862567473)) (lf 1957999) (lf 3187075))) (node (node (node (lf 4630618117) (lf 1135014320159031342) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218145800) (lf 990899682174271556) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832804051) (lf 1062946276331094064) (lf 14832804051) (lf 14832804051)) (lf 8523833435)) (node (node (lf 97316511015049) (lf 136355549569144) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030849705) (lf 8117360100739585015816) (lf 132503030849705) (lf 132503030849705)) (lf 139103053717661) (lf 3260687)) (node (node (lf 981886983952621714) (lf 9150539909450900865052) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711688377) (lf 9396289548) (lf 16711688377) (lf 16711688377)) (lf 1108016365720846502) (lf 3342673)) (node (node (lf 10625756967207516209176) (lf 16577036300) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1613893) (lf 10335813658) (lf 1613893) (lf 1613893)) (lf 16175194349) (lf 116557896908867))) (node (node (node (lf 11208302727) (lf 131954483085370) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 129754385449040) (lf 12416524425) (lf 12416524425)) (node (lf 16711950551) (lf 129755526299716) (lf 16711950551) (lf 16711950551)) (lf 68726792364093)) (node (node (lf 1946361875) (lf 954862086713409588) (lf 1946361875) (lf 1946361875)) (node (lf 417827) (lf 1062924286098538504) (lf 417827) (lf 417827)) (lf 1144037465017401502) (lf 3490079)) (node (node (lf 51129505521677) (lf 9371846801737359360040) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094124061) (lf 90169483231246) (lf 4094124061) (lf 4094124061)) (lf 16174882985) (lf 3375457)) (node (node (lf 123708011454617) (lf 135800021450778) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490495625) (lf 1062937480237908000) (lf 13490495625) (lf 13490495625)) (lf 2023635) (lf 1026927927625547800))) (node (node (node (lf 7379454317793297612932) (lf 1008916280780783688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315365901) (lf 639585919246123016) (lf 7315365901) (lf 7315365901)) (node (lf 1117015867253227672) (lf 15838740588) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816703)) (node (node (lf 14429659287) (lf 139654084034686) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 84671790792716) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1876069) (lf 3506485)) (node (node (lf 120957017759884) (lf 1117024661869101120) (lf 120957017759884) (lf 120957017759884)) (node (lf 8523341883) (lf 129751902421006) (lf 8523341883) (lf 8523341883)) (lf 16846282987) (lf 3342701)) (node (node (lf 3557105701) (lf 882803944261713956) (lf 3557105701) (lf 3557105701)) (node (lf 1925315) (lf 96768029491236) (lf 1925315) (lf 1925315)) (lf 7852564565) (lf 1116999920441557020)))) (node (node (node (node (lf 1597575) (lf 131954482937896) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 1466428) (lf 11745435815) (lf 11745435815)) (node (lf 184724396580936) (lf 882802288551755824) (lf 184724396580936) (lf 184724396580936)) (lf 2023655)) (node (node (lf 96217938927759) (lf 131956429316192) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040452239) (lf 720650715760164872) (lf 16040452239) (lf 16040452239)) (lf 68725987057749) (lf 3211529)) (node (node (lf 85232590831888008332066826) (lf 7822257242551085383708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 882782497342455820) (lf 4362543145) (lf 4362543145)) (lf 15369543845) (lf 3293509)) (node (node (lf 10671546511) (lf 16577003528) (lf 10671546511) (lf 10671546511)) (node (lf 106115691323553) (lf 882790193923850266) (lf 106115691323553) (lf 106115691323553)) (lf 13503584176538449985582) (lf 3359103))) (node (node (node (lf 9463472261) (lf 954870335466537012) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 14764703795) (lf 97318121824393) (lf 97318121824393)) (node (lf 16443416773) (lf 990899676335603772) (lf 16443416773) (lf 16443416773)) (lf 16980599003)) (node (node (lf 97317584773261) (lf 1144050657881211000) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751733905) (lf 990866690986704904) (lf 106114751733905) (lf 106114751733905)) (lf 9298167940976811278492) (lf 3227925)) (node (node (lf 33537319477275) (lf 9150593952646429409308) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751533025091634) (lf 8707854071681992327180) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 16712081639) (lf 3359063)) (node (node (lf 106113677910169) (lf 98415686975500) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953940565910645915652) (lf 7231862355198526914592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132507124990128) (lf 125357412974692))) (node (node (node (lf 1122313) (lf 900827140743299136) (lf 1122313) (lf 1122313)) (node (lf 15704998062) (lf 5903588682303826657288) (lf 15704998062) (lf 15704998062)) (node (lf 15101239497) (lf 1062957271447371844) (lf 15101239497) (lf 15101239497)) (lf 1139548161054703836)) (node (node (lf 5704491033) (lf 1135006071808557108) (lf 5704491033) (lf 5704491033)) (node (lf 1466531) (lf 990866693402886152) (lf 1466531) (lf 1466531)) (lf 53332555735073) (lf 3326241)) (node (node (lf 6241624093) (lf 1144046258022760488) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 96766553096206) (lf 68723839311925) (lf 68723839311925)) (lf 1117019166727536808) (lf 3391845)) (node (node (lf 8265006124671624773776) (lf 98417028595744) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 647179) (lf 8707745996286051516448) (lf 647179) (lf 647179)) (lf 1859795) (lf 1144021517937393688))) (node (node (node (lf 122891) (lf 1117002671837872200) (lf 122891) (lf 122891)) (node (lf 61026049777679) (lf 639585922467348488) (lf 61026049777679) (lf 61026049777679)) (lf 1794139) (lf 70927023841377)) (node (node (lf 18143619768329) (lf 1080950782188306456) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515671) (lf 720652910220017676) (lf 1515671) (lf 1515671)) (lf 13134604257418382426180) (lf 3424567)) (node (node (lf 34636831121435) (lf 1144046260170244168) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953575599) (lf 1062927584633421838) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 3482023)) (node (node (lf 125906229436579) (lf 98417297195044) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906480325) (lf 11006345252) (lf 15906480325) (lf 15906480325)) (lf 16712114389) (lf 878300893987373086))))) (node (node (node (node (node (lf 155653) (lf 131954482855966) (lf 155653) (lf 155653)) (node (lf 1026913085091496068) (lf 98417297588260) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062970472097415308) (lf 8117450188125295378468) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443547861)) (node (node (lf 918820095555379332) (lf 1026937276360065108) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819243183) (lf 8707556831907562078216) (lf 12819243183) (lf 12819243183)) (lf 14832853203) (lf 70926889590881)) (node (node (lf 88520954929289) (lf 7822176177757792567324) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 8781370831999322030092) (lf 1564839) (lf 1564839)) (lf 15906676963) (lf 3440955)) (node (node (lf 88521357615247) (lf 12013461564) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 720660606801412122) (lf 17114325179) (lf 17114325179)) (lf 139104396091621) (lf 3375481))) (node (node (node (lf 1089541) (lf 900827139535339566) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 129750358917180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698569875) (lf 8117450194722365145136) (lf 14698569875) (lf 14698569875)) (lf 1693419988264583224)) (node (node (lf 927837190414786694) (lf 131956697751652) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3288719401) (lf 8117306057544056471560) (lf 3288719401) (lf 3288719401)) (lf 12839492374438441861148) (lf 3244301)) (node (node (lf 102814874558611) (lf 7379562406379015110684) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639513) (lf 882782498147827724) (lf 8120639513) (lf 8120639513)) (lf 9003074083391570215076) (lf 3195211)) (node (node (lf 35736342749209) (lf 806222408020246540) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115624206496) (lf 107762474844186) (lf 106115624206496) (lf 106115624206496)) (lf 140203773452463) (lf 107212988088350))) (node (node (node (lf 13221798021) (lf 1135014320561684532) (lf 13221798021) (lf 13221798021)) (node (lf 11879653541) (lf 15972810803) (lf 11879653541) (lf 11879653541)) (node (lf 1761491) (lf 15838576700) (lf 1761491) (lf 1761491)) (lf 16846119099)) (node (node (lf 792721505079378056) (lf 864776900026302492) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1080969475564880040) (lf 882780302345797640) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 17114603735) (lf 3424537)) (node (node (lf 33537051025421) (lf 9298185919634883772444) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026805) (lf 84671925010446) (lf 35738222026805) (lf 35738222026805)) (lf 16175112393) (lf 3359067)) (node (node (lf 106113677893785) (lf 12013649934) (lf 106113677893785) (lf 106113677893785)) (node (lf 8412670170696942895236) (lf 96767761055776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023669) (lf 139651064135806))) (node (node (node (lf 9740205152083657170950) (lf 1035935129564659776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7315267621) (lf 8117197971152999383048) (lf 7315267621) (lf 7315267621)) (node (lf 16711852185) (lf 15838576720) (lf 16711852185) (lf 16711852185)) (lf 139104597410012)) (node (node (lf 10182981059645553180690) (lf 1144024266179592264) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 101167217918116) (lf 639588118269378572) (lf 101167217918116) (lf 101167217918116)) (lf 15101304993) (lf 3522857)) (node (node (lf 121506572230797) (lf 1080987067951611956) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 990869989521588238) (lf 8389107741) (lf 8389107741)) (lf 7449960547) (lf 3457383)) (node (node (lf 1351843) (lf 98417028759584) (lf 1351843) (lf 1351843)) (node (lf 1679555) (lf 10738466848) (lf 1679555) (lf 1679555)) (lf 8389599349) (lf 878307490923020316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307491728326696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 16577331248) (lf 1368103) (lf 1368103)) (node (lf 1958095) (lf 120957285662756) (lf 1958095) (lf 1958095)) (lf 2023543)) (node (node (lf 1171471) (lf 1135023667417153620) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 6493974564656153624584) (lf 105015240155279) (lf 105015240155279)) (lf 2056411) (lf 3162371)) (node (node (lf 10805780617) (lf 8412499009715336232988) (lf 10805780617) (lf 10805780617)) (node (lf 2023575) (lf 738667310071709708) (lf 2023575) (lf 2023575)) (lf 130307497681061) (lf 3375425)) (node (node (lf 105014166282383) (lf 806234502379896840) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 7231862351899992031258) (lf 1581121) (lf 1581121)) (lf 1135039063399416012) (lf 3473785))) (node (node (node (lf 4630585349) (lf 1035935128356700206) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 16577495108) (lf 31338833158153) (lf 31338833158153)) (node (lf 5704933445) (lf 130853695766576) (lf 5704933445) (lf 5704933445)) (lf 8523849851)) (node (node (lf 88520417992845) (lf 131956831969382) (lf 88520417992845) (lf 88520417992845)) (node (lf 1369129474381430824) (lf 792708305234821128) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 123709890928797) (lf 3162383)) (node (node (lf 981871590655615122) (lf 9371810766343270563868) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622837) (lf 120955675049996) (lf 16711622837) (lf 16711622837)) (lf 1612353545167495206) (lf 3244369)) (node (node (lf 10625756950164884652056) (lf 9395658764) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1614019) (lf 120956614574106) (lf 1614019) (lf 1614019)) (lf 9372026984762365821102) (lf 107214867136570))) (node (node (node (lf 2617368583) (lf 954870335869190202) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222793) (lf 2023552) (lf 101716705222793) (lf 101716705222793)) (node (lf 16711868629) (lf 1071977664975962172) (lf 16711868629) (lf 16711868629)) (lf 70926889492573)) (node (node (lf 10403111059) (lf 131952670801960) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564830864) (lf 130851011411976) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 1008926177661403294) (lf 3277083)) (node (node (lf 4093911069) (lf 1080956280149180446) (lf 4093911069) (lf 4093911069)) (node (lf 4094124085) (lf 8117288046444081840142) (lf 4094124085) (lf 4094124085)) (lf 15369576617) (lf 3277149)) (node (node (lf 123708011454621) (lf 882803943590625306) (lf 123708011454621) (lf 123708011454621)) (node (lf 180325276262408) (lf 882793492458733600) (lf 180325276262408) (lf 180325276262408)) (lf 2007219) (lf 900827138058944536))) (node (node (node (lf 110512261177481) (lf 1144021520621748288) (lf 110512261177481) (lf 110512261177481)) (node (lf 4093943821) (lf 5682236760618164142088) (lf 4093943821) (lf 4093943821)) (node (lf 16711753881) (lf 130856648556636) (lf 16711753881) (lf 16711753881)) (lf 115457138711704186634747966)) (node (node (lf 5838675991) (lf 1135033559599251558) (lf 5838675991) (lf 5838675991)) (node (lf 466983) (lf 5903651734897633214476) (lf 466983) (lf 466983)) (lf 6778806307) (lf 3309873)) (node (node (lf 120957017759898) (lf 9371846811632964010042) (lf 120957017759898) (lf 120957017759898)) (node (lf 8523358271) (lf 882783600880680974) (lf 8523358271) (lf 8523358271)) (lf 16846266603) (lf 3244397)) (node (node (lf 1351717) (lf 90167939924004) (lf 1351717) (lf 1351717)) (node (lf 1794255) (lf 1071944680835235872) (lf 1794255) (lf 1794255)) (lf 8389566565) (lf 1008913529384468508)))) (node (node (node (node (lf 1597573) (lf 1008913530189774888) (lf 1597573) (lf 1597573)) (node (lf 3154436131) (lf 135801497845808) (lf 3154436131) (lf 3154436131)) (node (lf 1513262256791076936) (lf 990882084149657636) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 974935)) (node (node (lf 9961593105863866925062) (lf 1135024766928781398) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040452263) (lf 8117288043145546956808) (lf 16040452263) (lf 16040452263)) (lf 1810525) (lf 3547567)) (node (node (lf 1269787) (lf 7822230220953321111580) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 7231916387398939181068) (lf 3825639465) (lf 3825639465)) (lf 15906676901) (lf 3195205)) (node (node (lf 10671579287) (lf 135798813327368) (lf 10671579287) (lf 10671579287)) (node (lf 70922862567457) (lf 96767358402586) (lf 70922862567457) (lf 70922862567457)) (lf 69826438291503) (lf 3219847))) (node (node (node (lf 303109) (lf 878304193998700596) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 1062957276212330564) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295916741) (lf 1071953475720052784) (lf 14295916741) (lf 14295916741)) (lf 8523833403)) (node (node (lf 97317584773263) (lf 138554572824700) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751783057) (lf 8781442887394336833544) (lf 106114751783057) (lf 106114751783057)) (lf 9298167940976811344076) (lf 3326223)) (node (node (lf 1286173) (lf 9298113862040845713436) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 990868890010124300) (lf 12416524441) (lf 12416524441)) (lf 16175128805) (lf 3391829)) (node (node (lf 88521357631641) (lf 98415686582284) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042054213) (lf 990876586591518746) (lf 55531042054213) (lf 55531042054213)) (lf 132507192107185) (lf 116561319952468))) (node (node (node (lf 10134610055) (lf 1116999922454822970) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 135805524607056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15101255833) (lf 130855037943876) (lf 15101255833) (lf 15101255833)) (lf 114852565098911132447113276)) (node (node (lf 5704458259) (lf 1008905282241953844) (lf 5704458259) (lf 5704458259)) (node (lf 417811) (lf 74775381278728) (lf 417811) (lf 417811)) (lf 1144034166482518174) (lf 3178785)) (node (node (lf 51131384602653) (lf 1080987067146305576) (lf 51131384602653) (lf 51131384602653)) (node (lf 8389107771) (lf 738668409583337486) (lf 8389107771) (lf 8389107771)) (lf 1117024664420122824) (lf 3440993)) (node (node (lf 123708011454609) (lf 990890334647713818) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646729) (lf 1071944679626866720) (lf 1646729) (lf 1646729)) (lf 2056419) (lf 131954482806808))) (node (node (node (lf 7379454317793767399558) (lf 1026930679290298440) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1351139265865973796) (lf 8117206978352254140424) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 1117010369560772760) (lf 15972958318) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114718399)) (node (node (lf 14429708439) (lf 1135043455203901560) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 693631313797922828) (lf 1515699) (lf 1515699)) (lf 59930162520133) (lf 3522869)) (node (node (lf 1302559) (lf 1144046259633373248) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 130851414065166) (lf 4228243487) (lf 4228243487)) (lf 1958123) (lf 3162479)) (node (node (lf 6778331173) (lf 11006271524) (lf 6778331173) (lf 6778331173)) (node (lf 1925339) (lf 792723699739787300) (lf 1925339) (lf 1925339)) (lf 7852564533) (lf 1135014318951071772)))) (node (node (node (node (lf 1335443) (lf 1116999921246863400) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 2023484) (lf 15503532199) (lf 15503532199)) (node (lf 5839167571) (lf 11811651632) (lf 5839167571) (lf 5839167571)) (lf 2023639)) (node (node (lf 113810124972175) (lf 1117015865977405536) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384938639) (lf 6493992579054663139336) (lf 131403384938639) (lf 131403384938639)) (lf 68725987057693) (lf 3227913)) (node (node (lf 85232590957989897477251082) (lf 8264979100320919928860) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 9395732492) (lf 4362543129) (lf 4362543129)) (lf 134706081079493) (lf 3342661)) (node (node (lf 12819095695) (lf 98415418146824) (lf 12819095695) (lf 12819095695)) (node (lf 106115288670369) (lf 10335256602) (lf 106115288670369) (lf 106115288670369)) (lf 13503584176538181550126) (lf 3383707))) (node (node (node (lf 11074084997) (lf 1008913530995081268) (lf 11074084997) (lf 11074084997)) (node (lf 11879653543) (lf 14765416540) (lf 11879653543) (lf 11879653543)) (node (lf 1098999269653364932) (lf 1062957271447273532) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980598971)) (node (node (lf 97317584773257) (lf 1144052856904466556) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607913) (lf 1062924286098374664) (lf 132504104607913) (lf 132504104607913)) (lf 9298154428528259072156) (lf 3277077)) (node (node (lf 51129505521691) (lf 9298167905236374257692) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 8781641047976964751372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175128777) (lf 3424599)) (node (node (lf 106113677910161) (lf 806234502782550030) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377247941) (lf 90170691190816) (lf 125908377247941) (lf 125908377247941)) (lf 1007733) (lf 126456924602470))) (node (node (node (lf 40134926082057) (lf 954870336271843392) (lf 40134926082057) (lf 40134926082057)) (node (lf 15704998050) (lf 6051162634893771505672) (lf 15704998050) (lf 15704998050)) (node (lf 16711950549) (lf 1071964470836330564) (lf 16711950549) (lf 16711950549)) (lf 139105000128748)) (node (node (lf 5704687641) (lf 131954281414720) (lf 5704687641) (lf 5704687641)) (node (lf 1466515) (lf 8781713103371979554824) (lf 1466515) (lf 1466515)) (lf 70925010313249) (lf 3375401)) (node (node (lf 51131384569869) (lf 9371846805035894243374) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362575901) (lf 792711605111881742) (lf 4362575901) (lf 4362575901)) (lf 1117024664419893416) (lf 3457381)) (node (node (lf 8265006124671624741008) (lf 10737836064) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 876635) (lf 10738073632) (lf 876635) (lf 876635)) (lf 1859763) (lf 878288799225069596))) (node (node (node (lf 221195) (lf 1135017070347386952) (lf 221195) (lf 221195)) (node (lf 61027123585039) (lf 693629113432489992) (lf 61027123585039) (lf 61027123585039)) (lf 6241869907) (lf 70927023841345)) (node (node (lf 2214797321) (lf 9371846792941266337816) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 7231844329804901122060) (lf 2023609) (lf 2023609)) (lf 13134604257418382426148) (lf 3506487)) (node (node (lf 18144022421519) (lf 1117024664016584800) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 8707854072781503954958) (lf 12953575583) (lf 12953575583)) (lf 7315742821) (lf 3359091)) (node (node (lf 125906229469349) (lf 135800692539428) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758931085) (lf 1062939679261163556) (lf 13758931085) (lf 13758931085)) (lf 16712114357) (lf 878307491057238046))))) (node (node (node (node (node (lf 155655) (lf 1135014319085289502) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 11811577904) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449747535) (lf 8781532974780047196196) (lf 7449747535) (lf 7449747535)) (lf 16443547829)) (node (node (lf 112159850864772) (lf 1035944475614822484) (lf 112159850864772) (lf 112159850864772)) (node (lf 11879702671) (lf 8781343808202534502408) (lf 11879702671) (lf 11879702671)) (lf 16846135515) (lf 70926889590849)) (node (node (lf 10805780631) (lf 8264898035527627112476) (lf 10805780631) (lf 10805780631)) (node (lf 1564823) (lf 738667308729532428) (lf 1564823) (lf 1564823)) (lf 15369789637) (lf 3506491)) (node (node (lf 10805829787) (lf 806221308240166920) (lf 10805829787) (lf 10805829787)) (node (lf 12819226783) (lf 87971265249306) (lf 12819226783) (lf 12819226783)) (lf 9298240007368016167116) (lf 3408249))) (node (node (node (lf 872488965) (lf 954870335063883822) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 130853897093180) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 11811815472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040053)) (node (node (lf 927837191354318991) (lf 1117018065000661092) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4362477615) (lf 8707601867903835865096) (lf 4362477615) (lf 4362477615)) (lf 12839492372788973043740) (lf 3260685)) (node (node (lf 120409073885339) (lf 7822284264148849655836) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 8117450174931155845132) (lf 12953526453) (lf 12953526453)) (lf 1612353545167495266) (lf 3342667)) (node (node (lf 53328528793625) (lf 806234502648332300) (lf 53328528793625) (lf 53328528793625)) (node (lf 869299194036617376) (lf 8117450182627737239578) (lf 869299194036617376) (lf 869299194036617376)) (lf 9372026984762366017742) (lf 107213659177000))) (node (node (node (lf 1105927) (lf 1144021519816441908) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 15973376110) (lf 101716168319113) (lf 101716168319113)) (node (lf 1761431) (lf 15972810812) (lf 1761431) (lf 1761431)) (lf 9372081034554964132026)) (node (node (lf 792721505079361672) (lf 1008892088102420508) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1080961229026295952) (lf 9127460872) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 17114603679) (lf 3162395)) (node (node (lf 51129237069837) (lf 9371972895929856196636) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362575931) (lf 720654009731645454) (lf 4362575931) (lf 4362575931)) (lf 16175112361) (lf 3178845)) (node (node (lf 123705863938201) (lf 16577052686) (lf 123705863938201) (lf 123705863938201)) (node (lf 8412670172895966150788) (lf 792721500716531744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056437) (lf 878287699444989976))) (node (node (node (lf 9740205152083657170948) (lf 131954483134528) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4094042125) (lf 8707493781512778776584) (lf 4094042125) (lf 4094042125)) (node (lf 16711950537) (lf 15972810832) (lf 16711950537) (lf 16711950537)) (lf 2089087)) (node (node (lf 10182981059645553131524) (lf 131956428898400) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 134152768102578) (lf 8117206980551277395980) (lf 134152768102578) (lf 134152768102578)) (lf 1843361) (lf 3391789)) (node (node (lf 121506840682637) (lf 1080989266974900276) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592315) (lf 1071934784022216718) (lf 4362592315) (lf 4362592315)) (lf 8255299691) (lf 3539303)) (node (node (lf 15235063971) (lf 135800424103968) (lf 15235063971) (lf 15235063971)) (node (lf 1794253) (lf 990879885126402080) (lf 1794253) (lf 1794253)) (lf 8121131109) (lf 900827138327379996)))) (node (node (node (node (lf 1106053) (lf 900827139132686376) (lf 1106053) (lf 1106053)) (node (lf 2751782947) (lf 96762392371248) (lf 2751782947) (lf 2751782947)) (node (lf 1695887) (lf 129753378816036) (lf 1695887) (lf 1695887)) (lf 991351)) (node (node (lf 25840603750407) (lf 1144030866671910996) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458762415) (lf 720650711196762120) (lf 131404458762415) (lf 131404458762415)) (lf 1794203) (lf 3195139)) (node (node (lf 12416458905) (lf 1080959578549895196) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361316282518) (lf 8117306059743079727116) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 125909316706469) (lf 3440961)) (node (node (lf 10805829775) (lf 74770817638408) (lf 10805829775) (lf 10805829775)) (node (lf 35738356260897) (lf 90170288537626) (lf 35738356260897) (lf 35738356260897)) (lf 1135037413930598604) (lf 3506553))) (node (node (node (lf 106501) (lf 131954482987054) (lf 106501) (lf 106501)) (node (lf 10920724719606218145828) (lf 107764152664132) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6241820741) (lf 11812208688) (lf 6241820741) (lf 6241820741)) (lf 8389615707)) (node (node (lf 97316511015053) (lf 1117019164512288870) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783081) (lf 96766150443016) (lf 106114751783081) (lf 106114751783081)) (lf 139103322218653) (lf 3211535)) (node (node (lf 981886983952629915) (lf 9371846795140289593372) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526441) (lf 129751768203276) (lf 12953526441) (lf 12953526441)) (lf 16040911075) (lf 3260753)) (node (node (lf 10625756967207516225564) (lf 12013633548) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1728707) (lf 129752707727386) (lf 1728707) (lf 1728707)) (lf 9372026984762097385646) (lf 107215269789760))) (node (node (node (lf 9597689991) (lf 1008913531397734458) (lf 9597689991) (lf 9597689991)) (node (lf 12416589993) (lf 120958292295760) (lf 12416589993) (lf 12416589993)) (node (lf 14430150809) (lf 13153992772) (lf 14430150809) (lf 14430150809)) (lf 70926889492541)) (node (node (lf 14161240211) (lf 1134999474738790440) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 9127854088) (lf 434227) (lf 434227)) (lf 1144037465285902494) (lf 3326235)) (node (node (lf 6241394717) (lf 9371846796239801221150) (lf 6241394717) (lf 6241394717)) (node (lf 33539064504349) (lf 6493992582353198022670) (lf 33539064504349) (lf 33539064504349)) (lf 16712081609) (lf 3342685)) (node (node (lf 106113677861009) (lf 12013748250) (lf 106113677861009) (lf 106113677861009)) (node (lf 1646789) (lf 10737909792) (lf 1646789) (lf 1646789)) (lf 2056439) (lf 954870333587488792))) (node (node (node (lf 7379382255801213173892) (lf 954873085252239432) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315365925) (lf 639585917903945736) (lf 7315365925) (lf 7315365925)) (node (lf 1117015867253227720) (lf 14764998748) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 14093889002893577470014)) (node (node (lf 5838725143) (lf 136355549151352) (lf 5838725143) (lf 5838725143)) (node (lf 974905) (lf 693631312455745548) (lf 974905) (lf 974905)) (lf 15504023779) (lf 3391797)) (node (node (lf 990879889489084556) (lf 1080989267377553466) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341807) (lf 9530114062) (lf 4228341807) (lf 4228341807)) (lf 1941739) (lf 3260781)) (node (node (lf 2751766563) (lf 135800692375588) (lf 2751766563) (lf 2751766563)) (node (lf 1925327) (lf 792723698397610020) (lf 1925327) (lf 1925327)) (lf 8389566549) (lf 1026927927893983260)))) (node (node (node (node (lf 1204359) (lf 1026927928699289640) (lf 1204359) (lf 1204359)) (node (lf 3154436103) (lf 107764152565820) (lf 3154436103) (lf 3154436103)) (node (lf 184723389923400) (lf 1062939679261327396) (lf 184723389923400) (lf 184723389923400)) (lf 2040055)) (node (node (lf 9961593105864873598986) (lf 1026943873429831776) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12819226767) (lf 8707583853505326350344) (lf 12819226767) (lf 12819226767)) (lf 68725987057755) (lf 3383707)) (node (node (lf 32437673631771) (lf 1080962877084827676) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 96766418878476) (lf 3825639449) (lf 3825639449)) (lf 16443547845) (lf 3227973)) (node (node (lf 10671579279) (lf 882803942382665736) (lf 10671579279) (lf 10671579279)) (node (lf 70922862469153) (lf 792718202181648410) (lf 70922862469153) (lf 70922862469153)) (lf 13503584176538450182222) (lf 3375485))) (node (node (node (lf 565253) (lf 878307492533633076) (lf 565253) (lf 565253)) (node (lf 92919941079177) (lf 1466448) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832804037) (lf 8707854091473201627184) (lf 14832804037) (lf 14832804037)) (lf 17114833147)) (node (node (lf 88520417976457) (lf 139654084452478) (lf 88520417976457) (lf 88520417976457)) (node (lf 132504104607919) (lf 882780298319200264) (lf 132504104607919) (lf 132504104607919)) (lf 8265136760400524181660) (lf 3178773)) (node (node (lf 2214830107) (lf 9150548916650155622428) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 1062926485121794060) (lf 16711622825) (lf 16711622825)) (lf 16711999717) (lf 3490133)) (node (node (lf 88521357631633) (lf 135799081926668) (lf 88521357631633) (lf 88521357631633)) (node (lf 11953868501719538221060) (lf 1062934181703188506) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16175194289) (lf 123154966773827))) (node (node (node (lf 11208351879) (lf 1135014320964337722) (lf 11208351879) (lf 11208351879)) (node (lf 12483674274) (lf 1071977665580089436) (lf 12483674274) (lf 12483674274)) (node (lf 14430052505) (lf 13154385988) (lf 14430052505) (lf 14430052505)) (lf 139105067180253)) (node (node (lf 5704491027) (lf 1026919680751468596) (lf 5704491027) (lf 5704491027)) (node (lf 1482931) (lf 8707854069482969071624) (lf 1482931) (lf 1482931)) (lf 1843297) (lf 3211553)) (node (node (lf 4093878285) (lf 1117024660258488360) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860061) (lf 8117306060842591354894) (lf 68723570860061) (lf 68723570860061)) (lf 1117024664420122792) (lf 3514795)) (node (node (lf 8264866511433774596240) (lf 738678303241830432) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 647235) (lf 107762877497376) (lf 647235) (lf 647235)) (lf 2056403) (lf 1116999920173121560))) (node (node (node (lf 7379454317793767399556) (lf 1035937878545055816) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1433647) (lf 8707502788712033533960) (lf 1433647) (lf 1433647)) (node (lf 1117015867253129368) (lf 1062970465587003472) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1148555360443678910)) (node (node (lf 7895918115861830975622) (lf 6641539518842936737816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 8117261023746805940236) (lf 1564857) (lf 1564857)) (lf 64328745918533) (lf 3359031)) (node (node (lf 18144022454295) (lf 9371900862525073948744) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341855) (lf 9530507278) (lf 8523341855) (lf 8523341855)) (lf 1925347) (lf 3285391)) (node (node (lf 55528894308389) (lf 12013830180) (lf 55528894308389) (lf 55528894308389)) (node (lf 1053962173398220994) (lf 8707655926492527198244) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 16980582645) (lf 1144021518205829148)))) (node (node (node (node (lf 1597587) (lf 1135014319756378152) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 120958292295740) (lf 15503515811) (lf 15503515811)) (node (lf 6107603027) (lf 1062946276330930224) (lf 6107603027) (lf 6107603027)) (lf 2039929)) (node (node (lf 113811198713999) (lf 1135030264486920288) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458745999) (lf 738665109706276872) (lf 131404458745999) (lf 131404458745999)) (lf 68725718556701) (lf 3326217)) (node (node (lf 85232590957988797898440714) (lf 8412553052910864777244) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 990868890009960460) (lf 8120705081) (lf 8120705081)) (lf 134706081079461) (lf 3375433)) (node (node (lf 7010483411371519295630) (lf 135798813491208) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 869299194036617376) (lf 990876586591354906) (lf 869299194036617376) (lf 869299194036617376)) (lf 140203907735783) (lf 3539327))) (node (node (node (lf 13221568645) (lf 1026927929504596020) (lf 13221568645) (lf 13221568645)) (node (lf 11342766217) (lf 16577691740) (lf 11342766217) (lf 11342766217)) (node (lf 1540295949585891350) (lf 107760730013756) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 17114816747)) (node (node (lf 720655664502898824) (lf 711652313672171544) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 132503030800529) (lf 1071931485487333384) (lf 132503030800529) (lf 132503030800529)) (lf 9298167940976408625308) (lf 3293461)) (node (node (lf 1946378253) (lf 8486529180390187106332) (lf 1946378253) (lf 1946378253)) (node (lf 12819325083) (lf 6051225688587089690638) (lf 12819325083) (lf 12819325083)) (lf 16175128745) (lf 3473751)) (node (node (lf 123705863954577) (lf 98415820636174) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670172896167502018) (lf 738678305187987488) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 958563) (lf 16107724944))) (node (node (node (lf 9740061028098481635332) (lf 963877535526600768) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128655344124066) (lf 630578718649188360) (lf 128655344124066) (lf 128655344124066)) (node (lf 15101239449) (lf 8707854102468317904964) (lf 15101239449) (lf 15101239449)) (lf 139105000128732)) (node (node (lf 5704687645) (lf 1135012668878323776) (lf 5704687645) (lf 5704687645)) (node (lf 1482805) (lf 1062924287440945160) (lf 1482805) (lf 1482805)) (lf 70925010214945) (lf 3408169)) (node (node (lf 85837127663781805736280076) (lf 7084387492795500675124) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 8781442890692871716878) (lf 68723839311901) (lf 68723839311901)) (lf 1117024664285675688) (lf 3539301)) (node (node (lf 8265006124671490523280) (lf 12013797408) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 745483) (lf 120957017227296) (lf 745483) (lf 745483)) (lf 1728691) (lf 878294296783290396))) (node (node (node (lf 1155085) (lf 1144024269602144328) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002214) (lf 84671522357256) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 6241869851) (lf 70927023808609)) (node (node (lf 3825475609) (lf 9150296715071022415900) (lf 3825475609) (lf 3825475609)) (node (lf 1564851) (lf 87970325725196) (lf 1564851) (lf 1564851)) (lf 13134568224772871192612) (lf 3522871)) (node (node (lf 10551816850933027127318) (lf 1144046261780856928) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 17114341567) (lf 8781641049076476379150) (lf 17114341567) (lf 17114341567)) (lf 8389501029) (lf 3391859)) (node (node (lf 125906229436549) (lf 990890335318802468) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906611405) (lf 1071946878650122276) (lf 15906611405) (lf 15906611405)) (lf 16980549861) (lf 954870333990141982))))) (node (node (node (node (node (lf 548871) (lf 878300894658461736) (lf 548871) (lf 548871)) (node (lf 1026919682161262724) (lf 12013928496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436465167) (lf 882795695508586532) (lf 5436465167) (lf 5436465167)) (lf 16443416757)) (node (node (lf 112160656195725) (lf 131955624009812) (lf 112160656195725) (lf 112160656195725)) (node (lf 16040468655) (lf 693629117995892744) (lf 16040468655) (lf 16040468655)) (lf 14832853147) (lf 70926889394241)) (node (node (lf 10268893321) (lf 8412471988117571960860) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 7231862344203410636812) (lf 2023615) (lf 2023615)) (lf 15369789605) (lf 3522875)) (node (node (lf 88521357582479) (lf 806222407751811080) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325167) (lf 720660608143589402) (lf 17114325167) (lf 17114325167)) (lf 1135039063399416036) (lf 3424633))) (node (node (node (lf 73733) (lf 1008913530592428078) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 130849870561340) (lf 22542605918217) (lf 22542605918217)) (node (lf 1744981) (lf 120958090969136) (lf 1744981) (lf 1744981)) (lf 2039993)) (node (node (lf 927837191354310790) (lf 1135032463510175844) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416622121) (lf 8781388844198808289288) (lf 35737416622121) (lf 35737416622121)) (lf 12839492374438441811996) (lf 3293453)) (node (node (lf 120409073901723) (lf 9150449837458353291292) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 8707745985290935238668) (lf 12416622761) (lf 12416622761)) (lf 13208400242012121219110) (lf 3178833)) (node (node (lf 53330676293657) (lf 98415686418444) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115221553312) (lf 8707745992987516633114) (lf 106115221553312) (lf 106115221553312)) (lf 9372026984762366017710) (lf 107214061830190))) (node (node (node (lf 1006706695) (lf 878307492936286266) (lf 1006706695) (lf 1006706695)) (node (lf 12416524453) (lf 16577839214) (lf 12416524453) (lf 12416524453)) (node (lf 15101255893) (lf 1048636) (lf 15101255893) (lf 15101255893)) (lf 2072701)) (node (node (lf 1204243) (lf 1134992877669023772) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880016) (lf 120955406614536) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 17114521759) (lf 3195163)) (node (node (lf 51131384569883) (lf 9298275991627431346204) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026781) (lf 87970459942926) (lf 35738222026781) (lf 35738222026781)) (lf 16711983305) (lf 3195229)) (node (node (lf 106113677893777) (lf 98416625942554) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646665) (lf 8117360113933724549152) (lf 1646665) (lf 1646665)) (lf 2007267) (lf 878300893584719896))) (node (node (node (lf 92919001391241) (lf 1116999922857476160) (lf 92919001391241) (lf 92919001391241)) (node (lf 7315365937) (lf 8781280757807751200776) (lf 7315365937) (lf 7315365937)) (node (lf 15101141145) (lf 1048656) (lf 15101141145) (lf 15101141145)) (lf 70927023825007)) (node (node (lf 10182981059645553180676) (lf 131956697333860) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1098979476296319140) (lf 8781289767206029213708) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 15101304993) (lf 3359023)) (node (node (lf 87971467575436) (lf 9298185932829023305780) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362592303) (lf 107761669537806) (lf 4362592303) (lf 4362592303)) (lf 16040960235) (lf 3178861)) (node (node (lf 1368227) (lf 1071944680231256096) (lf 1368227) (lf 1368227)) (node (lf 1925325) (lf 1062937480238071840) (lf 1925325) (lf 1925325)) (lf 8121131093) (lf 954870333855924252)))) (node (node (node (node (lf 1204357) (lf 954870334661230632) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 98418102501424) (lf 3154452519) (lf 3154452519)) (node (lf 16040714383) (lf 130852890460196) (lf 16040714383) (lf 16040714383)) (lf 1040503)) (node (node (lf 9961448981879698046982) (lf 1026938375871692886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403519221903) (lf 87970057289736) (lf 131403519221903) (lf 131403519221903)) (lf 14698569883) (lf 3227907)) (node (node (lf 12416393353) (lf 6862999529118679597084) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 8707601870102859120652) (lf 1515577) (lf 1515577)) (lf 16443613413) (lf 3547567)) (node (node (lf 12819112095) (lf 98415417982984) (lf 12819112095) (lf 12819112095)) (node (lf 35738221944865) (lf 738675006653104154) (lf 35738221944865) (lf 35738221944865)) (lf 1135039063399366860) (lf 3539321))) (node (node (node (lf 2483134469) (lf 1116999921649516590) (lf 2483134469) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 135802840023108) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12544308438262509879364) (lf 990888681219424304) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8389615675)) (node (node (lf 88520417992841) (lf 1135033563021803622) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318524493969) (lf 792708306576998408) (lf 97318524493969) (lf 97318524493969)) (lf 139103053717709) (lf 3244303)) (node (node (lf 981886983818403986) (lf 8265096193911231774748) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526425) (lf 130851279847436) (lf 12953526425) (lf 12953526425)) (lf 16040911015) (lf 3293521)) (node (node (lf 10625756967207516225560) (lf 9396215820) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1859779) (lf 130852219371546) (lf 1859779) (lf 1859779)) (lf 9372022478413690945710) (lf 109964250185800))) (node (node (node (lf 10134560903) (lf 1026927929907249210) (lf 10134560903) (lf 10134560903)) (node (lf 11879653513) (lf 135804450734160) (lf 11879653513) (lf 11879653513)) (node (lf 15101255881) (lf 120959433146436) (lf 15101255881) (lf 15101255881)) (lf 70926889361469)) (node (node (lf 945853788618670227) (lf 1135002773273673774) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 483379) (lf 990866690986868744) (lf 483379) (lf 483379)) (lf 1144037465285836958) (lf 3490077)) (node (node (lf 33537319477261) (lf 1080962877890134056) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 738668408241160206) (lf 68723570860085) (lf 68723570860085)) (lf 16712081577) (lf 3318163)) (node (node (lf 123705863905425) (lf 16577151002) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490495625) (lf 990879885126238240) (lf 13490495625) (lf 13490495625)) (lf 2023651) (lf 1008913529116033048))) (node (node (node (lf 7379454313395251101828) (lf 963880284506996808) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315169293) (lf 78074452492296) (lf 7315169293) (lf 7315169293)) (node (lf 1008923978503880856) (lf 130857722298476) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114816751)) (node (node (lf 10671562903) (lf 138554572406908) (lf 10671562903) (lf 10671562903)) (node (lf 974887) (lf 7231817308207136849932) (lf 974887) (lf 974887)) (lf 8634112179769926238370) (lf 3473717)) (node (node (lf 120956816408716) (lf 1080987068756918336) (lf 120956816408716) (lf 120956816408716)) (node (lf 4228341791) (lf 120955809267726) (lf 4228341791) (lf 4228341791)) (lf 16040943843) (lf 3309933)) (node (node (lf 55528088969251) (lf 882795691481915428) (lf 55528088969251) (lf 55528088969251)) (node (lf 1794243) (lf 7231916400593078714404) (lf 1794243) (lf 1794243)) (lf 8389566517) (lf 131954482839580)))) (node (node (node (node (lf 1335431) (lf 1035935127954047016) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 491571) (lf 6912598055) (lf 6912598055)) (node (lf 184724396580942) (lf 1071946878650286116) (lf 184724396580942) (lf 184724396580942)) (lf 2089207)) (node (node (lf 96216999387271) (lf 1035951072684589152) (lf 96216999387271) (lf 96216999387271)) (node (lf 16040583343) (lf 8781370829800298774536) (lf 16040583343) (lf 16040583343)) (lf 51133398294557) (lf 3178761)) (node (node (lf 85231410240267290920763402) (lf 7084387479601361141788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 792710505600253964) (lf 8120639541) (lf 8120639541)) (lf 16443547813) (lf 3260741)) (node (node (lf 12819095707) (lf 12013600776) (lf 12819095707) (lf 12819095707)) (node (lf 96716463925156082222497824) (lf 8117360110635189665818) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 13503516619794991923246) (lf 3416479))) (node (node (node (lf 4630814725) (lf 900827139937992756) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 2023504) (lf 11342766245) (lf 11342766245)) (node (lf 16443482325) (lf 13153894460) (lf 16443482325) (lf 16443482325)) (lf 16980599019)) (node (node (lf 97316510998665) (lf 1135043458626453624) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849681) (lf 9127297032) (lf 132503030849681) (lf 132503030849681)) (lf 9298167940976811344028) (lf 3195157)) (node (node (lf 18143888236557) (lf 1080987066340999196) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 76974404534284) (lf 1531963) (lf 1531963)) (lf 15504023721) (lf 3539285)) (node (node (lf 106113677910173) (lf 1071955127001006092) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940559313576148996) (lf 738678303845810208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175177905) (lf 123158389719136))) (node (node (node (lf 747680011046158471) (lf 1144021520219095098) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 15704899746) (lf 5682227753418909384712) (lf 15704899746) (lf 15704899746)) (node (lf 16711868569) (lf 990899676335702084) (lf 16711868569) (lf 16711868569)) (lf 139104664527069)) (node (node (lf 3557007385) (lf 131953476108340) (lf 3557007385) (lf 3557007385)) (node (lf 1532083) (lf 8781641045777941495816) (lf 1532083) (lf 1532083)) (lf 70925010313297) (lf 3277089)) (node (node (lf 6241361933) (lf 1135039058768003112) (lf 6241361933) (lf 6241361933)) (node (lf 4362575925) (lf 738668412804562958) (lf 4362575925) (lf 4362575925)) (lf 1080990369708572840) (lf 3375461)) (node (node (lf 8265006124671624773784) (lf 738678307805233184) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 745551) (lf 882793493264105504) (lf 745551) (lf 745551)) (lf 2056371) (lf 1135014318682636312))) (node (node (node (lf 106507) (lf 131954818703432) (lf 106507) (lf 106507)) (node (lf 61026184060943) (lf 8781289765007005958152) (lf 61026184060943) (lf 61026184060943)) (node (lf 1117015867118911640) (lf 1071986461069115472) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023841401)) (node (node (lf 1253401) (lf 6862900447727854010392) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 6493974566855176880140) (lf 1515687) (lf 1515687)) (lf 59930162274341) (lf 3408183)) (node (node (lf 18144022454287) (lf 9371909869724328706120) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575611) (lf 990869989521752078) (lf 12953575611) (lf 12953575611)) (lf 2056427) (lf 3309935)) (node (node (lf 6778429477) (lf 16577232932) (lf 6778429477) (lf 6778429477)) (node (lf 14832738501) (lf 882795691481989156) (lf 14832738501) (lf 14832738501)) (lf 16712114405) (lf 878294296917508126)))) (node (node (node (node (lf 1597603) (lf 1144021519011135528) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 135804450734140) (lf 15503581351) (lf 15503581351)) (node (lf 14430150867) (lf 107763951239216) (lf 14430150867) (lf 14430150867)) (lf 1693423836756623476)) (node (node (lf 783713206245908614) (lf 1144037463741677664) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715618958) (lf 90169080578056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12839492374438441861204) (lf 3178765)) (node (node (lf 87421711769747) (lf 9150422815860589019164) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825541145) (lf 1062926485121630220) (lf 3825541145) (lf 3825541145)) (lf 130307497435301) (lf 3408201)) (node (node (lf 1318945) (lf 990890333439754248) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 1062934181703024666) (lf 106115624272048) (lf 106115624272048)) (lf 132507192058031) (lf 107212585435160))) (node (node (node (lf 11074117765) (lf 131954483036212) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222821) (lf 15839158380) (lf 101716705222821) (lf 101716705222821)) (node (lf 1540295949585891350) (lf 655420) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 17114816731)) (node (node (lf 792713258540826760) (lf 1134990678645768216) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132504104607889) (lf 107761266884616) (lf 132504104607889) (lf 132504104607889)) (lf 15101288663) (lf 3326229)) (node (node (lf 4093878299) (lf 1080989265364287516) (lf 4093878299) (lf 4093878299)) (node (lf 16845856923) (lf 693632411967373326) (lf 16845856923) (lf 16845856923)) (lf 16711999657) (lf 3490135)) (node (node (lf 123708011454623) (lf 135799215980558) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 8117306070738196004896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 811091) (lf 136352529252472))) (node (node (node (lf 9740205143286557491204) (lf 1008913531800387648) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094042149) (lf 76974940848136) (lf 4094042149) (lf 4094042149)) (node (lf 16711852233) (lf 1062957272789778500) (lf 16711852233) (lf 16711852233)) (lf 139105000063196)) (node (node (lf 10182836931263069306884) (lf 131954818285640) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 4094074917) (lf 5903597691702104670220) (lf 4094074917) (lf 4094074917)) (lf 1585337444088807456) (lf 3424553)) (node (node (lf 88521223397517) (lf 8265006135112823734324) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094074909) (lf 882783596854083598) (lf 4094074909) (lf 4094074909)) (lf 1925227) (lf 3359079)) (node (node (lf 1335331) (lf 10738393120) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063621130) (lf 129753110380576) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 9224480056518695862450) (lf 878300893853155356))) (node (node (node (lf 1206980094170578948) (lf 963886881576763476) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 91277957943850287122137102) (lf 693629114774667272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12765696388745191374874) (lf 70927023808577)) (node (node (lf 3825410057) (lf 6641584557038233780252) (lf 3825410057) (lf 3825410057)) (node (lf 1466535) (lf 720652911562194956) (lf 1466535) (lf 1466535)) (lf 13134604253569890156580) (lf 3359035)) (node (node (lf 10551816850933027094542) (lf 1135039062794535012) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819325103) (lf 1062927585975828494) (lf 12819325103) (lf 12819325103)) (lf 1639378441399517284) (lf 3473779)) (node (node (lf 810740302977712260) (lf 1071955128611618852) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14832738445) (lf 107763145932836) (lf 14832738445) (lf 14832738445)) (lf 16980549845) (lf 1008913529518686238))))))
set_option maxRecDepth 524288 in
private def p25783 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x379e1ff81651bcb00e4041469d8e121a726f1c1610cc501d6085824f00e701cc00680749bc30eac1fb843500860efa64ac573050e095a123c2f10b82325437b4209848e0c32100c209002208026efc0550536028a6eec4830bbd376e1e9806c97cb094418646fd85e21c3c37e46c78f261b1a5c3cbe5028e054c5c34be597ca04e45d94d8f8aea363a66dc30d00aa0a44053474799b61d1a276c55d0ab613b42984dd98bea196a685c3ab07ee0f4401e8d0a9b9b12340ca8dcc97072e0c57c8aed02762c725c1cb83026e05445ce4b83979e05145c146a18f261a8250fca1d143e0c326ebc3950c9623726eac3ad07e9374e1d58043078130f661c864b1879374607d805e9b9f0974642c2d719091dd642f886b0cfa219a3a5c74b0eea1c5a6e6c12b1b9700540504af5852a0c321a0c2d707020d02575caeb029e04e40a98af497130a646414aeb9712056c0a38aea97132c040a18b889b93194446e4dc787ae193c6e2c4db0945370e32789289b830b5c1a04dbf8dae06a26dec5770bbd36ee0f1825a9b7315cc12c4db782aa056459941d983b207546dac32f073d107e20f85de8efb1df42e04db3802a04c26d8c01704051b463aa86d09b5f35cc3944dad82d6020a35bc3ab07ee35ba032c7930d6d018e032800100c536ae0728da98f021ae26d3c02d006a2c82362c6c50f221c4239dc7890e7536961d7857507e9368e2bb85750bbd368602680a90145367e14c8d709b3b013401c80a900dd366e0d88d998e621b6638486d89b2f15c42b785de9b2b0cdc12e4d79875600f41e783c09a1b34346bc8c3e9b2706146aa4d799a1a35e26c8c48d0259363e0f4825c9b1b19cc2674d8b8c7609726c4c03f0111361e1d785de9b0b078c12a4d8182be36040414d83865a0e7a6c0c3e5025535fe1f9825c9afb00fc6bdc1e303fd35e61338c629aef12340984d6784ce099459646a98e121aa2686c407080a359a1ecc3d907ae34326bac43509691b5e3ba86d69ae71e4c3a34d718ae616aa6a9c0ab1aa600340504d6f8ae60fd26b6c481099d35ae05280a7009a03126b3cd6716e235a61338b609acf359c6218c4504c635945fc4d6784be099c6068c6f1acb0a646b1c5731981358602680a90141357e0a984a29ab70eac1fd80411ab5357607687389ab714641e04d59809a02bc0504d578ae609726aac48d0255354e1ff80ab1aa305940414d4f8c36185c2694d4d8c36185c2644d4b87ce0a440f382569a93066c1c380a69a8f0a3c05143bb879a189c23b83bb0aa535163268c369a8700940304d09826e34ac0648d088d971dd43654d4183c6097269fc03d00e134f60f182029a770f8c69cc2db05b2008269bc299014534d626b8c548dd71d3c3754d33831a132a698c7310e9a104c1eb84a09a0f00c46834d2f801e34b62008088994b0ff46524d2b80ee00b40a4807e9a53061c0c5830c8a4f08442934d2789b210623b7c74f0edd34961fd808889a3010c1e144cd89a20fac2664d2387da0fcc2654d218c76196a68fc03d079e0f0a68ec2d506520b9268dc05f0d571aac3c8869695ef2bdc0a28bc69a33138c25c47258e4a0f7a68bc7130e51345635487090e6133be1be839e8d371e0434d479999de1e623b4c7930ed12e5e0a88b9686770b3c08a833a9a270b3c19d4d118f361e62687c1c70745343606481188e271e4c3894d0b886a0efa684c11919121a7a683c07f076a341635487090e35340e30885268dff1e6c37f4d01860a044267fc5030bbd33f6076843c99f7042c0364cf98216075a67bc4310bbd3376306831719b933862fe8ce08e7318342f3843d0c4633bc39c4cf5845a324e1788c930db533ce30082e68de7056457a46938d261bca399c7970e6533c616a83250c020b9237ac2f10c461bd4677c79b0f05339e190860d19cd1b863bc86e08f0f1e243c34ced86ae337a675c5fd0cb90ba616a82e899d318d432d4ce78462188c672c6e10ef21e2a671c2d5064a0b92670c5830cb5337e190860d059a17a40f88cdd8c460b84376878499b71e4c36a4cd98c0219723bdc37d07491b0e3c486c28ec71de43b146958d2a1dec2e046ed8f2e1bb266bc6950dea0bc236fc7890dbd1d7e3cd875e8d830bc464986c099ab175c1864cd38a5e0c32385c70b072d33461e9810b00e1333e16b86170c82177a173c2d505cd0db61b68ccd8c5e0ce6167833899970f4c0384cc983e608b2663c79b0e71331631a8674998715b4660c1e304ad32f665e80e0997f07841114cbd8e2e1aee3ba86ba8cc7121c09542e385aa0b8a32fc6630b8a197a1d3c5ff0cc10e8e1d382f5074532ee02080829973100465bc03f010932d63b587158f021c52659c303073d1106309844099030104640427f84fe0bc437487890df132c602083fb010932be14385a8995b0c941d04cab8d4a32a63ba874a994f0ea427b8037076d32962b683f49947159c1fa4ca18912177a64fc2770125327624683f4812701e40494c9b850a028a64cc0170022093c0374c97865e0e9264ac7970ef9324e3cd86f4992303ec0d54c8f849201ba646c69f19171e44355410382060c32644c7910d89321e1b282cf068a0ce221ec41b087932161c186410681320e20780a699030fec1e04c7f8c2e168c63ec21f0a6131ee18882cd03ee0d5c1704c79849a08ec186452789d2149a30fc60d0c3d) (q (ReplayFast.packedGroup 6 0x3bfe32584db094d3bf618b86209bb702a402680391bb53bee38b871b0d761a7477cc0e1000a017a1c1c641070619d277bc38b059138f601a8e3c8a3705cc0d545098a12146c2ef4d8d815a363277ac33f04b13bce2bb83f487b3011c1ec4ef1804e011c6e886990d2e1b1c64583d89ddf05dc6cf4eed8a320812775c04107f63ba605b80849dcf01041fd8435079a0efa772c4e109653b8e1fe85889dc3066c6b540b1809a02c25f2c23d17c93b7e087810706193b76087810715e93b6e2408ca49db30ecc4304ed7814e2bd61488af49dab06640cd830c816302c464d4ed38d321a846e341f983f20082768c51909a13b3e2b085969d5f05247574ecd80a601541864eaf9d5e01fa765c06d1d9601c271ac47d02ee38d408c4ecb849e0302764c01704093b1e66b86db04613b1619e833f0ce93b0e2d585330b5d3b0628883bc87b305dc1ec80909d7f03240704ebd8b6e162275dc443084932360488c8d00fd3ae62b0857e9d6f159c64e4eb5808e017a74cce9900fd3ace3508d2a9d6315cc64e4eaf8d461a6c6e84ead84ae096c10c837f053d3aae2888c809d5300e405a80829d4f10046c44ea588023a8e05c80869a0b341470f4ea18d761a92364cda90d913a7e0f484ee9d3b0a0412b4e9b8c760d026efc379073d3566057840f1bbe34a46ac4d37881e34da0eac4e703a93a6668283b69d2f15ac74ac5690bbd3a4e0ff82030a3a0b92748c647093d3a3e6ba85df0ad60fd2746c29904b93a2e1d583f907e93a262fa865c9d0f124419f812e9cdb0ea47364e858c761972741c22500c1374e1fc8dd28d573424355805c9d03006c1014dd38a3e374a73fc55d0402195c73ec32b05c939ee24284871b8139e613a8e778ada095a737c3fd0a3a142c737448f891e177a0c3c0b31a0e0a3c6ef818b030e34a463c839b059139d614c8cc29ce70ff42c28dd58cae19546ba8dd50bbd39c61fe850f0a0639be6ba84b9096a195467b4e6d82ae10b43be4e6b880200e405a80849cd310b40704e67849e16dc1624e4b83c609247254e6587f2144470c4e3f8ada38fa67fc50f19fd170627d87430b81398e1f083ed0b11398605080530619397e2b385b30b1139766e0863b1cb716dc2c54d098812342272cc5670b62162272bc40d099d39561428cc29ca70c9c1724109886610e42ef41038212040a728c6a900fd393e1e38cfa9c9b07cc1db4e4b8076392628982029c8f16dc28985889c8b09d46614e4386fe3702720c5ff0cb938fe1fc85b70a22162271ec42d076938be7178e3b8192050408c4e398c860d0271bcc8b012138d636586b1012138ce301843a9c6302e464a8011010138be3628e1e9c5b0f041df84330c0614142ef4c9d88163272715c40b07e938a613a80929c4f0f3c1df4d9583be3652708ce11076d389608580729c4700fc0404e21817232c265dc3fb197534260238c9e8ec3079468447238e461d823cec4e509951c1e383879c8a43004412b450d8a1a14842ef4e1f885a0ee270ec52d199d386e21384a09bfb11f408ec0c9023937ae1e880729b9b0e646fe4dc7804a01fa6cfc0470121363614780a49a13141c29684ee9a0f02cc147840f014933f6023809299bb0fb412b42238a5e088a3cdc24900e11e5e00280908f27158413b85988f23138c240840b099d1e2611c824b06191e060c6840d1ab11dfe0128dea8efb01dc683477980f634223b9c5e919b91d6e0a98dc68eb3102c6c647558c2633f2293c6110a4d14a630885288a57184429545258c2214921dac3a907690ee61d483b8876f0ea41db443d8c2610f2310c60d0c41188e3068622887f184c21f466d8c1e19b2335c60f0cd5045e03d8116823b01ec08e411b80f6046a08cc07b0231025603c809485c30b34170408f80f2023a048c079012101fe03b807e8e1f103c6cf4709881a3732383c70f0e0d1b8e38786e28def1e2437b46918e121a42366c7090d991afe38486be8d671c2435943df8f260f7a005c79300151cfe3aa873e8e6b1d5439a46cf8eaa1b3a3a1c7790eb51c8e3cb877c8e431e5c3ac47018f2e1c02372c7970dc911fe3cd847e8dcf1e6c373468f8f021a3a37cc7910df11a2e3c8868a8df71e443b945c18efe170223fc74308fd0f7e39183de8df31c841ef42f18df60bc237bc6f905e11a3637b82f080171a3400546918d22002a347c68f00151a2e345800a9c3300f41e04d1f8756347a662c617198913461d584d08ceb185c33a4425875a10921dfc3ab077d033e16d80ce85cb0b541724c7d8c3231f2298c6190a6131ee2f98c7a89df0ebc27743bd87560ef21e2c3ab07890f0e1d583c287830eac1e04ddf881e377a640c3ab1901385e05982850306029470ac3ed1981384e21384b49c231c4c34c4dff875237fa707c6010cb537fe6ff83b49c1b07fc3028ce29c1713c4704c2430405377627387769aeb12146ee477787ee35d235cc7810d7203823a7c74f0eed381e28285150bbd38161d584350789380e14281e304aa33041f6857706820292700c40d014134ce206848109c634ca6a3c40f1a8d37fe06c805e9bfb0e6c6f84dfb817601d61e980749bf318ec12d4df1809e37c26fbc399051a0b226fac0b91be70ffc0b280869bcf02d46f34df180a20c326f7c0b91aa30ffc6a84ded8ac216626f5cd4300be0c7c67a4de985e21be43c486e904f9) (ReplayFast.packedGroup 6 0xfd46c3c3ad1b0d3be61eb84128d7f13641e4802b085a03ec0a68d310d3a1afc77c5023879a356a75fc1351d7d32be2b985b5195d408672083bc9f63121c0b08ddc9c7314447f0470787fe3ec2093c1271c7119ae2038f328c6706e47de45ad86e218cc19c87070cd5169e2d683ed0b4d407e0ab81551571407622284ca97070a1c6b14aeb95d62e0a80dc6071a3918862f283210c411e566638794a033016c1185017841e08b280ac32519e519b612082028c5718ac3364e379c6e371a047c13b011d404e37682e0a02318cc3364ed3804a011c7698060a01f13c474c500d86f60e82195c32b0bf60b9a805c7b7004136060c1815f1b02020c00a83e10141402610f829e9ec30a647b04c3b82ee04dc04a86ad0d421b1c03f8003022d2c9e61d8265164d401e0b18088a00b101c801c4d71fe13efe26d83951f7d400626c84169fff0fc42d74c91829a32427fec33304a50c2618482529aa710340c68d529ff70ca41714fd581f63f527fcc5730b5d389605d8e249fef0f9c12d4f319b5e128a0bdc3f100410126024817b01213ace75987289b6300346d846d5807634f208dc407008e10547988060823311f40bb811a811f05dc0d686d50da61b1c6458095011e0f5c00281188303032c0c0812a9feb0c9c1714ff3846a07840ff451d8a3a142c2ef4ff19ede3da27f7c405082338f468b84108dfb0b3c1b786fc9fdb08447f5c4e90a513fa620284168acb15842b285c09e2b159c1fe8e1699bb144c2008e588a4302b41428521010a00340088cdd0145148614283e107ce148478a4fe7880239762b680850022095c12d82831cb93f9623e813b0231389e01c83fb1c4d3df601583c907693c166d08f051ef93f8e01883b49fc30f3421a895c9a87011c7b681f31a853f7e1fe83f30b0212ea7eec6470afd384e0998e129fb71c647ecc76f0afd3f5e28985869ca3128c728874c9fab08a40314fd387f60efa7e8c067066604427e7c19502611b96023840700be1a6c3724fcd8f1e188a6ffc407008e37fc20a4fcb808e3aba7e4c2b91b053f1e02083c49e87011c2038f4300bd3f1612182009f8708b467286229f830afc1d14fbf81f606c2123c4e9048d3ef619783a09f770abc12a4fb98d361cac20c4fb78792104a764c00d1d913ed620284149a030cbc68083a092470e3c4914f5b89ce3d6a7d9c40708253ec6240816309693ebe2408f5a9f5b055403f495d87ee0ef21afc60d064603a437b435b8a1a010c1e2435186b60d7c1a8895c9f3f3e7c5874fab986e099c60f4fa9805638447d3c3c90056017a7d2c40701253e8e2038d1b808e346c0494fa19376011c4c5429785260a5c1864e9f8a0a14b474f4f9f84d22c7a7cec72908293c2e317836f1e161e0a238c61b0c2a11c274cc0311d31307616c81e91ae92fee0f1803b04092fd630c86170b5d2fb6138826f17d92c7e58f8c1d04d62fd258fc26504c22fea587cf93163e097c5874381870a0e046ab4d11886e35d23a8cd110ea13e6e20384149f33345c20a4f97806a0ed27cac415006a3d9a7c9c269160b098c1338b049dfb17a477e4f91880e2d627c7c3f307d63e3630c86170b4925fe023806092db011c36e496592fe25b41a789649f1737c403840f5801e003407a4f898ac2101437c4e37808e38dc34f4f8782e6132a7c2c039016a01b27c1c1571ed232ae65584a08dcf1ca43898e3c897b09f437386da896f12dc1f284bc9de304d47784f6b8d42322c7b5807e9f030f9c12e4f7f80623d127bec06d00de086476f4f7b9952129a774c0391dd13de66fe80e5069e129271dc47d1c753dde2b6825a9eeb1d2c2524f738d9a1d327b8c3b50e9612827b7cd15082d3db6012804719fa02446a1805f06e603a4151820f0efd3dae00080909ed300b40ab807e9ecf345c1da4f65828a3d8e018807e87b303ec09a80c901c21ad46458c8907b13ba62008ee89ec3103c6d0458f8a82080a2c3c58707ce163a7afc05b19cd18e607481a5020118de31b863907e93d761d583f707e93d6e1ff816509693d6631a86589eaf17a43114f5586ee37027a9c1cb074138ae1c385a119890d0609083408dcb1cac20a46dd880e1054359809284e708b413986e50db9385e2408e2a9c13010c0f185191c11380e70b8e029ea3078c1f98487090a330412d82831b813d2e0a88f2f1e65104626b84109a47348c26483890ce91bbe37086ee89f708b47a584fa9e9f02cc0c681da830f16d40c34f2b89023caa7a6c161090e12d27a5c7210db93d261f984b49bff00ac394872b0d421c4c34d8dff00fd37460138dd09e8f00947a2c15100fd3d0e79884129e8305947524f3f821a04141864f3d8c2a155274ac58f0b1218dc74a4f3b8a22396279cc40d031a028279bc0430a320f12359c6b30e613cd60bb80909e6713642094f318d3a1cc2757c0251d5d3cbe68a807e9e5b36bc2534f2b881a132a794c47d07bd341e0c68d069caf063472b4f27802a01c2792c0b71c453c8e2b385aa9d1b15cc7464f2189e23c7e323858c9e3b18ec6e04f1b8a220f346404f198802021278ac0ad1e293c5e0cc80a09e2b0a1404280a307ce3c4e00b82569de7122c7794f11891612242844f0f89160fd2786c03709ee0ee2785c6ff06713c261e980729ccb0f447324f07881a3c160cd8d609e0709dc04a4f0180723ba264fc409193d))) (q (q (ReplayFast.packedGroup 6 0x188a067c107023e26d45298a13019e098c4fd40cf807202a42e8830b019d047e08382e7073a282c520810f0ba20c2c08f876d080a098c500476d882a1ca43898ca704ce27b208fc0390152033e02681e31c4602141f083e31ac2008408f80ce873b26c4083410f881e185c30c82991ff1041e3b68107162e00e4507804d081a3c1c6d082911a762662083c76d05ce29440838b89081a0f4c01c804d07623c142e585db1a72332c4fc41078eda041c585826314a1041e3b682e7009a1e6c083810f07a6248c0ca839c924710344d98ed6873b2bfc5798135021e066c61f8167073a248a3cdc03b07a61e6a528c76d166a294446a4d9d88fa3e225c4cddb1b3a01340548039021e041c14a8b889b3b38546d04b8985222e2418640cb8196008269dc0a9081a3c1c78b8be4835f0e5426e81ae9997148c27b8872971334ec04248df885a41b246ac40d17111db6173876d01520f4c46a840f0b72237a5c4c3d31e09235601c80a9009a3c143d78d388edb1db45964245809a2e2211ac245046a0c323b6cb15160a0b9c3b6829911a926661e990388edb0b9c3b688d5965e3ed40f187290e26092401d83b11b4e0edc27882028edb01342078c830146092401d89ad009a426c66542e78eda0b9c51b83c913310b9e3b683c70b9e170c17d83b1136229040548d9d0492148c4fb82e709ee235416f8a1a8edb1db461290a3a146318a734c13b005603ec0648e68a147099c61f4dcb881a06546e581309ad70ecc252476d8eda35aa850c41709ba2b326b5c3c91ad53b7623e90a08edb428c1e3909721461db438b86bb165a2c5476e8af1160a0ec457e804d078e00ec124807101ee369c09a80c901be0b746bd476d8eda28d4851c3c70792265c2ed85cb076201344d68a3f015200e46ce8d39049227d4291909389ee1ee23b6d0930eda2ca46318c25158a2f6c8518c6101f610b40a68c3f071e194485384db18cd429e0d88747094d428e851834104c63022851c4e10e0e428c2138f0d181142961048e80a1470ffc0b18d88a14304ec250500787fe401a84fc29d0336320a84ec1e70445426e124804d0336026465f8edea13308f4297855aa12f1034782509387921db46b5cac91ad62ab2795c263153d0d0624083ff09c2103401f81e31b1202141a08f2b099e40742218c85019e36ec1f88255012e00821a0c1e30132330412a857706813b867c48726841308dc1044d6b8792352e1338ab68edb10341e38f05165a2c5476e9093165e1db45824bfba11e3fa23b6c3c7081a3c145788b1507622bf4026803b049201c407b810f020e3b8457a8da7026a0c0c6b5817317f60ee470f8427165613842408d4b0eda1b5c0d49095871e2c6a6a5c5610afe191c6a584b297f72bc409a8b1509e20ecc5fd8b1b02ce0e7480d838f1249424e1e3840d1e0a2c545968b05078e1034782804d00760924038810f020e0a6465f8ee0a123105c847c4dd16613b761e3840d1e0a2c5459681951ad62c1402683c70076092476e8070a11b058c24384ba997f14bc65f4701885a1282346c7010d19422e243812c9dc30c3457a8ee09e0b013405480391e09344625c8d11096d0b1e26d8393035907f614580a506f60b1a0fcc1fd03f142261008cf105953a060078e809d0701147418db09e2f014c78b508788fa05142514db3832a36cc6414fdf87fa161c7ef858ca10b055c0aa8bce831702cc145818b013d420e2028acaa1030e6c12682caa0ff2a6426b8a92a0fb15b42c4507b880a2f82747c3fd1d1d41561f09054a0f30b7483bc0fb1ba2001406f50758b6e3f5a839c56d050a0962209c4a3094e0f5c1d98412a0e30b6c16b812ea0df078c50b44918c0a3472247c491091d390e2738e70942f096c721825693e727cc5028265142d41b61da8d179a2e1062835c3e507e616327b7cf6f00fd41a6206818d0149419e009801f03fd419620680a6a0c70f841f6858c9cc318141734d299a523982079c61b01e60c3279ec6191e794186192900ca0bf052474c45378a6e0b0a37dc6fb0e4d417632385869eff3dfc68acd15200138b61e68e2c9c6b04ec71a4e2f806a38ba7d4c3c91f51410e0139042823304ec08c4fad806a3eb282dc5e50c450f6601383d8a0b309a45f64e038166380a7a9c3251ea5387e01a8e1e8ee70b343b9463386f618ca7f9c03b1fe536060558d80a0230dc48084e9f8aea3a7a7abc3171ead3aee2448eba9b1b103c6c64dfd828237f26a4c40d1a91415e2b68dba9fa701047e94fc787f63f1a3b0c6011a3915be2b78760a0ab0fb42c54dab9b561052829c29f05ee08dc828c2e5040136ae68b83b694730ff412785b70076144c72f820303c207941e9903a93e728e41fe8a170ada391c13589f2947336ac51c504f86f20a7a826c4f11d79412e12480728cdb00ec3364dab80620b4c1668f69085a36aa682c0311a0a3da27f1c4d7082d36ae0ab8dab0d45384e7f18e131ec541261d4877ca08f101c1d4807905a60b4402383c9005610543488730a08b10b47864d2580823492821c2d3059a410607d80dea07f1b9c7994ee589023b9281ec74d0d523da281dc5310aad40e676f807099f701340578cfaa06f1ca47cd503582d632ea819c01f04ad40c601c80b7010140be09583eb014140b67cc8ca6a0573e6471e4ee38ada3b8a814c5fb1cf9409e2b68e46a04b) (ReplayFast.packedGroup 6 0x1a6c6e38d9f03423ad24eac40713aa275c7094cad92da01f420c80bd0832383c12182c1168e078c12a837720be13c4656820092db25b47e5cac516da3f2c7fcc41917b525b620c896d14de3e6c39486a11a562a3a4b6c27512da3fe46ed828716e53fe64b68419168d3f0e1f6825c9e9f3fe4633439b85ae0b6412e428b816641a414584e5031a2acc79c8055081a0e6a694c3211f850e6e79f8d2907363d3a717ce2f0e9e1cbc7da4419a0a21062845c4f1076e32d665a8eb8a0a302cc14290689ff30f245664f518c4e18948284ee18e2e1aec0734e878a46156220cc271187e10641e482711bf62ada6f6cf3f03b91b5612086d493d7135c69944978c2e169a20cc26f092e10645a849e99dc23ed220ccd430486125c13884190176311c5c18dec892f106413780bb092e2a746ff840704e227ac4f48e139f361c9c3958c8b0d363db26ffc26f18112a76138826f1539125e20c8d431bfe101c1218271017615e4018807707523e6c39486a10e2601fc1db83b509e215ec2138e8107be125c0998ab9027a139c53d84b71d0e40e432d4d4384e230fa4c8c0311c25263638987270e560edc645869b1a8514a634c86ad1ed9106620c85291bf609c41378c3f131a2a72294c271188e10646fd85291321384e68d8cfd0d5a1a84389807f01b20ed24c8c9910b6a09c461f898d157a3fbc55c452989ce26442da8271187e26347cd85290e5209d47a886a10e2633041f38e129323090c1388c3f131a264220cc4191c1f09bc1388b4e883309c420c85b5187e09c41218dfb188e37b62bc803114da2d947da8fef0e522d8c350871309ce371c1db83b5026604f42788427167e3a0410084b71d0e383a20cc2710486420416582c5137e26f461f839904ea0a1c1408b65061a106433284e5088a06242664a2789e234f24c6c0311ff226324c8c271058a09d45c18528931b101c138826f006225b413a82c50b6a3e6c82387290e5e1c9c39587130e9e322c34d83b71eda15ec2ca8a268eff1024023869f0d46322c34d809101261dfc02f448f891e04c2294c407006201dc1d48991131a2af42b084150dba1ca4397804b0e260f7c3a783b5076e10747178ded09ea13cc29487238c621c8a7b3cf67082940e628b8601040140be4b6827505863fe6112811a88333ed420284188eff03a41b982790efd3e7635087131c2533de21b8cf69f2f05446e2c64b1b89165630786110b2936f62168ad69b1f09746c78dbc9efb12346d94f7b844a3cae16e82009e2f0f4c6474f1382c2422a783c57305323c4c6d340d381a6017a782c6250bbd03d622280f49df717f42914ecf84d22b22717c4051d9d033e0678e2f185209c460d4e2f819e09a47174ed789ba31b2741c57704ad38be067826518853856192830c9bb73acc7da4c8f8076323a5e3c62708e9047e7c78d4e819f033c5e3811e9b0311f47174d619ac236026d3c40d031a029a08fc11f16513686313855a8b4716842d185549b3b34347b98e3a9a6734cc71e4d61801a003c055818302be40ba69dc4f10aa934ce38b8ca91a1b11f421681410941047e067811f178f02ac5e3800d1e712f1e055808507c236040c684e51e72005c04283e507ce133c12d8641142d2ace30d861709991bee055829920d1047e067811f07921bea558cbe5020601ca37dc78114bd106637d8dec823f047c58a434189ae106208fc11f16560d0439484191557135c59845658ca2051c25143418e2638f4595411f823e033c59683411a1a098c584802b082a1cac34d87290e260edc2788e8286832c1468684150e5e1d3c1a085649537189c186456589ce10340c68481014e133c13a86651bda2cba1a0c02b082a1ca438983b709e2103c273818d1a6612046a780a7088a133c3ac829b0b4616844d683408ac7158c2b2411f823e297a545c1831bc51d8e30282e4873b406c1728601096d0b9e30a8474823f1e04067c2e7019e047c3b190a318620e745f98a0184da30fa1ced0a3178a2b141ce8c2f005603ec71e842d029a3bea3b1c11f16510d0618682090c4e155208fc0cf05ce047c3b18d9d0682101461543418ec628041a08d6108290d063b18a011b3a0d04545902b178d2a2e69d8a8a868310542708a8b0e521c4c1a08f7c95172a2c55984051b4e2ac47ce8aab1b422a6a555c26d1555369e202903e9b431c4c27083411f2d367650087631aca2f0c61684dd083235863948713194e2fc269dc6bf184d349e7bd87169997110c2ef4a018ec630a21a0c42706811d8e3b18a0104ce2f32500cbdf0ec71d8c50082631713099c5fc476394021d8c665872b0d3603ec5c44ccb9a1a10525c4c06304523032500c7631aca0e745008fb51a4e31aa587c3e7198129460f284ee940300ac3948713076e13c4395869b0e0f03ec491806286831c1c1a047638ec62802509c7150e563ed2507c07b1b39280654a826715191d8e3b18f2b15911d8e3b18d651402420c20a4a018e521c4c1ce8a01080a38f456b4a01873a40fc1338ab893db13c43b64923844a1db601f8d3c8ec7359456d8fb50e521c4c71e8ad5073b0ffc6c481630681034e069868a823f2c5408f8b0e835f1d8c3c5411f95fa1034173811f1aca2cbc7da872b0d360e7406780c5014205cc1738d65023e2cbc7da87310db203ec0d78b30873b01146e8411f819e297a083c75f0f06)) (q (ReplayFast.packedGroup 6 0xe82470c3c9176d1a460a989d48583158405882c111c210143488a5f1a562aec35386a1158e1dbc3948fb5078e2572348c8e105822e7c6248b2b0d22053407d840520021cc436c81b116620e4c58d4c49881a2e7c07d89ad136210141d585610b220fdc24084351dca3d743238637166233544c6835b0e521cac58487690d3625742bf83c703e6018a5cfc4050ac234ac55d86a70d421dbc3948415131a0f1c636895d87ee10d47728b9f12b927ce278857e91c302c45628b2905820f3469586a31b521a9c3b78149004e03ec4708c6118ce27cc278826f18923022470c1ef1bfd0b0670982c1080a02c452f8d2b0d421ca485042c19c2610141608b211a561a84394898d18a90b0620280b1079200ac1608797082a2c243948713076e13c4470814b1635238620284150e561a6c394806511c1384e61f82711651383650787269b8b089477b4d5784863f2a691c4271fa508fe066823e873b0ca41ce4d1b899e111c2694cfb832a029a66ac3ed09c2110c6914c4b8486144c2db8e7f20e9312612180430786109c79580e697a3033475d4bcf8e5a40020f7c5191fc1034e0f780d2973f13c47ee4b9d8ada3a2a5a2c00f1d752cfe2068eda957713647f84a2387f20f347604a2182e64192509c47d027637124f9c64b1d712766190822c93ab194425349bf807a0f3c67d49bd8a422cba4c9c3ab007a34e24c6c4dd082d260e2ea865a92db00cc0a582df01bd1e5e5098ca68efb0a1473b469980763f2a348cafd09b22caa305cffb00e514a609e8b9c80ef00c4350871300fe0edc1da813300ed13ae0088e768863185430c85c30b9e3a1a212c5cd19a90bbe120803b03c6383436a42738506083211fc431084908ce24881fe841b08fc119830c81ab05dc3cb8fe481a30edc1da807789e2109c7ef400b80ee002c06a80d1041a39b463089d51c9639b45df826b179d083606880d500ee002c1fe85b7041a093c2db803107a63fe477184f1076e3a6438a81330292055439589d91f66135473840d581aa07b67368b6e81ab002c81b84f101a209cc74c40d19bf601de00581ed0b6e2edc1508e6d01a230fc0aa8e9900ee13c47718ace81a339b400581ed176e01f415080d5017a0bb406882ef157209ac55142ef808e01dc757908481a3034470981491aad0356736800b0b6e0bbc06a901f15723a6413584f11546161c121905720723a1206ac9f3176e0a8406a807780620ea403b40d5880e39b45db82a1026604f40aa8b9d01aa3ed46258c95091a061400d812a85df002c17783fd0b6e384c83e813302aa263c4c98e4285df002c068c3fd080e16dc4f98bb700620a84709907d0266055427880d5076e3ecc06884d50c16260c73842ed8b6e090c289908920e907b62db8e6d03da2ddc1fe820d841a30fa0f6ce6d0b6e07b41768a7316962d8c4b6826b16a90bb613984eb1d3109ce0a48155168907b673681ed16c609ac7d68b550d422e0c3948eb2841b055480741ed87fa16dc807813d02aa2cfc4df89bd07fa16dc2b6907d0b16140c28786550bbe033407fc1851bc5035601887290e560354389869b05da0bbc1db897f03e609ca06ac031131a1ca2005cbb718c6426c0058bb71bb634ac7d68bd0801737ec5db800b2136035454a8d2b0d421ca482f8ad081ab002c84d8bb700620ea41508077008e3abc0aa8bd08017426c5db800b01aa2edc01883a9054201dc5db8e6d02aa312206ace6d15a9002e5db803107520a840058ad1187e055403bce9900ee1df2005cbb700620ea4150800b1d321df4564807780fe1a8c34d869f0be201dc0238ed31d6a034c0f980fe80172edc00581551575002e2038bb7006204f40aa8b9f1442288c24384e701a2002c1da40d1808e00c41d480770e361c4c34e85291d6a25fc0f680d10d21002e023813300620ea403b842701b2035425a8eb51a360f9c34c82750016077c12b40ff81fe083284dcbb716e137e66fc8a1689d713c4771420d841a13ac27d50798c9e129a83bc4f120f9403e807907ca0d305dc7f24d179a2e0eda82ed05d0825417e7d984dd15b940de2db8ee29d673ed45be4d438b6e398a5e9cc8b19f92ede6a18271176e0b0420c8b830daa13c401883b70e2a1cac7da8e9902922f4a70ac37d0b550a261448eb2976f0b04058841904e230fc1378271176e38547074ff98c3218542ad4fcb85aa0b640ff4f7b881a065405040b1881a02c27b6c7150e563e6a759c28d061938560a48e13806201fc6edc6a1206d35c62da82870589355e0aa8a8c997f31e41624cad85aa3852544c2871aad238607d88e093cf0a1c6b8496d8062052407d8d2b1d321a8c278869b1b5223860318f7b20ed233664a801719050b061608ac504de0b0446682431811233616088cd1bfe233e01881491d3201fc27886a304021a6c6d49078919b0b047fc405580aa32fa160c2c104e215ec4668ddb1aca3112466c27108322f322bdc27104de2fe2160cfcb12da01f420c80bd0af632b41378419054200c44f38243058a0b047cd87290e260edc27884f50afa080467888cf11c223342a6820f19ce23ca4f3ca8913ab3acc7cd457b995a101c137896d00fa106405e803113aa090c16285b51f36411c394872f0e4e1cac4eb87130e9e322c34d83b71eda15ec2ca89e693ab09bc20c80471d5e27524ebc4070e521c9c39586a11916) (ReplayFast.packedGroup 6 0xf4c7c349d7804a275a7c3cbe520e1381602083ff1c093cce03c8c8b0df2024423c8f869e5b004464a48f5880e05dc0488c8b0e4e23d2712c039015202126dcc2871b7137362168f829947086414f47898c0e081a125c40f194508e626c8f2d1e6503ce0858e25049608e46e6818f031203cc17387889b9b389408580bb1566076c6e6839900da03d43c44f4987ce3d22855c56d04b142a63218a16a14717142e98522a04b0c0c17a82528cd7101c6a3866a8b0319542c08657204942762b3840b1d153e262b98bce9d1f3e24747509b808215c41fd840b1e1d424e6cb8bcea1131ca47da41d58216075221bc4371dc941be2b6906ea0e301cc03780511dbd3c3e1d58f0f1c5915c61f385709993083c1518cc89f270b54193830c999b0dbc6664f6b867e363a588cc431f263dac588506599723a9c0b280c2a0bf0fec0548de4a0b3369c0624055846e0152466c29911990a4e149909c8f2710243c94faf89c63eba11fc483047d047e205811e93c706744f1503f807a146412483c30402406c69f4d1f88a6134a069c5191a3d018606980609ba30a640ca8dd0a073101c55d503783c608ca6e9c3cf1ba5403e05a810b07a6412a743c3d11ab5351e3948e870e4d32fe014822900c131262818c488ae315c471641fd8792101c81540539a8e014c14785b503fa32fa7f2c8e1019d3f7e1e48e6c9c9b00ac34d87151c9a25fa7eecdf90b193efe0a88f470d4a1b5c7df4fcd872a311a7e5cea502be3f9a7e4c1e31bf13c0e2048f029b7f36fc3584fbb89ae311a7d9c64b0ca2311a7cbc5a1070e19d27bbc00f002a01ba7b5d059163d3d7600b801100dd2fbe5f78c509e570ab41968dde97df09bc1348bee9def31445898263160d3bb61bb8fc89d53057c7544ed389e23f1a74ac521019d3a462138e909d1b033c05f4e878d8e322c06a4e43809a3dea3bfc69f191634243bf4e13832a133a6f0c1451b8d374602690649b3303a437e8fcc922f0b84377822e92232444132826117ed244660c826b17dd243e82a85aa86a30d4448b890f068a244248bc3570696245a576cb1d02822bb26bbc56909dd355e6458e28979f0eac1fb8e1680ff051403f4a3f833a28b24c9c37d06ee19124c4c19d0942106452282711429261e2508a3f132626ec34c8989130d264e0ce84a1083228fc16c82d7179e27c44c986dd04ea09524c9c04513263e825e7cf9b0e4e322c203819d094210645e78d150d3209d467e8994979f2f3c692c2751a2b0b6416b8254979f010c1d58f9b0e4e322c20382d905b6390c0494a458086090c5224a3f84de128251dc40719f928ce6fd898e94530f247da86b31a1128766fd819c943302c406749f5879a374a1cdc29f073512866d98a3e833b36cc51f84a104d20672250c4a11359277616c82d71d19274e6cc81ac939b31fc2ad49cb87f214442c249c389b200d481f842d07ae3dc2250cdb3094228a40ce82a1019e26824e0c08507ce36ea4d0c2ff05fa0b6416b825504b615cc14f44a1833a0a8417e899f05fe0b6416b84a10ae62684026829f04a926860ce82a1133e0b6416b8cb104aa025c06144a185b20b5c12d419d940e12844ee8db30339267e1d580411a7106760ce89c2932f00fc6ab498991c227041378e09137523e613789f48da71ca47b58726833b067451f8271143106ae0a88d1500fd06762ed85cb033a26b40d586d3016e00e434c88f9008a264c69c8a3f13ea148c8498a2891f3322c20382d705b602440b98d7713991b4e0d584070da623e4023899691f3322c16c82d705b60244049817304ea23de6bf81308da706744d688f702d63a1c4e989891a4a1afc4e541ab91ee26b40ce84070d2e1ad439381ab0da63a1c80089d28da704cc47a899f008e28746e880fb004e0f1c1e48a311fa6356c21389fd05be039a0d5c8f7135a06742eb85cb016e273474381330cc23bac51d8a3f09b21d1436982d511f2378450a81ab0ca21a4406d88d891f313642168691143123de4d6819d1c262732365c3ff1e0106760ce8177080e032451d8fe50d962f3a47ac407200122f620381771b3e322c3939000833b0bf41808113033a26b41ff88bd11ea3c044d048f59de20f641e383c9084e3f4c51948bd87fe05dc47a8cb71e020bcc1808111117a03ec4c7826d131523d60bb82f305b20c0416b80b7022223d401f8fbb1f9523d605b82d705aa23e4136898b01f623dc1a588f491f302dc16c82d7131e095407d82b711f13a3e3938fe895130b6416b8a889d0f12348384de185ae0b6c0b981771aee272a6d9c2d905ae3dda522c2d905aa3bb24b6c3c900151a661208698894327745038e8f1d2a25b41e38e87135a128451d8fe11bc214444fa826f147d12864d6802509b205447a386a30d4a36a436b8ca9094228fc1608a45051e36cc7cb8a489b670b5c23c847d1b662732250c2d705b6288c21380fb192203842508173019211e409889cc92db0eac16c82db1d0e26b469580fb1d5e1a8c02280051b52008402189f512da286274ace8f140e28a474a89ac9d8328a4759c3c9132d3a560588eb31d2a28fa759c8e1132d3a5616c877c9d1f14845034e878162265a742c28f081e159c2d985a89c27058c7094dcb891a372a73fc04d1325390e02280209c27121c8384dff87fa3a5432b85869893143c7474b9f826e2eaa4eac2f70606)))) (q (q (ReplayFast.packedGroup 6 0x24fe23e8f70927b17bc1ac82e09273122c264410181d60402497c4051fc5246e0568cb691cf109c7694103820601440278ab0820701b4037823d0205232e203840515cd0b5e12a88f9140e239c4d48a1505ae02e446582df13e1239e47c869904aa239c5168a071d82261a473c92f140d232e48e82d511ad1c963238e5084ab095425045db89e2387a16cc56108121c9216bc997140d095651a8a07033a106412a893d140e265c54489ff04da289212aca07125e281c0ce84190d3209544d18985008e0f2469286dc84ab06742bc869911f2281c2ed85d70b960b6416b80b9132e148c12a8df304ea198446583c912360f243cb48cb923a0b5c16a898b131e13dc4b24699940e0b6416b893f140e1a6446584a111ce10640ce894091cf26cc50e8a06919723e4503891d0bae172c16a8a3f094215e446589a90d3200e46f78a1513e228c4328866105be25a2465c8f9145a12842bc8a07147e02ec48e85db0b960b5403e89891272148c47388d703ea093c465494585ae0b6c2468fce91f3281c4a28a07128601f4250898911f125164a18a4500fa25042504943928626cc290899f07f60bfc1808f0100ad0f667788d2307b1250e0ce8e21135924f654489b6925f0a1468a491d925e36cc48e85b8925f128449e892f11f125064fc826f136524be49785b5094224f44a1819d017238846f989410792251413689ff14063fbc4fe494585fe0bf41798301144a311c7f78a1e9287128449e8a0113f124be250893d05b20b5c497899b13f209bc4d9893f9fee3c02497c4a1127a06744978e2111f323e44a2492f833a24f449f8945128609b44c5824f125d25164d2826d134d250e519819c928327c41368a14927f09bc20c89f0927b0b6416a86990b6a265c5228243094207fc100802309e224f44cd8985132a10640ce493d946a26244db89a91372269c1e483b70c9a32d249dc40d09c606346b64939935226244f849358cee21aa499c211122d24c61e4811a925f067405a90ac92431f0c48fc67f0f7d24764ee89a092373e8436e89ba923309d47d2490f879200ac0238407082a1b74372811b0e4e083c18f8c8b1992024436d837301d2335a485c3c90dc924260238fa88aef0f9c2bb8e2c920f0eb41d583e3097210ea322c6451b0d24162db85229207144c2dc490186f20acc1d248fd86f20ad41d247e58642188a3b1cbdd173e2caa3a1c0351c3e10b477047338ace243a315caef02822c9230fc0c51432030219dc02d067512de12084b68b7f1e2c3c287430e6613fc2df842e8b5b00e469644b79b62323a1e2c3e307e216321bac3f907890cee0ab8f691d42039a199c1d107490ca61b7833a82530dd4315406980d204a41948cb285df1f94010420d87d23ffa094ccf1025104b619485fb05c904a6096820d11fa04a417790b300d20ccc2d6890512021bcc80d89190be212dc3b1861f093215f48558c348c3f24844a4861f1206251a480c33305de04a4096820d11fa01a4482901b1232099c13286f3096e1d8c48384991202231a30fc67d0c3d241e8558b38920b42ac6c28b10920307341d145ad825a083447e812905de42cc0348333120216b4481cd85065516b660d832915da247448589451286250415186770b5a24fc48385930a7a24f2480c12d041a23f409482ef06660ca45768ce491fb070c0b34799864233223cac2a318f10836106837b216601a41d181c3039a07447fd803f08aa020a3b1c91b06a624ea096c20d06f601a4199876307e604b40e183a28c3f187c3cc90108ec70bbc1998d411ff504a609480690de707441d1439d88021612094c069074604cc106837b05de0ccc0e6839d025204b400d8d7e873b04cc1ce8ffb0a52194e01f89c088ab0f841f284ce841b0ca410642ef86520de4106c763195905ee14081e702f609720dccb6b00162ba2034c0690de60bbc150833320360ca416a8ffb05ca33c40f585c30bc217ec3028e6108ce04441cc81b908aa3cfc106820b120624044a388fd126a250449c891f0afa18bc3aa835309321e5432949019a522404484890506a61a0c6234903925e24c448189330d062762730c32905ca181436a8ffa80d3398417781c302d63a040b38ffb07fe01a465b4e81865242ba730c2ef065242e419981b903863642576cd851cc11bce09986f3057e42ec1998aed05de150c3198e8121620ad480d90b71e920962740c1291d023fea858c32906661bcc3b182b515d60e6465681e704a907860f082028ec7170c17246f395da0ca43b186f295db090c7fd46f385de1bcc23585548de70bbc19490b1058a073403481108a531bcc57681570a512bb63798aeca177388c7fd50b987a6044285bc46705dd31e61078d2885df0bbc15a83331b0a3fea61ccc3902ae2c62177c2ef1ff5246648c83531265156e63c855c85df34742fd855b0652073417781108ab7090c2ad90b1058942d685a8c3d188542d6327864d18b942ce30b837d195942c61bc8619043e32b2857c1c302211bce0aa813f0de533964a1835312390cce1998ffa93b327642f18ce50c3d0cce1bb83331f793d5631d8f54a14b0c8439c433386ee0ca417285c30c0a0b548528332964f2c9c7e8c26704d22c62199c1b903860ca417285c51aaa3d52184c3331fa2019c1844d23878e348a787ce2d0aee3c3a6f5c10b1bd542b60858f089f0f) (q (ReplayFast.packedGroup 6 0x33fc83e4413916a19ec45941b980b61f5a047c6af185a023c59883ab18aa06e42098c711e9e2eda209c6af082630b2357c08f16620a844b541b9811e2cc44b5808f16620eac62a81b9003e004c058800b078e1abc12789b9182208cc33649b9811e2cc4209826f18e1104e0478b310756315401881b917c60fa41f18a49075e0fc452589b91baa31b47a286a10e521a946548c47029e191c63384d908263412481c32d01e11c6e00f80130032007480546af80260064765421b843614c234ec6010409023e0478c668c43037442d45819db2216a047c3ab18aa023c61680130b023c640568b75011e30b42c08ee90c423d3c2038acd00561abc388871b0e2a322c34e872b1b3e3ad40d28fb68d5f023c61685811dd23d3c1f883e3209a0eda2c0c3ab18aa023c61683e30d5e32dc05b85810c422dd4566801f0026382c07d89088d5f0eac62a808f185a2bec05b8f4f188e16041f8801f04ae09d415b82b30d5e2d5c554802b205d1abe1368add0d5e2dfa3a0c34506a621a21a5c345069620d22c0c3e3002602b4042412784ea1b72047c1b917c6023c6388267188d023e0dc8ae9188e06741f783e307d2292c047858107e20f8c2c6825f0a263042047ca4b03720a841d18c47071e2ba40ce83f107c631b426c825f182236ec66082750e8218ec19f858d1762240c047812716e91d061f883e3003e004c1d6851d1e3e1d02574cae90c4127e626c89f895d30a840dc8c4707460e3c432462197c606e63108b9101562ba40dc8b0115de2dd25c8c1b916612c067a780b516612bbe0dc8b3116022ba463381b915de3044015892393420edc08dc4f11246046a580cc67160230b40dc8ae9006e2bbc1148930963b007c0098e48960306e431080b9166106e657486210372022c58080bb1e9e002a580c07d0372022c31080bf02162c7403e81b90116188458080be964b036c3e84b1d985a2c461308c1083732ba403e8621075625ac05d80b31e9e06e2580c0190f352bee1f1801301092be608583d31f092bbe1f183ab16622b3462a8de71d5231b45d88aed936e311a574c3ab18a918861d58ae90c423d3c62a46218f5e2bb43dc87bd0a9a14ec2a887bf0f761e9431087830ebe3fb2576c7af0a861ef2574cae907a61eba574c0130032393a4dbc13f006a26da4c1c7e3108e0d5443445c98b92260a558c1851b212a9626b907885b71acc7da40cd85b6033428e48e385ee0b947f9475591c6052c3aa49bba07a12924bccf751c3d25de245851c92eb33dc75d446d8c2a11b24b5cc4704ca30b24b0c9c107f20f0210aca5b176e2a92109c21504261a3a4adc6351bb125462588e40929b0cb415d877a925b0c9447dc2b51bbd238e842875502b22c02330c63b0cc120be4188685105d1d563aa8149029a2c723aad08515f1032e02780ca8e830eb4434851d13751bf6246840d1c251bbe074836919ad0ab618f905a81e30de415683a480d301a407842538bde07c417086ef156103c64bc83a280d3238c0e3892d00d223ec06b902912c103be156825280d32bb423486fd12c201a407780f109991bf6231897508ae18cc7de8d01074625dc4a6837906ee093c3098ae90eaa256c4b589510e82083c18986fc95db07344714ae981d203b447d845712ed0e9e25883a695cf048474d497992f20afc4714ab18546405a544ccc7088129160a08c2682bb184c178873f088104f609e815c82fb04540be4a3397ca0f4c7c54a319d9a029a516c05b143924ce0fa805b1265280608a8a00944b036c3f347ed81ba03643e347dd8fba1f7c0fa87ec942b04f450a8afa943f035c3f84a1d8be607d448b4a15826a2bba501c1cd192d2806074817c93ff0c941cf49fd87f20efa4fcc4071a8e105a4f8c367041e0c6476349c98ace16c42d245bd88ee11bc3128cca8a03136c83c42938526266227ec4fd0b7a1402173cf1d04b9077630d82e683af2e0c73a80ce83ab27641254155831a075a081c10b07a6139c0ea81dd06f6040a09ec13d02aa2e6a242c485138f04f40ab8baa890b052409e8b8502aa04cc4e38c43090a2e6447082691721271e0aa813d138e38e45cc49c78266055409e8149170a12041e483fd09ce271c4e48f9d09721ca432a86571f6a361c78a8ba0890b271c4e48ddd090612144eece071fc10d46690835093b3120c1f58c4893833c4484e498783c6261c3b647898876145c3c449bb99b2081a4dcc3f107c6396a38cc71719521c643b781590ca212941edc3db0afd0a460f382911ced049e2b6840f053239dc12c8017003e029c0938996931f10042b6858d007e078c4c7876c936f032423e842d1c7a1c4438b8c890d7632a47bc49a9842e164c681417d86de344c0be86d18da21c1225bc20f054e08b224fc7170e2a32a43958ef9093d03ce27280f280e7090425b8f5d046601ca4d3c24f1ae126962da824f017637dc08149a384c6306a4d0c40707923e624cfcdf90b1523de19e828311ed265e2b6840107e9094e196821904a5134628c83cd09a11b166fe86c51c3d26561328bcc931f081c193898b8c020b924c4c63b19b1261e72982068d5f0f240238e4d0d5e3e924c2c0cf018525fe2b6905719861004289837f1e3a16324b4c02b1c2225fa4b2c4011c49252605b9034928f046c36e84150dca089c1158727191602444a0c37301d237a2029c40f00a5) (ReplayFast.packedGroup 6 0x6cc04187e10fb621a236fc08310c906ce3f087db03660e5e04788b70cfe22ec0418aef07e2007c58c41ff83d6023c45b867f1176185c18e860d01062bbc48e8cb3113a0ebc00f8013075a207410181ff055218146c38ccf0a6618a442a88ad059e0d943a08211045a1b6c36f86ff19ae1c34689839702ea13144024b199632095a601c3af075607c40f98843114e18142914b1987e2007c7cb864104b506ce1b087db16260cac5898a2510860bac4a888a7075620740fa8c031632023c1f783ab07d211a444e845709b62ee40d984ca96330eac1d68b19179717e421d4b198fae036c4454951875e0eac4a84b139402007c0099029144a081255ac0db0fad28962a788b29403150445949518bee148a3f4c4e909fd1f6e175865e890b0ebc1d585230a92419a1b0c08305d6023c3f18361090a1fc43ed86870d021fcc3fa85f51eb11f6e3ed87df090a40a43f847db8fd612143f8836107560eb43ed87c50fd21fcc2fa843b14491fa61b087e185d6023c1d590b48fb7121423487f0890b0d8404187e305d6023c18e86850d1219fc3f987eb0fea3d6426285ff0fb61f9c2618d5d0fd10d8604187e3011e0fbc1d5801907d200741b084850fe21a2433f87eb0fea1fbc25486171c56131431a891d0fce029c09587db1b0e321430087e10fbe0d0c5cc8b5f01b605dc3e287a1039e2f2a242c0830fc60d84175808f090a1fac340895b0fe9121604187e306c212a423487e70f8a40a406d87de86c3023c1f783e309721fcc25d868508b61fc2041c95119de2c4c04141c3916222d433b88b2810725440478083090a0d8450081c3113222d42588679116528064a882eb011e0eac32f90b51165070e6778083090a070c4a8902909f912164a88cef0106070c175808f1492197c2588cf109f90d8667782eb12b60f8c04181c7036e023c1f783ab06c2112c25990b50f810d861f783e90995040e33e88b0810733bc0cf895105d60fbc1f180830cbe33c425a85ff0cb618a431d8103037607343f7883f10a2200c3e9834d1401040e00e83ef01060bac1f1865f096a17fc32d863b025e25441d585d70b9a33c467780131aa2040c3f7883f10a20d3461f8ab5090a2c62041c951011e0fbc1f18013149212e48148d0101060eac3f788b3107e0d8461c4d01811e2544524902919de0734214490787de17e44834cef87e2007c12b895107460acc3de469d803e004c2fe869c992f07dc3b94c7d86f23852602c01f192927be3e980d7107d25464a889c7074525461f8801f12a21a5417583ab002633947958ddf064a35ec4f7469587c6004c34a4bef8f8618d46704a15875618ae31584e7142927be5f78ef6938f0fc400f8951856a095a49ac90104ad18ae4e3862a9223244449a889f0cee227249ac67d0d0622ea488c8b7117219e444d48118ffe1fac4268a010f9d1d5e1928c968d5f1ea43cf80d70f4110a641f87d301ae1fba175c42905d6089435783e30756004c58e83a312221a5604481c70109199e2ff843a89fb20fc3e980db110d10a61f1801307561abc40882eb044a2c7448880891a0221942d882a31042167c4318611123a15e404783f1003e096c49a88610b1a07cc27484fd1c5637e431d8cef13de30143ab886b200e254443386671806216c2f284290d2924d61d783ad0a82160c287886710d2333c49a459f875e167c63e4d23822a2e6268ac1f103e620f2680c3ab0d5e307a2a3cd0115de151c43b4d018a8615045ab41b9837221ea668ccd111761a0444e4cd18d0e19ec44f4cb38d0e1a2445b4c49996622dc344889c9513004c00c8cd09013007c009851304091fde34088191c56207a27cc459110d0bae40882ea878b333c12d42eb878a20244058cc910ce15e443285830a7a218443185e509d213e43ab87210ebe1e142f2862305d63faa1e2c3c50fed11060768440902f22e433d88b690231abc04783ab183e0e4461b47f799ca20242bc808f075e202c40e8b7f18921a1c63f88191026205c2a084c5102a1fdc26185eb09d2204427c80ed15121d5a677c61507e20f8c1d783e90c7637547444ce587e240ca665c08f10d2219c33b868310d6131442f4c19999630641ca8bca99970e441c98bc090131abc1f8801f10120cb464b43c587e20f8c2c58545078933261f883e30a9e15242c448098d5e32b440486af011e0bd4198832510360e8c40c83e30756004c2d88cc520ce207c488867d010a074c40948098d5e023c40e88190b62332440d86770d06207c409837d0cea131432087f7101233bc1928807069e3c2c7ab4cc98d5e0cc46564cb590320cb44324cb38d0a1a1c44d4cad87e2007c64bcddf073e0ddc12e4c49903a19ec40f4b1383a61ef2583c6170c6a361a49ec311127924464888b191626097c5834ba190f221ec33b887c973f20bc4104b7f96fe20725c8c2b71ced22b645688ae96ff202c342881a915b22b4342886296af216443c868510f52c0645a88b10cfe2192357c5b7011e0fbc1f486af05f60c1c30a8617116a22c433e867f113221946a781bf07412bee1f783e308c611a4259499387e20fbc198899307412bbe45988b10d0a2192574c0bd0f79292652488988d5f16dc1f883e30d5e162a524c8b30d0622c2357c3ab054226e43574a3f90761a0442249b985ae28fa357c6af12d70fc400f825a8d5f16dc1f183ad0c76))) (q (q (ReplayFast.packedGroup 6 0x18ae06e888a8c4318840d9813303f618ac17583ab06bb0d74628462b87de0f8c25c845b09750d760d9835d075630f2310c1b30be61f5c06b88428c1322cc34388988be740a40fd45bf8c022c1a27fc89f0ee907ee0d981330106023c0fd84ff10ce21a433b868310d6217c1a38c85036604cc04184ff011e07ec43488670d06217c33b886b068e0bac1d58c510c96192432685bf0bdf332c3fd45bf908e04cc1f783e3075604541948ba50e0a12ec367813d0342151e22e87c889ff06cc09983e3002602240d98133011e07ec6248253142a0d1e1f7801d098a04aa129c8170d0a19fc45d41fb836604cc175808f07de0eac00e81fb068e0b543008253025e2c1c27f889f0c5604cc1f18013011113fe0d9813307c6004c0448083011e0b543008b0710d619f442f801d036604cc1f782eb04a604bc50a442f839e1eb21b0c6170c6a24746c343478366020c1d583ad068e20d41b080dd0cce216a1b0c08f010606cc1cb836110d619f442f84a90c410e5e48e886486c318d430b8d870bfe18821a3c08f075e0eac1d686890cfe0d1c2ff843b0952227c44c86170c6a247467b43478fb606cc09983ef07c612d409983ef075600740ff84c5025632141b08347106603744254347868e348a1b0c7f901ba1ff20ffc88d01ba21120fdc1b30106023c43381ff0fb612a444481fb011e06cc041886703fe12a4444876105c303643ea42538c0234820ffc89f1136185c31a8c39123a361c2ff8601111207ee06e88408367020c04783f107c60eac00f836103661b7c12982e103f60e5c25684b1113e185c31a842f113630e448e8e2b1b0e1a7412181fe885f023c041836103661b7c12982e103f60e5c256889f0c6a12c40f58493063a1a2444c88810bce338439b85bf0c450e5e0f58c490956419c57785450a7a22b41cb875d0e421a4c3c2842f108224f445b442f8d0a3d5c4214397872e1a1444588a709d2179c27f4397914a22dc2f587e883ff30647a68dce83f707ec129801f002607fc302820283f70bac1d5808f05c20d840d986df0c12314412981fb072e1a142be88a483ff0bac1d5808f05c2020c1b081b30dbe18245778c5104a607ac1d783ad16fe0c64217853303fe22b434286490422205c66782a910a608b436d86ff190d10be00f801304050b86129801f00260b842c786df03660d84175808f085e12b44ad8a24885f0b8412981eb0dbe06cc041808f003e004c8148205162614d457d88ab107e1f4c40c854704220c441ac85ef00b6245a170c6df011e0fc41d7801f075a153c51f841305c217ec1e242e1811e153c36f8a3f0a92094c0f581b309260d845898687107e226445185f3127a12ac22886f1110e224439a841b085d094e129832b04a61b7c0d9836101060bac04783f1003e0b84342867f0c122bbc58c88ba8c13182404742e184a61b7c0d9836105d6023c1708609895a1804674889e85c3023c1d5808315de1b7c624836107e2007c3df81c918320adc12b425385d60eac12982e117723144304857d116d1826170825309e22ee41b081b3011e1b7c62484ab0c120ebc1d686850cfe210c45d8ccf10aa0d0c1d581f717ed2ee617086df03660d8404784ad177232ce44c8c398d1222c25dcc08f0dbe0b841b081b3095a12c41298c390d1221040fb889f07c60eac5fb839306862ee44298f4d190930e6047889f1076226c48e86170c6a361c2f0831112a3188c3c286ed18f5227e4a8889f0cfe226a4a8c6890d0222e2170c6df03660d84175808f05c212b44a8895b147e153c4098681103d28fe175895b06c206cc25686df011e289645a86811131254617085f506c206cc25682530dbe0bac047882f0bae196a417c5f50c2a0eac6c3895b0c7628fc0fa8bf706862134340885685c3094c36f808f105e210c18885f3144a20740fa88b30a7222bc10884e909fe1d7434986e305c20e44116482f85d60eac628857d04a51f8606d84690fa5094e36f81b306c2020c175808f0fc2094c4178951114e20f43438895095611a4592cb25110520be5778b7f0a8a229c34288a48fc30ebc1d584ad0e1a3bec39bc8950d122292386c951112a1a044ad88a884a71b7c0d9849306c2023c12988a7107a1a1434385ef114a225425584511106223c20d842f0e6e3454349893c84a71b7c18c808305d6023c1d590a312a22bbc628870d116e205c420864d1f2e094c417470d811e1b7c3428ced10851b7e04182eb011e0ebc1d5870d0dbe148c4a885fd0c0a219c4348aef106a31442a2864d19be202a36fc70d0366124c1b0808310c21b7c3f08869095a12c442f885b0be232cc405854f10ce30e441a8f5703ee16fa659c08310c2020c1b081b30fc221a4258885b0be212b442f870d092630e441a81f519de32cc4334cef87561c3404187e110d20d840d984ad10be30e441a81f517ee0bac2fa865b0c760d2c4234c3981060bac04786010656196c43386350cfa21aa3f0c2eb075615f4628470d8756023c04187e110d20bac38647e18fc206cc2498361010612b4258885f10b630e44324cb38b7e3d5a61cc08310c217c40f582eb011e30e4433867d10d616fc31a8f570cb6180441a4c39803e004c2a7902904091f860d9836101060bac04787e1095a17f432d885f0c6a21ac33e88650a82219a3f0c0830e8321a4175808f07561c366a28c508367) (ReplayFast.packedGroup 6 0x1f0206ec217116e0404434808f0cca070c4888843062e037419682bb0a7a22bc2a288a720b61e0c3af89a910620de4078833303961f5c06b87f281bb207406e888b042e210c0478665038624440dc8459103a229c45b83170ab2416c2cf878b10621b843cc41b981ba222c10b88b7108617a418b82cd011e19940e189110a6622bc108860f08ba111c31187d711261e0c075875f19ae19a429540dd842e22dc42185e9062e0404434808f0cca070c48881c5115e188c3c1875f0462207410882470a8603740dc87c10a560cbc0e889010b2620c2123c55908ce2ad2118c08f042e19940e180830a8a154445383b31741071610b808f0cca070c0418533038908b60e983a4838b229c1d9853b10f5037610b88b70bd2084404786651222339c150810110d2037406d87f30fae07141d14217a052023c10b822d08b6221c3f0883e845b22cc33c8898842f15342a08217114e199404183ef07d221ec1d9888b0462091a10bc541011e19e410b8895205211a42a0883d08b62c9210bc54d011e19e433283ef07d2085c11682311102091e22584c8846340a4234845b107208c40fa82468463116c2a08231048f153c40742318f9a007c0098019044a016c1028071153d08b6438845b10d9085e10b833101060ecc29c854f10ea2034814883703ea0c4c108808f0cf2020c1d9887104621b8c06d822d0f960a8437942318eca26a447d8822842f19940808083011e0bac22d886510b615042328861034f0ecc42c41018106023c1c581010cca19ec17582530826119422d854102bb21ec083c88b0766229a080c2471176023c080838b116e0c740ae88a70bca085c08381a6842f091c45d808f020231241c588b7063a0574453821716ae113c44985e50c1a13141c1880510aa0da416780ed0dea023c57782f10aa22dfa10bc8b701060ecc445905b0f06331c26288050882111c44941a795de16442d0859d173e22b410b8d0282bb069c047838b0202091c45d8aef189222dc18e82b116fe0bc47cb84c50c82130c402885511260da416780ed02b9069e047838b0202091c45d8aef116e069c1588b7f05e22d5c0418b9f054e0c7419c8231096e0f240f58c030b6e309219cc31d0db61b8c37f878f0c460ebc1d685bb0bc2321c667885485e32bbc108820f115a167c5cf42b1811e151457741a78202023c1c5854315dd04061238a01048e020c04788a70202069c3044101848e229c0418101113a069e232887b0766116c4454101848e22ec29c88af114e020c1d783ad0a9e153440e887b0766222c23185f90fae333c0d38855042218441b282cf08c61f5c18d805b0896224c07586c102010a962fc8e7c848f023c1d7868705620a941238cd10c1231fc7cb8541112e171432088950a9e21344098349063208442a6887106ba118c3e7805b143a39f441d4247854a0ac4041845b05e20e5c232859f0afa11447cb84c50c521904234854f048e0ce41b484fb101e22143e6887f087e212a27dc3b3102a22843e8888f109e10fe18c8211083703ac167815c848f203443688730f9621bc4248875063208442f680eb0c26106c1678365048d0e5e178808303fe0e5a178c08f075e0eb42a485f70a6a11a42a08413110e20643e988ab08a2333c18c861104222244428841b01d60b3c1b282f10e7e10fa152c2b1011e020c15284fb08b6131420984650a8215f21b3c825101e22143e6887f10960a9c308805b01d60d9a2bec87d11520ecc44644fb811e1a1c30488270a9e023c30488130632083c15385390a82153444b889510e20d742318feb0f9e1d943719018854b0ac40478687054a182441387ff0a9e204c153808f0c1233441d783ad0a72153444b88710c220d7423185f90f9e333c074805b109a0d9e16789f0854b0ac41b3854f0562116c1b3854108ca020c29c84fb110620a44008873102a11441528319041e223c076841b087e11a439e87d10dc2406227dc5eb0afa13ec1d985f289f7203441184fb10e917ce412880f110a13ee1528319041e07cc27484fa86cf0ac404783af075a104c416880308b611441b388871122184c2f988a30a9217dc40c8469199e0c6410782a70fa621440d182cf06921bbc38545f381060ecc1cbc46510ed0ce640083b30ff90ac6047868507162bbc12982b110a619047cb8ce485630cdc4b5417f82fe16742d088ad042e2e7a0bfc20b011e2bbc1d78531115a085c1088b9f16fe0e1c158829f011605fc368833886bb020c04786091102150412ec3b3112907fe45183b3110d07ee303843a83671fb441c80d70f99020e0478083036607ec1ae85f304ba0bac1cb845b03fd0e5e047825d072e06cc2f9867b1086188406b87d68c4307ec047835d04ba020c23482ea872f06cc0fd85f3010620d406b80dd0f92118c42d42eb99a221ac434867910bd09762f9835d03f618540d9813301060bac04783f107de0f8c00f80130bea1f6c32484b50c42118c1cb8d870c761a4c2a78541040a097434e870d105e1fda34ec83501ae1f22349ca2510c90e5e48e8a25072d192627087da8c431f6c2f981fb036604cc1f783e3096a20ec23180d70f9d0d76041862106ba1d02310c1fb036604cc17583ef07c617d431a8b070cb20b5448e84e1096a118c4f7435d83f606cc09982eb07de0f8c1d5862108c612ec1ae81b30be607ec31084631086)) (q (ReplayFast.packedGroup 6 0x1a443440dd80d2037445d433983d6300a12ec48304b90cce2fb848486530c6425b4313865e0cca183c031076d04a633c812885e306dc83042eb86621dea166c5e70fc90b1e1a9836c85370fe479d405585360152160c25513710ac61be8cc480d3191c03442a780223c62152c0250efd09762ea8cd484a73fe427641fb8af23f920fbc3d1207d06e60a689c28343009c820417b880a263209ec19f058104560a982c681e31f04034c13d011e01a40788a4903f60afc00f8013003200743df8683201503c608a813d02f603740d080f1022a01a409e817b0746253415082bf056a1efc3d287a70a86178c63c81f30f7106861d182bf0f850456078813d02f6037445a837d03ee20fc0dc8f5310a21fbc1a384670fa604542628802822b068408a8b8483ef03c40fb84670fa507de07880db09f103c60fd806903ee094c09e817b07c6004c00c83e904ba206c19682b901e2028c042824f15d1097603481f701ba22d41f8801f044a095c1d789cc84a704f406e81f7116a0df40bd81010bc621dc0fd82a107420ebc1978cb50fa63d7c1078211105a31fc45541f783ee07ee09e817b074507de4e3813c80d301a422d813d066218540bd80dd0106264c1d082fd06fa361c2fb84650af9070e68a881503ee201a0d3c7b90f5e0ecc3d9417f84ba2202034c13d066205ec06e8069034e22d2034c13d02f603740bf81c303f601a4235845f0fb2036c44641fb86621dec15f854d0f5d070e09e8331038615342a0891d0c2a04f40bd80dd01060fc41f7857d108a17e40dc8644838704f40bd81a682ff0f1c09e833102f6150406e808302fe118c2be81a786fa0e820bfc13d02f6247430a817f078e247430a83af0b8a17e42de417f9326361a0bec20f042220aa09ec0dd0202020c1d783ad10d604f441a817d10ca150429c82cd10c2218c3e4831502fe0ecc42d85f9199e153c423880b069e0844516417f820205f40bf83ef07c6216422f84b3038505fe0be8101027a20d4080845b10b611a406d87c882fb040404788670d06217c09e883501ba21ac26184c510ba1fec080886708821cfc3c68f56827b0374080886b0c2e023c1d783ad05aa05f443385e30d06217c0bf87e3034e361c6678629108e260c0fd885d098a1fec09e832901da068438187c90e76117421e885a83f70eb41d780dd020221ac0d38ccf02fa219c2f1808f0d06217c0bf87e3098e114c3fd813d03421f220d3c10102fa219c2f1808f0d06217c0bf87e30106181c302885b10c20ecc5ab846704a505fe080808f01ba21ac0d3885b02fe2d5c227885d098a1fec076810110ce023c5778551214a2dfa0bfc101034e05fc42d41a787560eb425581fa82ff040406e886b01060ebc1d683b310c21814667884702fe34743e4417f811e2bbc2a28b7f05e2040443383210c1a36642f7417d8202219404185410a9a0a940d3886082f704041f783e302fa05ec0bf885f10ca0b343e482a70fc612e424d854f0a9a2a24405885900b62b1a153c10102f605f4432854110c2020c15382a50561069e0d3885a854f04040be817b106a0a9c0e142cd8a822184041846310b60ecc2358858838721942a088610106070c158c85b0766153442c42a7820205ec0be817f10ca150443085eb01ba21ac29c886307de0f8c259816108c6117c64287c90a9e2164423831510160d3c499417f820205ec0bf817b020205f422d842f0fc6216c129c0d90f9105ee272817a842f085c3e387df01b220e210bc1b30fce036c3e2417b87de0fa40bd837d06f6133a0bdc17b02fa0cc41cf41c387560eb45e5417b838603744e388b5073205f41988013003200746028675042e05ec212421787de0fa40e5c1892039070e06e89c7116a007c64a8382837f0f24563417d811e06fc0e5821703861a0c06e817d0e35085e15f81d31491072e08081c3011e1a0c0e541bf811e070c3418101037e072e272885e82ff07243d6413d803a0fbc09881010ff6211c317808f0d06217c3f189830652045438187050d9e04f424e885b0a8e0dbc16780dd020221ac0478aef01d205fc1af41bf811e070c341819f01ba0fbc00f8013003200740e5813302fa2444805837d0376280c0958363190a2134317881082fb023c34181cb0266067c1f7801d037e074c0e8812b0f461f0c3cf817d190a1eaa0bec0e90c5e05f20e5c2170396074c3d04217803e004c00c801d0fd6071c80541c586ee27fa0e1c0dd0202219c45c837d03860c941cf810110ce023c0e282b11491070e080886703860a9c0e287f110820404433808f1492074412941c38202219c420821703861f52153c1c70f7d085e080886701ba22e41be8db483871efc0e38a1e81bb04040478665042e24440e180dd0cee219c15382b183a61efa153c08f0cee07141d1425381ae1f520e2c2bf0f7d06e61928377074105f61aa817c81bb023c10b86651222040443481b91116071423387d701ba072c123c0d90fe5037604782170cca040443480dd064a24440e283ef07d2113c80684d2838b06e4445810110d20374192808f042e19940e1891d1222020c5d083b3114e18140e28f53046207441d042318fe6222c06c87d68373085c0808869011e19940e181b9057e1f020dcc665011e085c0e1891d020221a406e8607038a244419281b9074907161f883ef060e0ddc32241b983a6) (ReplayFast.packedGroup 6 0x35c06e810106fa0cc41d042cd8656332458e42b38d0215f2116c58d0a82162a078d02901ad03b65c38c3e81af035c02d808f01e22c0408181d301da0ae41d140ed81ae03c4076808f0206016c58081d307e20fa41d182b31d862754129421b85e60bf418d40f181da035c06e85830cbe138407841cf8fea1fc433f87e281e3035c047821b09fd03b606b80ed01e2073a076c0d700b60fc41f4822d03a60b342ae80ed120616aa193c05b011e3f04081422d81ae086e047821b0207040c45a421b80b60fbc1f482bf074606ec26741cf89fe023a078c0f1065e035c06e40f1841a0c5c06b857d01e2016c0e78581057e023c33e81a702fd073e33f808e81db157410d855281af0d340e780d701da157402d8101064e0df415c822c86c33acc51a434d81ae03b4177432782020cb42ae431d95920f24631431397ca1572076c3ab075a03b418981cf01ae0c5e0ff820c81db03b41c580d706c2023a076c6170c6a0b5406b831701da20fa16ac3af075a0b5218bc0d7116103b60e780d7041a03b410881fe81db0c5c12a82a10b960bf417980d7011e0e7c07641cf81ae073c1ae82f305fa0954150831d073e219218ec1cf01ae0e2c1ae8255011e0d841ca84e513c503b61d583ad06c2131426187fb10ba03b439c885b095210ea033c0671ff9095e63f825686130abc12b42ef9492023a0e7c0691166035e0e7806900b60afc1be8a03057a1f5c177884301ae343c3f942ef80b60afc1f8801f0ead0af61f8801f1c56095a0e7c91d041a0bbc0808b0704220d7430080f10b020c740e78839192e220a0e7c20d063a180402d83b306d21dcc06d81eb064e073c0e182bd06110c76300831d07660d5c41c431d86ae0da2177c91d05de0d7408042ef85de083448e886107660c7442d42ef923a0834177834d011e31241aec5fd160d0d3648e88950766220418ec21102010bbe48e808f18921a2458385ff0bfa03c2167c91d0699083643b891d041a0b3c177831d069b0d74080431d859e083442c887106c621e2177c85910e221f4340808e841b0b3c02d831d064208341be8a0310ee247458385ff0bea11da106c321063a0b3c43883af075a21f443b891d011e19f443c86150a9e0cc42a085f50a72177c31d8cf1109221cc406801f002620dc10281f510ea21f402d801f0026006400e8d0f1bbe0bbc411820d069a164c5fe435f8112187a190c32100b50d16159825686430acc67242cf859e21da18ec06910f50c6e12a82a107490b3e18e880d059e21e4190806910f60c6c43985e50c461e2c3708879101a21cc3cc88230b3e1562167c80d00b624741d783ad0c2a11a422880690f9621bc43d831f01d6184c2fa8b070bbe21f4314863b10920b3c1b882cd10b20d1415b8823041e1a34643434580d221ec30a891d075e0eb42fa85df0c762124154834518350b36166805a863b0c742a78878863b016c15e806910f60c6c439831d034e216218ec5e500d221ec047891d063a19fc311887d0f0a2c1c376860118f620da18dc05b123a17f40478b0710fa19fc42c82cd857e069e0e983a281e30c6c444405b8f7a016c1af81a70f661ef448e80f10bfe2c1c1668921011d0d7e22d835e863721e41d988a4834f109c041831b00b60dac234836d034d0dae18d805b06d611441b7836d084e0b34041808f0f7215f41d9867f10f10dbe261805a86db0b34047891f0f7a2fbc078436b8636109c3de805b06be11ca193c7cb07661f4218dc2cd00b61194233832706360c743ea432781e20c9c1b585fd0f710dae16687bd011e0dac33f854311490dae3de891d01e22c1c2a188a886d317f4300883c864f17c4166832701b625443ea432789e203c400f801306d22104300898b05d20c9c1014369859a023c33f836b011e0b3433f836886d71ef448e80f10f8e16fc3ec436980b603c406c87c30f421ea431a84ad19b10b5616a86010bbd0d9631a8e8886c71a24047405b80b6023a15dc36b06ca215a158cae704b5016e02d82bb0f5a0ac43db43619966219215dc0f10bea0aec3db435584ce2f7a166c05b0f590aee02d87ad01e21a043de83610f850ac634487be80b703c402d87b30bfe0ac4009801f0032007415d84a920160b3417a8cac859b03c402d87b30bfe0ac4047839f05e60cc458387bf0cfa1f0a15dc3ab075a10ea158c2a101e2020c12a82cd0bfe2c1c3e183550f7a0aec07882cd011e004c158801f0cfa1efc231858f202a1aba1aac3550f6d040e081889886bb17d4583435580b61ecc078832f87560eb4189c4a90ccd0b3602d87b28563016c07887b3045f17fc0e842118bfe2c1a0e8c3ab075a12c421d405b86aa03c402d82b10f7a164407886350c2e0ebc1d6891d0b3a177c3dd85fd0bea18043dc87bf0f52149c0d78f5680b71f0c3de842706ba1edc1aa80f1075e0eac1af87bf06420c4c2fe85830a46150c29981eb0f5e1eec16682110f061e2c3af86e1045e016c295879f0b260cbc0e888fd0f4d0c4e213835d0f6e020c3dc81a706261e9c1b189a90a761eea1b1c3130f4e109c1af87bf06aa1ee43b286e30f310c4e15a8379125a0c4c3d480db0f3d0d7e041854108ca069a1aec083011e19f43df87bd0a8215340d34355884e1e943de8545010615440d34353892a0f7a10dc3af04350c8e191831b10cd0d261bf9056868f13dc61441018202))))) (q (q (q (ReplayFast.packedGroup 6 0xf2401580cf12462d1a083c513131d040e7048bc313ea2f7c811826915f903e62908afd01f204065dd826b179903e607c8e5517bd03e60fd826f17aa38245dd40f1925e2f8a075c40b13cd039e16882d30d15038e301841e81bb11f43bc40db84b20cfc71640d99fe20f5c7c140d7984a0f24556400381ce000c07140999e5e05ea047c0131e2a0e0a041c013043a0884010406b80d604dc5cb406b95ee2e12034c0b1183d016e13689a28033186c23640138106004c00c8100803f00ac485401d880a101c5b2401980d20064009801d116e117c00980da803b004c00c861d01ae00742a88461103a1f5c2a188a7055a1e0c3af853b1fda22ba00ec61d003a006422d845901ad006602d8321034e006200ec01305dd006600c8013003a0bba00cc0190026016c1f8801f068a01a4445837d00b60bac50181c7048e1f5a00ec0190026016c15f8069003a15042a6815c803b01a400983f107c6035c45b85510a8616342dc85a1103a222c41883390bce1e5200cc0dd0027006400e806b0026026404740138026016c0e383210745004e07580d900d6007400c83ef07c6004c047810308be022425a87550fdd03ae00c854d01d60364035801d00b60f8c009808f09fe0afc1af40eb81d60364035801d011e0c9c27f40eb803215340758db3063503ae035801d0206023a06cc06b003a00641f783e9099e023c02d81bb01331a4c2a684fe80d7006400e80f1013203ac233845919e2119404781cf00d6036433f82e081b303643ec40eb81e20064233845919e21f2442d84650646113c42e80eb19e21ce44334099803a023c00c84ad00b6072423280f10c0207441f783e9089e134c178806b1602197c23383d30aa214ec2db8b1d018633cc04c830f020e306c096817d17860e4c43387c910ba179c67380f90e7104b640f812f1035041e083812d103e04be33f880a825b0aa41518820820f219c154881a81e3006400e83ef07d203c422784d307e2007c15840f18032119c22c821680d72234444867f10b5007615e801d0c2e18d416a801900b60f8c00980f100d6041c15080cf1d1a030c04481c1074e13f2083c0130c2e18d416a801f003203c42a5820700b601ac00e83e3025a033c60d8e8d01864094044815f0d2a3c74083412d80b60fc400f8308820f0d2c4238357106503c630b863505aa007483380f1057a0fc41d7801f12b6095c2aa40f1875e0eac77d401d87c6007415085b704aa0d7483e401d803200742a883f107c6152c2c4401d803a15e42508210803b0fc41d7801f075a007428783c4803b007430b863505aa070a00ec6170c6a0b54404857900320f1c323805b07e20f8c1d783e909423754047801d18262fcc61f842d02b20e443f38d0f10b50076605842d1c7a135c24f4019820e007427280d70bea18540978d87041a00647a7801d01ae083402d83ef07d224e4267844b03761a4c2a0812c8033035c009801902fe01c42a78549036603c406b41b381ae004c00c817f00e2153c1f883e90a7e169402d801d017602bc2fa8615025e361c31d801f075a08f40478693209e363a0bfc10b003904be00e80d7041a016c12a8361015e042c150891d05fe0bf41f8801300320fa4038853f0b4a0e6a083c10701ae036c2fa801d0c2a083431a8b0705aa0d84085891d0851041e06b80db0bea0074106805b002600640e381c10392023c08385490a8201c43498361160d041e00e805b039206d40e080d701b617d410683ef002600641f4810700e20d8458384ce825b05fc1598580820f035c10683ef07d2153c265844b03fd036e08083ef003a016c0e383e303a612e40e680d707560eb403480db0bf610ec034823081b71fcc06b8843120e18aa00ec0d700b601a400e80dd02020bac15f88b2803b035c02d83f1003e00741988934803b007406b85f507e20f8c06d81070c6a0b3c2c482f309621962083c0d7011e036c096854f0a72041a096c12f01ad041e06d801f0026080c10680d70bea041c30a805b075e0eb42ab891d0bbe18ec096858103660aec22884fb1106203c1b381f305520adc5f8412d845e007206dc01d020e023c06b85490a8204b4349845b01b504b62fa8b071b66256a06dc627011e1a4c22883ef07d2023c34984ad09a62b9c2fa86150cba197c2eb82cd02d6064c0cb830d041604b43e4885b01b620d2096c2bb1032214444887d3063e106a083c10701ae0fc41f1812d0bea17dc2c6412d825a041c06b83f107c611a422b822d04360fbc1f48b07099104b608380d708c6023c08085f508d236cc58381b30a821a4a083c0d708c60ae408382f30409041e06b846300d2185410683af075a086c09685df066617d408342f381ae18541068101059e0b5419981fe8573035c2318069041a175c2e28205160e041c0968332840b035c234846301ba1d8419981b3811e083402d857d02fe1a040ff8fc10b010076047801d123a095410d89e3072a2192097c69301e3116c18b401d81ae0bcc2fa8b07065603c402d83f1075e0fa400e83310746240415f82b9074216ac19983032075007617980d70bea2c1c04780f103660bcc195801d07de035c30a85f5075e0eb42ef863b025e03c42a7854106a2007c009820517f22f345cd81350fb90cae6d980d706360bca0d9c69308d2116c0d987ee863718542fa83af075a177c31d896a85e7) (q (ReplayFast.packedGroup 6 0x102c07585a90cde19cc29783f08477103411d824d0385043e08781868527093c2db82871cee36e4161801700220ddc1494183816641cc3be8285002e028c04f905503063a6a16bc5b505420b5c127803d1ff22692175cf690d421ca4175443b821a041466d4437925e301a217c483096510a60a48f6e8197103c06540af815e356412890ac884733dc2de41d982c2076220fcabb00a5106e1f284891c0e35e2209c3cd082510561fc851113963a441de44138b62159c1fc851113960ef41e085ff00220bcc12b43f58212288a1f8cf3f021216f21f7cf2d01110bd60f180390492080c6be851705ca238c17a829f1d0637046c2434b85d20d2a1f4c14b18850d761ae8b7a80a3078c661905702460cf40108051053d0f8e33985aa87b7197c46343c582be02e465d43b7805603e21dac9a11c790ebe0308fb4875b102c158857303fd0eae2908a6c874f09b45cc43a589b2014a1d0c0b519610e7e01c80a9080236b21cdc0b519710e660f181ce872f15b41538fdc86f715b4153899e86f3057c6c9437184c6097c621436f850e36e464285a686db0b3c32e436b891608c21b4c79716a90d9e5878d8886c7103467d436189e20b747e24339881a0ce21afc3d320e10d760678c5c86b30d5c473869086af19441ed831686ab103c158435187ee10d41e68fe1077e14540078ebb21250cc61fb8330838f103c2b385b11f1a071a1a6c15d14310d2e16f8962868b0ae450c433989c212046a683fd046209761fe832704b90cce1ff833189020ac2125c3ff0ae6092a197c2f1185a0e4c60d432b9f7232fa193c657086d097612e8e96864b100c15642e3864a0b8a191c7290e6235cc03286d9094e000c1ac81b08643347c267431b8ae60a1c06d43198632324c194417d8ae60fec207817c862f19446af417d8532043c0be82b0861f102c7c78d4c8613003c79342ef925e2b0a12bc40b04ae0bba181c1530a010bf6200907c85e714b46bb42f1871e3f32177c40b1f1a328411842eb925e30b2170cb5f168211f41058b6a85ab054c09d8a7a85a705ec616409d80f63ca2029c09d15fa014c5ef82711799014e166809d15fa014c54782d3147204020fbcdb103ed0b4e5ee8053151e027457e82cd01622d1c203802d02ae0afc5f142d184de2e0c5dd42cf8816091a166cbc3013a04b215fc4d71edd032e6ba82b08027004c06542bd8026265a15dc0131d6d0ae60098b3e83f3004c0fc42b380263b6a158c0131add0ab60098eb08553004c69c4257802618da125c0131c2d091e0098ef2847b004c64e423380263292118c01307e900860098020845f0f44647422d848200ec78b821d002e08cc6d8421d849e3c2210bcff50c15071e00985b10ace0ff412581c713b2171c2968c1d09dd075633985ae813b027410b83ff00a63c04547409d813a32c410e809d03aa269c10b4221990a16d44f3421d842e2f545f0809d03aa00e478c8bdf17ba27840ce8bcd043a08841e38c99049e41c47bb8197832e23da110c6510ac21e5c7da8bbb0e521b543b489f2843b07540b59030843738347da4217842e075401c8f19013b014c04e80b7151d041e4978a98813b02745e140f184ee1b7204ecbcd01e20274061803906aa401c4bf81068423097c5dd4205885a0ea46b9871307be129470f855f1e4103c65e180f1042107ee00983fb1d6103c610281fb013a030c732809d018600e410d8bdd17c22f545e68d2d1c9604cc5dd842d006a0b7c07887290e4e019464580e5000a327a10dc09d168d08161028217978608461aa8bcc840b027410280c2841b11f4616820b925e193c26b8f30840b00e40b58d2c83ff42a412d409d8a4202720fdc01308023ada04ec1d503f6342c04e81fb03aa390c81a41fb83f615e40678bd483f7027465881d512ca28645ec41d580a62a3a04ec05301522a3a04bc013007e330c82b81e3131e027404b89970042190c211851c83a71d246d4800283a30a9c73b41cf8ada267a0e6c619092d072620a806180521ca4393872b0e261a6c1db80610769070e76a8a3082071004723824320ea144c2b5810283831444702410399b2080207cc42d1ecd014e0818bbb00a62bf407c81c2826f0b7c46b40f9826e2f5414d80f8826f014c57e80f9026e16d40818bbb13c206741e4826f00162f7c742852d038e07045ee41c78026159c20783fd03aa39ca0e0c0531fbe2bf20bfc013008215c41fd828f081e05fa029c05317aa03e44f0819d2135024602384070052251a029c05317be03e42c881370542040c5dd89df13b60f2427b8ca70e22322c2908b47080e011c4b489090122024c113822b1281014e07c81370b6a040c5dd802913c2067420085670b12014c14d84f1168e2f5420381b3879236aa07cc103177604dc07c81b315fa07041e48bd51c7e070e1378bde838309bc0058bdf1c7e2f520d9c10303660f245ea8f1b17be07045dd41b382062eec0d98bdf038309b45e641b3826e10042db8f1b17aa41ec0818bbb0052069e83b8daa82ff0fd40bec3fb00820f347168c810c7e3b0a0aec0131e2904de5e18103020f2eec12f8bcc820704dc0818bd50792041c57e80f9001504de0838afd025f26545e1412d932a2bf2071c47701c611d2083c10317aa00ac1e48107025a090c01f812f20f6289c6d5412f820e2e0c0964053815a014a096c10317aa) (ReplayFast.packedGroup 6 0xa621c2c0610a260e141b285a319850e160308cdd014602fc28985b106ca157414c83c718da2cc47368c5486cb018428985b11fae396473183fd06ca272429f8f5086eb064c12241db89ca3cfc0c481da86df319c6368b3118aa3f7c56641bf98c206fc62742398472014a1b6c15b1ca10d36273810b19ee11da195d057131206da189c18d0f390bce59484d716550b360298bda859731047368c36857712244bb42998532236a14dcdb7187d0a66476867f11e10a4e47788ed0d0a236a126c92b125219dc49342079cea01820dbc1e3040d061e1c483850b5504160da81b7059502be4be897b0cfe25ba051cb8300c101fe26c907e80c30a4c03f8061181101fe0308b2900cf09ac61f406182ba019c0308a9f00c2302c0308b0900c23f7c14d8bfe80c3018403f80a3015e098461340af88d60dba051c06700fe018405181871fbe019c030807f014615e4250810509ae02ba082c02f081e098408241c784be30da0e1ce8b08f21052082c5b10ace307c1fc81050576120a0cccfe318a9061e1308aac814700bc2bc84a10ace16cc05181990792061c02984d91e8a054435286a11d3232a439484a88333159c20785b30af212840c3805309b23d140a886a51952041462a8c3708d6193c8438ba2820b3a2c4e584790e49028e2b3840f0b660a3c2d581cd1d0a00bc2bc84a11a0e19cc0298acd0a5e070c17c824d0c4e028c1e3855b09e23412051cf450d4a32a47a5875b156d01fe03080671656297c03f829b16422aac52f83c9162a103c195804505324164051407f965615e42508d0700a601fc35f8b2080ff26c41fc89c11cbd0186033806104c201fa057c41318a901fe5708a5f045200a414d893116410186033806100fe2b1c6138e3f12da313a03fc06700c202bc03f81c700160f2453e847d159a135c6e6407f80ce01840578579094206641798579094216cc1268105059a102c6f086a519521a7c645847d028a16cc1e3802f0af212842b38407008e32340bb8cfd00a609d40e685a90b5619cc337831318aa14bc29684d71c3601fa189c5670b66102c2d5866f07f2272c2889020820b04145d1424d8af212840828abe833315e42508199049a0bce2098c1e849b15e425085b3049a0b360828b66849b09346ed8de0849b38fc5d14199957e38fc55640af815e066461381c781ae39b20ccc00b079209ac55b40af8ace02bc1798c1e815f38fc035407f89ca0932035c26b186d01865708b151656297c71f8b21008e101c03c83c907522cc426b80611f6d019e033896500d6019c51a81c700d6019c5948a3518c239940cc8c4c80d7019c4b2806700d615e425080b113ee2c247328bff038e302c1b68b8d08fa02bc18982cc80d7019c4b2836d00ce0fc4035807f069a098405882cd1726309c23e831389b2373203fc0670af212844d8831280d7019c1f8836d01620e74017826102ba0b342bc84a1183e282c613806b007a25844e084d900fe0f1c1ba86a9084e34c21cece6516410db66e88066847b0b7c3a1406780ce08f460442938802159c233423d946a30fc234825f1849019e14983f10af212841e98ee9080216c42b3840b02ba08f41678f8d0462122467f839d08c20db4312816b213215740338de485270fc42bc84a105262c24234845e85270a4c2bc84a108d211d2149c579094226c414980c1089d12de4fc8af0889f16c40298b15089e2c6a25ac4d902ee3672255ca3d13f2273a254c4f120b90fc673583f0893f387c3a58700893b10b44bc449b88ea2d3c1328b4c892f36e464289e687e305741f8445f88ea126a1f8c3f108be309460482611651117e1f8845f092e126e5f8826517f1125e1f8847508bd12561308c1e890b3f8c598445f96362cac4d88579094216c40ac845f09ca05bc59884d7126d0fc605d83f088eb09ac23a4483828a2e4a23ac261183511ce01e83cf086627f21bdc40106f611b60af808686f710041bd445f87a6117a235c195119911a62d9824f07a63fe41494187881e3e340c3436f8b660a1c1b78db9190a279c39984691a850b0647c82c088d33d5429b4467881608c4244846688c3159c200840b046216c47c682cf07a633fc230839d097e0db4720862508e5119e2d8856708163e342008db3059e33fc72c44618b62159c1678cff08c21612232c3fd05d2181c32b84ba88c740a4764444f871e113a0c7c18f0eb10c4e14c804d213e0f4c20785b10ace16a479180a70a5e131476a84c71dbe2f1a02ac04d049200ec02a8998848b05c46aa41998b62159c2078f8d1a0a13c473683c70e1e0a6412286730b520664189445f857613940c2845e862714bc54d8312872b004469641ad872a136c0d644618cba39042e385bc88bf102c2d883e508aa1d64265901d0cde110c5f28cff0aae15742978a9a80ff01fc7a28b8488b7100475280b902be397222cc6c91c75115e0548cb088a709c41348c1a88a30ff48134083810614c2211c4e70ade1e44337842283ef14640fb444f8746236a1c0c35f1eba0e043ac444b8c9e310a223c6e70681110623e856486d715ac1b5443f8ad2294221ec3f91af10bce1fc823c84af032409f80e4820b14441fc83cd0782004451184390ace0bcc12b89ca81eb04140c480f4830716dc0c143f1850e399a1bbce711dc5093679f85bc823f15cc74f85b5079a0a8447c811f09ca))) (q (q (ReplayFast.packedGroup 6 0x57c05c82ef9d4602041f2800f030a04aa14bc40102d6021a024c18f046a148402480528377123415e40498376011c024840520021c9c3988c8b0db23e9413a84d909260a5c2db8312859f13ac696429798860fa407d81b10726317a0ddcb5f037603ec0a984d90e621b640d8839316d501262908048849b05cc648404984a22d9c126829700a604cc13d82790ac2101426c90010e521cbc393872b0e6201943a78c8b0d361b642ca8049008e009c07d904300ba0c640d84297849a09d41b38bfe849b011c2028fa519161c9c8008052846b08d41268c52846b08d4128c26d186d09360308c50846b314c0eecb8317fd06d60af8e30831f2c8455f818f036a07741358405004a311c26b81571edd07765fb815b1b8e1a843948436837724bc5b541b5831e06d4628826f17fd06d60308c52831f2c840c781b502ae371c3508729125e31520dacf690d421ca4177418f9706314a0a2c4051575042e064803508fa04ec24f8e1f1b02069465e40cd880215b417e858b09e2191c69383b8816b3dd4786401383c6415c01d833f0026033411a8d3c80a33a9c01d805102d5019e03389bf009d019e05a804f00ce39942dc40b5809e342c033804f016a042c0308c2d098a306c6188271162d042e033804f016a39940fb8f9e816b0f3c05a8c810a8a37aa027c10b009e307a085c10b016a00e478c8067021602d48568545009e30b41e9900f1bce306c10b865f031e2fc416f8144831f19343278c34828b0d1c4b3413788fa05146558f648217013c58a8137021504fe203902c8217013c25d408f880a2d72027c1dd031e013c047825100cd023e033856f0492379c48e89b116362cc41c8810b09ce0f4c856879b052e11dc1a6808f08460b3c3378af1037606d4257813f04990a5e2a0846283bb063c03381dd04a3392c2dc41dd80c206be13282691885063e265804e811f05841e9818e809f023c05a80391e32019c027804d011e02d469b85b8809f023c05a80391e32013c033808f016a06bc5ff826318a1013e04780b500723c64047804f18d2403c1318c0a835f09243b68d7d0a861244825404f811e403c02784bf16e1013e02784072056019c04780b5078e077410b85910cbe06bc7d98c430c9e31c20d7c8d9021642b445f853d0a9e151418a88eb11e623a427485e50c4606bc29241d5a0063152047c1d5011d036621680d883bb16e403341d5826e2c6c725833c826f392c22f408f9ace310c1348b1a809f023c05a80391e32019c04785b900ce247405a90ad0a7a2be4027825102160f4c01c8573081613940ee8f87052e0752047cb29011e392c1308c08811f09a46314067811e120c09b830100ce0e6c3c08a0714162d6458a84072006309c1fe84e309a50c0609b808f00ce119c6f3830088cf309c27284d711ca02d4180c45f1629023e241846709c60ff42658399030a3d3478981d9011e0c0422484cc89a70e640b08e6f1dc5132e6f3845f09a50cf612f8b0883b3138c0c28f13067a0762233c48308ce392c3c084cb09df2b84276c26116a1132e03381370996134e58484cf84be2c6a265d005181609ac62044c984c2303a033c0671c96120a033c06708ce120a033cb2900ce3022262cb15184e40145ac44c3880e2b82241c483026e0e846f380b518d2310c32f864f11dd120e1d08de7026e02d432f848311de193462044bf96a22dbc5b0846989ee11a21d0c3a1097730a41d08453162912e61d08b1517da0e861d0848e8953327c637448f9ace310a1d0c26708a62c6a14ccfdb1c3d04de14c83a1026d120e7d988ee826f0a64633878116ea101c62a8de718da10b405a8f95078e403c10b8c47026e304214cc299185a2cc47258b1088e70d24804446f808a327a1a7c0e5069e11ba14cc299185911be23e80c91c7637f425280e101ca333418a87030d8618e214ccc7104d22cc2111c47708de189c2228299052e37c41868be50022088a234c42d0e32387a0c7c4e5021612340c2812b031e33e46c1830888cf02d41bd41c5838a34f2230c02b1261113e1318b508603042c27381611bc63c4c67c8eed06110bfe18082ff00ae0aa221fcd090d663fa221ec267186d046e01581b30792046a14fc2f7053d061e2d4818719a510864f681b2883710843c443f58ad215ac1fa4415981e0b7c622441388e6142421e414f829e0eb21f8c4091ddd06ce01581b287c713740bb89d302f50eb60188098873b10b41814389880a3fc204dc163090e0ff42d680871a5e030c331809b05790e161c98d9a846f123c00d823686eb052404c436d80560f2407c41bd837a378a189c4010ada0bf42c590ab0c7633aa0d3c3c9034d0a76327836c815f02bc14e86890d02260214ec0af12e619f44b842079ca20f5c15f41c599860d24651415d881e0a741f140a388860c4a030c20700c2028c0ae851320ae330c0e28f2b040101fe249807e86df122c20d4365855a0eb204bcdb3012d0a4e2ee8292846f175411b4313881a0c4a0fbc24903ed0b5e1e882d683ff0fcc0ff432b879225a2193c3fd064d0b66285843e8533186c51942938ba225d2039c03b00e508de2e68f6a841300fc4c341db80f20b620aec06113ea0184725815d0b62159c2058f8d00c2337405180bf0a2615e42508385046e0dbc14c867306ca082414981e3065637e400781db06e90a662d889c90a7e) (ReplayFast.packedGroup 6 0x43c1478195091a320c00a8171025500960878053004a1d8c5d58dc70d461a946d486d701f603240708427051e103c2da823518da320c26e851a82ff01ac00c817f00c2314413781dc82ff01ac00c8049058205fc030818b14820d420bfc17f16de014c69584070d421ca44c68c6c82ff05fc1438188831709bc0f789f7050e0afa0c4c4e7086a0fdc03085b51fc20f340e685050a2a0efc6ba80110966172432d8d971b1505fe0308c6904de04665c18c0a80d7012400c806b1641032e2828515019501ae7c48b2a80330b040248019189e2c8408c806b0b6e0ff45ff82431c8e144c79e825c82332c84059cc51013f09c461b4019809204640bf8019013e38e40f7802500a602cc0c48c6e816704f41ba8c70813f3ec421a84e707ee0f3404f83be803305fc71c801900a62cb409e8b2e813f0a14059800d0022062c64d83eb07da0b9c259401982fe0b0405983f7050a139c21a8fe1079a141428a8019077e35d400680111bba12cc64d809f15ce3f0a0bfce3f18d231ac09e905117b9046602482c104fe04640bf8e3f16e105fe08c817f15c2046608c81c3004a011c203848109c21ddc0998dc7191a1a7c0b98c8b156628ec13a82bf886a0fdc7728fe1079a0b8208cc119057e09bc7048c0e85c314541df800f00223aec6c7863b13b90afe2b0848109c20f343bb895d02661dc43548dc682332cbc2b089b1008e101c1fb8fe1079a10d427885151dca0efc00780111d7604644ee427f965609fc71f8c6884ff09c462042739a7a09cc66041198c8e18ec2bf8d8f1aae1d9a024c04902322ab20c7c04306b6143422483c0828f0f3470383bc8233012460f811900923c6c614902317e209b460d411980922c5408c802500c230a415f8c2c82332c541758c2a8133054c0a38b84811f101c04740498092026408c8521049905e65c18a9c823309340bc8a6f03f629f455b847d00c22b246dc8e21066e014c1d281191ee60c5a0bcc18f210609345658a7d196202e41d2817915923fa43948d7308822ada0bcce2102f1063e12683c5074a014c8418acb156e09fc564818f1fd109fe1e28178848b297c0308244849b297c71f8245959209c455b423987562a344fc8a7a842705640a68a8c840f19441ed4175841629a206fc56d0b150266024809901bd036e7f48daf0d21026616080db0132148416081748133026429081c39c7e2cb204cc07d013205d609e811f8516014a04cc28b1c7e014c0128151013231c206dc2c1023e05d420281c300a6400439487691ae60e9406d8ae106b22d8206dc4050386014c800872719161ca43b48d73074a011c45e8fa504ea081c1fd804106b22e6c50d857701b5081e70481d3830e2c220e1c1c31c12388458441c39c42061e1368b1a82eb05d408f417f84de38245a841759c1200941378157040e304208fc2c1023e05d20bcc5110b6e01047558d2d1f8e0f1c2c38133084e191c11c417582ea014c71f83cd16e22904596804707f601048118fd31c5a303421380fb029a0f645d68c4305be000c35a8577067e322c48c825882eb38fc7108b2c823f0e2426b8e3f18e1037e06f811f137a037c024811f20a2014c1d282c102ea31bc0128151040e31ca0baca47081a3d1c3528ca90b6e0f341fa81c281bf012408f81d320a2061c02982c1048a05341d2828f0116124c2da81cd02fe26ac4d78af100f62cc450987450e921d346548c891b521b64396898d07aa05a401380fb019238ec06f890d0362084c0ba8179062209fa122c28f081e16d40e681951efa029c00682350ae210e421985ab1c3a16a20e9c049023e41440c38053074a00940a8820703a63d1c3528ca90dae0a3c20782c10b6a2ec476e8427046a09346414235839a0f3400a800d1d7615c41e185ab0cde381a0e9c195051e01f42078493014e00541224187a0a201841d281870a422cb20c3c061004a11ac5d6847d18860a74638411f8092074c08f8b2f1c12061c0c4c26f181d061e71f8c6e823f08d41e685b50582102c27282870ae62fd408f89e70312061c263810d178d0afe0ab820789ae192c103423583a608d41048053060240e40308b2c846b074c11a82e106022c0c012840702ae0afc5f54301a0722cba170c23503a602f4203802700a60e9481c80fb029a16d484880470e4e1cac3988c8b0d361b647d2805d036209d46e2423583a608d457080531ed21a946548e0f079a3b442138eff16e908d60ab814d15bd074e71081d2841f271484d41d38582074c1078f1b18dd083e0308a41213508265b9806116e1074e0e9804107f6124c0b5808883a7074c02941259b720fbc09282b083a7009c1fd82c109b2053407d82090ca208d40238f43078e3f4c2138691214e074c3a28749071a0b7c645869b1f4a017410784bd065108d602083fb16e6271418d4209855a31120e9c14d03a61a420c7c7291ae61da41ac4049957e08d40c780490a4202e4180820905c20c4c09981471d4a310a189c0b906020b8423e8fe71886082c62f42e19fce2e9a104c301017208240998e23062605041d3420986020b8410480b9062a0e9c136847d00f2139462384d70f6a3a3a18acbf9171611f41058c068413011c03c856101721014249803f196e0f9c0f18cc1142e09d42ea85c51f4a1e2410486ad191613c43b487270afe3fa41a984990f610c4e0a08b8a8603)) (q (ReplayFast.packedGroup 6 0x32e0658aa6822b15b47e49074814f047c57583b1081a0a143be8017014e05cc7b186a50dae2a3c0df8f4f022a2ada08fc11f0306298c52e8a6514b209b452d8127027a2e0c533418380622edc56a8c4315062a5423e84d90305047e5758a5f00c241247b186a10e523ed46de41198232007c55b4119823201ac6fa801900d6068400f811e834304640358df5003e2b2408c806b07fa15b4723801f153e007c0bac26b14bd046600f81a100d605d405c8119034e29ea08cc06b003e05d40d08ab90232310c00c847d075602e41d48141085a06ec5fc865317060cdc55e811d0d9a076a0ddc47d1f6602d20d0c06b02ea02e40d081a782be0bba0d0c06b02ea046400f8019076206840df801f02320064035817503422b540d38ad7170609b455141a7803e046400c806b02ea068456a81a70c9a2b620d3c03504da2a8c01f8243211634f20d0c5210342069c32880b902b206ec53e842d08fa02d42528745191237f419b8db90ca62a9a0ddca7d0ac20ea423e8a0f0ece1d146b5857e834f069c2038411136e2a1a0d3c9b714d5068618e89b7150505d608c806b003e05d400c4189876615fa0c1c29d15b905d68288a5f027f106418e800a824f002c5328a57024e299c5c1826d0429049e0058a650752086a08fc41914bd0466035845b0032007c52f8ac700c22b2c80f8f630d421ca44978acc81f311f40ba40cb955224bc55140918016297a035c01f1559018e20681ba803f0064035801f019e2d647c88a09140a018a047cd2f002237e40de8f4c80d701ac00f80190792032c0478091018632e460d832700a62d645f882e91de2052c16f8b9302c62302047c06100560f247d78d53084e023c7b340cb80c2007c61580cb003e006404880f881cf052407340f987922c540298b5913ae0b4a073c3ad1859032e030801f185601ac271848107fa007c00c83c9162a3e748444091857201ae00f8c2700d6062c00c406b80d6007c613406b803e006401583c900d6033c7c880f880d7007c0308019079201ac048808f076d02460308d611726306c6158a45041901ae00f8b15003e309c7ef801880c7243c0d9401f803e148400f80910572007c00c80e700c601ac59683c90486233a035c8e1027a032a031c0e700320f240358b2d181a3abc69580fb029200143518e990d3636a40d081f500c501ae1e488e100d6423c0c140e7803e0b0408f409799860adc1cc401f8122007c6fa809701ce01840298b7316c203ec0a58b7509ba0e140bd41038ada08c2073c0970032024400f848107fe039c07482b116e503a62058b7281cf37d41ff83c9080a014c5b88fb50f2e03ec0d987290e562d4412184f100ca1a6c6c482011f4e04cc16e80050341025e00c8091003e37d40c48052803f00641e4800b15c2007c0488019165a16dc1fe84070056069a00fc01911c22b8400c801f11c2025c065cb83165d025e023840700f2238401583c907522c2427b8ca70656242438882270456322c0738d9f1f4a03a41b9827d0dd226bc37b401f803223845708561080a0f247da872f0e9e16543938c8b0f2e011c230801f208e1b746cf80e9063e09ec13c8cf48123025c29080cb0206024404b8019079205fc1e481b516ea27ac5a140cb8206024404b80190792032c0bf8061079206d40938bac8197006408180910316006404b80b9008e0f2408c83c9036a032c5c681279a66135c5764103812200640818b6e823316d412181270589040e0308c6901960462048c0910032040c09583c91c7a1c5439583411701046e20280f8820700640fe809081970f2409f40918032025c06580910236040c634411b96de046c5df818981f6007a08dc189008e01e41e483a9039102460c4809104861082048c3c901220da45be409182360f243cb8a4314aa0242065c0cb01723f2c63440cb8196046e0c48b6f0236302a0c4c407080a2df2065c3c90f2e329c7b68b7c812f025c00c80cb1fbe23840308c68830700ac1e48b83161213dc68b40cb9656006401583c91662135c46f40978196025c00c82c103123f7c0c18c68835336a40d04183830610342db8a3d07920a143be8291002e07a40538531032a066c76a87630476189c69d8e9883130064595818903170f240bf41898196025c0c18b2c819700641e4800b0196006459d88cb06d905fe0dc8052819700641e4800b0032025c065812b880a0db2065cae51672032c02384050792391416d809281972b940238079161a0f241d483ae812f006404b80cb11c22cbc09e8e0300a5032e47088cb00560f244d589af15c2243c6d54097803223841e4806b965e1e5c5844049812e32e200cc019183e01ac773804880d7006402481ef00d638e4614406b97da2c52024c0190092309a00cc019157e00640248ac71dce093400cc0190a420064024806b16ce313c0658c511e82014c09583c7189616dc62a8bff09ba30dc2708327069504ae7a0805301f6009c7d18ef104ea2e8c0b182ce8197101c62783ff1bea014c0658ba302c636241288bfe819703ec0bb8eef026a032435686b100ca1b1c36b81a1022e06a41a18c3680d73b9c5b7806b1e3631a2035ce2100a6009c07d86e5078e31046ad802584da302a00cc01900d6009403080b2804b0b04024801900d605fc01283f7051e16d47f081cd0195043e21a83f71c5a2d144ee4025804a) (ReplayFast.packedGroup 6 0x2240e0800f003228ac0e38bff009200aa066c0891c7202460078b210032099461b4089801e018404880891e36314a048c00f003202242508f1b012102860558f388123101462780a1081a0242050ca2b08020af41238479091a122462a8ba319fe3f8c26b80d10e52191c6b981410945022604489f500c2003c00c80a1165e018426440a1801e006405080cd1a12322c3938405090a2caa066c261087e302c1328fba8143003c00c84ef01121444007801907f20a842068b9d091a0f3429483c1001a033402980c502d2028426088c5074a3b5a066c0890a220fe40078019079a0f040068a23087210345ce848d0a5212840c684e501ea369c5598af5021a03345848229161214a458d816f05d20b7c0aa80ef11fd033628883f9079a0f0401184051ede098460584d7182102465b3808f9a6a10fa044c00f16420184629840503aa313a03dc48d046100ae00780190542419200fd06b0965007614f8e92801f003c00e8d4b011e003e00f809100f6007c007808900560a8406780e916e60ccc15080cf00ed02fe1ff82b08057007c00782a1019e2dbc007801f0542033c01583c9085a41b426b8b748113003c00f82a1019e2dc203dc089003a01ec6a54089811e01ee044801f0542003c03d8985019e02fc06683ff196e007c150800f019e02fc514844e819b098c1e4802b080a3d9c7da872b0d3606cc2788a29085a2d2c3838b54817f0a840678a2916e101ee1e4802b080a3d9c21382a1019e28a405f8263019a05941ff8f5b08f2121c1d489e900f6362459e40cd945204ac1338b62817f109c15083b1085a3ebc1ae404b84ee01e420283a91f6a03c44f48e2f0e5e0004025874f1b563d9c3c984f509e63fac20e87228113003c00e808914be007400781ae811f003c56440898542033c5148b7100ef09a4570400f80c2003c565808f001e007455b80770112058c753825f153d022603b800f156e023c52f808901b6014a044c01d054215e42508061067202fc0ec4077801e2adc04783fd14fa033452f82b914de15b42408077020e014a03bc1650112004403b40cd801e00741328ab6811f003c55b8ac7085a05640538acc80ef37e468c400f819a023c00f80770236003c1508061188a0ae40618cb904be303a066c08f003e01dc08d800f054210140d984f10572030c08c408f803e01dc08d8061165e28a415c8ae0801f003c03081651d4e023c60782290af211846a98208811f00ac1e484051f6a3d9c39484270e26023a007c061165e10140d984f114522b844d88b1b04be2c242b680cd07d6418c7e481611516060400780f88237007c08d8139079201840a1817f18d5050e20281b309e2263c1e48fb50e561a6c029818b1faa302a09cc11b0272050c1e4806116e60ed46354143803e046c09c802b079210145148f67085a2dba09cc3c900c23584055813918d631144db8bae827310140d984f1024f10041cb411b80ee00ac1e48061165e046c595411987fa15b415380d1013637e2068c56d0b19023e0b283fd0ada34b46f9808f01a1033682b8cc304660dfc73d4077803e0184066811900ee02445b94119879202440f640cd8572033400f4115843228c207cd057198634f40db829106fe3e4a066c3c907620994165407785420f2403084051f6a28a40d9872909e201dc32b849b0ada33041a4905281230f242038f9b08c21c9c1518bd280d701ac2b183df0b32165c31884e90b8101ae30786110b35007600e811900d6007c06684870122058c02983ff1b122a7c55b814b022a2adc54f82df08ca16dc48a409180d6007c04880f8822b09b456440f98232007c07c8018819b045400e824b0199045600f806b02320334290805314fa29bc5658ab7020f2b3406ac13901a9033608c80cd003e014c53e8a5f14de2adc0a1840702ee1b4c85040f99596014c52f8ab701b7053c56640cd803e091400e811900d6007c15c809900a5007600f8ac7003e01ac00e809181222adc5c180cb84da2a7a048c0611591007600f8acb003a006400f811900a6084c55b842d014e2b7426c80da803b006400f806b0232007402982130121029e4978daf1549024626c85b7006a10b4066401d803e2b1c00e811900d6007c00c8ab70762024403083248123029c06581531596024452f83ad1e9d032e52c8a9702b63d8c3508729020d029e122805300fe0266565813d159101fe142877d002e0d8a00ec01f023201ac00c801d022a029c0938521013203e40c1807f150a29dc4fc8a9680ff01fc06585610e5208e46b987690ca20624253418398862a0c54a8adb14ea035456e40a78a42029c093c40b044236e2053c09901f2111c053409981322ae454981391501026604c82d515190456035801d0a42046400f801900c2100414b811f002234b40998115151e2adc5378f4f1596035453e411588020a5c08f80111a5a04cc03085210229047e73b82b7039d045607c80a7022a047c53b8a850cd62a5a08fc20b0471045623e8a7c81f32ae45498a8115ae29cc56c80d587260f8a053ca9914f219ac543401d823201ac00f801915d6047c00e80a6819701fc7f440a7803e297c00c801f1ec61a94654831d158e2a3c7a78a1314f900765758061003a298c52e8a5701f2299a00ec06115d6029c7b1869f0d42322c6448729022a032c1358a8d157229ec536801d01a9)))) (q (q (ReplayFast.packedGroup 6 0x31c41d6808f18dd00ae0128c29013e00ac027842d004a310c26c800f03720f1c05d80b7042e00940078c0d043a0b7c469845d11a100ae01280bb005631a205dc0251659027e029800f1bf6009400780671791013e0008c51004b013c1348024809f0094027809f001e286405d80f516b203e45c18b7281f305241d68b7481eb009404f800f143202ec707404f804a027c0298001001e106402740e99a561a84394800102f63152034c001001e01a45b340bf854201da05dc02508a6009404f82710832014c0188407188e1374214409f804a000404f409182920eb46084073816e01ca015c6cb001d009601580250176033c04880bf01d203d46b4800f00ce014c20390010e521c4c12485db0ed903d6067844f001e019c029840704ce40043948713208a2fe2074c107017f033c0078f91184e02fc033805309b240043948d730ed2306c34883b306ad02fe007806702fd0246007802500ce014c01580bb019e0004201861f16562c54261900115c21c9c25b8c8b055a0244597846f1e2d01be0008c1e804b003c05f80b7045a03a400780bf016e00e41508699016200ac000824f1bf60f4c0298c9900de10c47bb9071008a00941d280f509ee09b40cb80f91686053423e849e81f3011447a8b9a81eb003c0588b5111ea065c5c64025804a3102078c42d021503a600780bf016e08b40008bff04da01d205fc02b017e01b45958053085a053407487291ae603ae77f8b3081d3003c05884c32122014a05fcdfb001d012e2e185cf0a463cf2015c4810096102c05f80eb005603a4036861f009606744d8800f00761204270824907a60e02075c09101d3012c015800f033a023e1e985b5081612042708d4d195e03ac297852d0cde19cc67b8edf0445012e04780e9009503be0008c5281d3016c05d80cf001e038e01c900705e902ee0008faa8097003c05d808f005600040298b2f162a2c844d589af019e187c570804b04ee0f1c64780451f4a322c3938bfa81770244047c00f011e02ec06dc0b7019b0ffc65b40bb811e00ac05d800f1362067427083d3048200ec36a81e31af6015428b85072052038c4718e83056e094a05dc22d001d023e00786cb03a501d60008c3680db0004590402b801e000402780bb00550156120803b206e1b52015c00f000201d4027400180da0004066802b001e019c0ce806114822dc4026909f00aa0004030806d011e2c7c066c0e9011f003c000808f1ec2003c0368067011e00ac0ce820f000100ae007806d01b600040308d0b18d2033459684070055036e06d80e980da114a06dc08f019b0334000840b001e01b41fd8067033a15cc15682b1179e12ac1b7408f80da0004030808e819b003c036807780ce014a036c00f0002018403680b1019a2dc2036c001170600040308077019a303420380db00da014c0178151074a3dba06dc00f000203340308d0b18d1033603b8001170615ea060cb6104d62d4203bc0771706000203bc00f000201847758b1b165a09b4584406d80020b5c0074001801e342c000405b80b62e245f8400180da00040608a3d07f2003c73f840d00ed030603680010182003c51e8e7f07a2425a060c00f000202c40368c2718d2029e1348b2a80ef0dac209406d80ee003c00080b10742000400780b100ce0e9405483fb009a00f41e88d7900de01b47e9845d0a8a2392047cb151636099c596402b801e019c20f40018002003c620802b165609c47328c68805700040078e65188200ac613826718d101de732800e8003003c732800100cb003c02980199bf6019a000c019000230ac0748c6e8003006426c800f00ee30a45b88fe904ee1ca439787270d4201943758c8b1e06327c0228001000a3d14596814d079e389c21380e101ee068c69f8225055501de00c807709b23fa439487691ae60d640078e8700b62fe203bc019011e01dc5ac408f833e006406084d91fd21c9c2b0840509721364047800e81232c1458a408f87a21464768904b045e3864226804507c211743da8f32803300640078b7320723bac5974019803200ae775800e8033382420284d900323fc45844019880a00640c38b2c803300bc0d5400f801e03bc55b400f819a003c00c802b01b6029c047809115c22cbc0238d09087e158407886ad078e1da44ae82f31661023e07a8ee7014e036c007801901f22d9c627808f18a503e681180f8820f099c62040f9801e00640158263001e00645c4802a81d3099c62240a7819a10340748091136226b40538b2b07ee091c08740a7819a003c00c80e900562c1406680db01d22cbc04884d1084e2c6c0ac80a7166103a607480f58056003c21e801881d3103402083fb204603a40558cb081d3003c00c802b033a091c07a8e2c81b7036c240840b01d21adc04840e98496036e06680db001e006401582671635036e06d800f003200ac07c8b67189e011c08382751ac603a2083c407001e3e946458727033103e600780190056010481182ff213603d613189f681df00ac00782670031036e077802b001e006406680da81df1bec0078019005606740be8d6501d3098c5ff40db84c6359458440cd801e0064134802b80562b24015800f157e3c6c015800f157e03344fa8a9e819b00ac0078a5f04c20062015c00f00563144066800f003200ac24740cda046003c00c802b01130dc4606402b819a) (q (ReplayFast.packedGroup 6 0xa8416085b5049e0f4c10e804b20e20a34164837d0c66102c63e83f3064103ae0e18073030213dc70f8717195210b46fd81bb029a03aa047c2a10582023a021c08b0085083e12f81c8841b36a475f41ad9f66112a0b6c16d15d6230a09dc13b14261d1c0d640438086147c0e2420b84d60722104c271039108063a583b8813b02743568f34803b15b482b8cc303c63ab41bf801c83e707cc0de41fd8ada0a9c50b407b8ada091c03d906e831f186c0c741f58baa0a4a0f3c1e71d39034620080d08147122405141f3835e10640bd40ff818e032407f810c83e303ec014c029008e08a435541ef87fe0ba430086072119040e24681028003000414d40ed800203b20f6c001133507760008c7683b300044ce41d5800227420e9c00114a507360008a4e8393000461f41c7800226ca0e1c001166907060008a34837f00045f441bd800229820ddc00115fd06e60008af2836f000459b41b3800227920d8c00109bd06be0008ad08357000460a41a78002318a0d0c00117cd06760008c30833300041e54197800230820c5c001186506260008c2e830f00045084183800228320c0c001166505fe0008c7482fb0004526417b80022b020adc00118b105660008c4c82ab000462b415180022f5a0a7c00116d105160008a2e8287000462d413980022f12095c0011769046e0008b8e823300045d9410f800229fa086c0011751042e0008b94820f000463240f980022b1207bc001181103d60008b2881df000463040e980023092073c001146d038e0008c6681b3000456740d580022b4a05fc001152102ee0008aae813f0004600409180022fca044c001154101de0008bbc80eb0004609407380022c2a038c001182d01be00089fa80db0004591406b80022c5a034c001136901960008b4880a700045a9404f80022dda018c00116d900be0008a7080570004571402580022de2007cb5b0003003c03280310002136406c4001805e0004012806118d5003e007802b000200940308965165d00c6000802500c203ba017c0250af2128403083390057000401580250af20822000c02f009e00c4000840500d206ac0078053004a392c1308c0a809f01a4074802e8003003c02780b100d200bc073800080d3003c02780b100ed00060078053009e02c4033802f00022f040a28c2280a7013c15c8024809f00940078e4b009e00bc01584ec809f0194027802f005603e2027c02b00d100be0078025005e2594015800f004a00bc7748b5916c200de12f8e4b16a100be007802b005e0a84033805315c201340008b210752013c59583a51fd21cbc3a787290e2635cc4d58405004a15e40a6842d1a1a387c38084a715e20f7423d85eb06c609d4267806a805f003c01b802e809f00942bc84a100c20ce4017403781622c52017cae1005700940078e4b005600bc0328407004a01840008c6b18a640043948d73188a0e74639402b805e00ac032819f004a018402784e1064e311420a82e9071e31cc1d18036809f00940308c2a805f00bc036802b00ca101c000804f04c202445ff404f880e000460f8f7f184d00be037827700ca013c017806d0056101c03884170e521cbc38986eb04be310419782ab03e6387a038c4d91dad01be032802b00da013c2038c2720021ca460d8d73073a30b2017c04f161200bc13b800f007201b4032840718161364800872f0e4e1cc43758c8b0db22fe464f838f02a6011415581b1044a03dc03883c70371013e015804f00de097c03a406d80560194039808900da0984073406d80e601b4044c0730056000424a804e80e70094032808900e609dc015819f09c20c9c174825f188e0e8c19784dd02f6257c39786eb03e20aaa044c02500562c24032819f17f2022404d8b8c8113019406a8c1080e700ac032802f004a306c0cf84e1064e0ba416f8c2d07460cbc01bc4dd12bd00be5f8802b80ca101c0128061005600bc01b8031035631ac0398037805e003c0128ee900c22cba017c02b00ca101c0178089006e027c0d58c6d029e310204fc02f001e00947748b2b080e019480087291ae6003c0128ee900562cc41ce8b1a811300bc0158065080e0224048c0310356302a044c00f004a3ba4584402f805e01ce015803100ca101c214802507fa003c774819f0af2128426a84dd14960c9c15985b71a86037c2818e710caa177c221823f02cd01b60488064805f00941fe800f1dd201942bc84a113622cc42db8ee301be143c2818b1b0caa177c06a8443047e2bc2015c0650056013c01784070852000426e8c54809f00045ff402b801e0094774806c804b003c012804f14322dc404f8407004a013c0398031035631a42038073001e00ac1508067009e027c03e861f006200942508481011200ec1248a4109c23c5c1af80451a560524646869f02e6322c3ac84a8813f0094007804f14322dc404480730176027c0128c43001e0924203804f18d213640a99001085a00d439483230e2603dc1dc879b09e236c204fc00f009e286401582a107fe078c1b280e281130094044802a80e7003c05f802b80560094614402b801e013c50c802516e20094027802b013e0524203803118e213747b7402b801e00ac1e98073017500ae0128c290056027c007804f143200945b8814900fa000407a840318d212d45d68c71075a0ab463740f5801e013c01281490942) (ReplayFast.packedGroup 6 0x56423480f68097194c3b68d7d024218142488ce30cc222fc46e81a31191009e2b08cb103920544328846900ee090c03c400399623f4c21c842701fe320402081c9081238240018225055e009c0ec8e071b463bd2013c02701f6017434b8c8b04da367c03781730095000e2828e0901fe072424680eb011a009c07d809301c2000c06382df010601bc7038da3067e079c12c813105060adc0c98da10849024e27885611fb21af2046ce090196072202bc4f10392054c32882430a2e35f416e82e505f20bdc02b81f9053215fc063817b03521daa03cc2170ed901c60d38055805a050c02a807100f20b3407b81f101d101e601682cd00863c6c2db82fd09e207240a980f702b203ec11e405b880234b42d680870022016a038c05501f203dc0218ee90392017e12f80e880b7047c0614055808600b4075849300a3022c753816b197200fc2b68cc120ae078c028801d05020abc0918e9300420be402b40519dd20142025c1cd1c0d01161008302805b004c07a8029805203a402580eb09ca011405c802d1fce04aa016c4e5017203ac022804b005a00a412a8143039211a408d8cb707c20f940e583e7007e19442b081d5042e09ca025c47d02861024016802904aa01e40a081c9136e0f1c079842d07523d3c32784a5093a1d1427886f90abe158418e84011d79011605c818502be2ac4236838308a900a61508067005a03ac07c810700f2022c2048d090d5a1c4c71e8e1f09e2011407b8263034e1004014810d08fa05041024045808a084c18e4045807e0a840e2402d82b2004c07a8e212046016c0218f1b204606ac107802c8087004c07a402d9c420672014c15f1a5e0de2009c013003309940e4401381d6041c00980190599004e01482c1041603a4695869f1916102402180f71986415c0f1827505060cdc0498c3b008a03e4073810d0076004c0104029805205640d38271008634ac351804b034e09bc0028da9029200b4045805509ea017c00580e880bf0ecc0cc80e101ca1c7c07e901280ab010c69586a70ede012c0d383a90d52076c68286a30e2a0c1c01683b908560014204869f191632240a481990e3a1bfc75c862d00aa0234163811708fd015604a817708fd012e2048d2b0d3e322c04982750582010c104819d035e0724025826b0355012e12783d303a61b5402a8cc109e2141c28b83091b4634140fa817e8087010c075801900e21a7c645804b01f606fc6848138809700a402180710d3e322c02586a30d36011c02c802d00be035c02380710d3e322c0758c9f020d012e0258d09032d01c602180191a5604ba021c043005206d40218029003201f40458059017a0bb40594043803201f40458059017a082402181a105da0402021c2090116002c00c807d00b202f40758d2b0d3e322c0e4826b0086102467e827501ee330c18e404383ba0bb403840298052055c73280f8805303ac0c18043005201c4130818a8053060c021802904160242014c01902ae060c09780fb0086011c64f80290d5a1a847b48e3900e9010e0c1815701d6010a0c1ce3f02af08240d3413f879a0fb41f38e2d077e18f468d40ff88662f4200cc1c904120064132813f04d603fa09fc019041209ac71f8e09035503fe0ce89f50121006607f815902ae022c00c8059027e050c204819d063a09dc4c841578116006402c813f028609a45f680d70306061c0f582a503f503fe0a18409003203fc7b4869f191633f40ab8e45036b082c04f415781fe006468284f11ed21a8c1d4814308121a7c6458cfd04ea342464481571c6e05cc0758047005a01e407484e50b6e42ac2b681b520fa0434762845481ff05641d4814308120064023802d00f203bc07f81c91f5a1a7c645868b19fa077c73c41fb9f5a07220a1c0eb020d012e0258142839b17142e9833f046d06d60648dfd1b2a1a3a0bec1571375006600c80f8813302c404c413b816203e2092c16b072a07fa075c061034e082409280f500960104075806701160bfc073909a824b012c4a180eb09ca16d4187909b01e9041633782a111f20f342da8e9f1c0e3c142ad40eb80c2069c075845300960414025812501ce070484d412582fa03ac0308125038601ac0dc8177027606da0bec04b03f603d2082c1b313c60412092c04b036a06040e6817d213503ae0e480eb00c209c40d340eb80960a8447c80eb0366041684d81ba81d7041409280eb0096124c4a482a111f2012c07c83d903aa426a092c0eb00960fec205812481d7081c04580bd00c2070c0828493029a03aa103c04b1dd603d2082c04b054223e408281b588160cc402541058302073484d40eb82e2081c0e440b59b92311a025c06102b2069c02584531706082c07b404b842a03ac025821901ea0a8412a81b5085a16d4272830f020a043407180f708fa050432580b48433011c16680fb0432053421685b50486038c26d8eff043a1d241eb8da9093e0d84001421d8c96136c77f90a70e8a0e2c6458e29058503ae07580ee820b139405c85b50816090c65b8e2321020b1408283e5203a0a22025c0f900960562047c3a30cbe24a2025c04b011e069c22981a708320b4469586a51952052407780e3085a3bfa047c04b011e114c0d3404b8096086e10a81a6843303dc23481c8842f13c414c421581d2084e13381c881d7092c07a404b811e2e0c07580b70072))) (q (q (ReplayFast.packedGroup 6 0xc6b0809a80230e1c052400f880203bc00782cc8017042c06b893f031100160e4800b004e00540028089002602ec00883ff123500460058019002602ec0088159000a022401381d7013100660058013017600140448e55004d004e0088159000a002c04481d9004e0a84067804904ca06f2008c00b000a022400a83f71e6e002c21a8014801700440058019086a0092008c00b000a004401d804d003207dc0f180208023002c0588091002602a40084013801602c4048802d0023099403940058026006c0158027000a0ae401380cf0021006e009813b004d004e00580051a16056450c8965005500160098015001602c400280a90035001600a802d04d60012016c00b033e390c005839f02d6286482f8158800b0064213800b009a390c70082df006606e40b98004805705d400580b1003711d412f806a801f000c0ac800f0036018c74a401b82b2003c015801b019e04f40d3402b801e0564083800300c2124c50c80cf002a069c01580f5032a3632015c0fb085a09bc682833b06c203da00dc40d0205003e0868493005600540ac801b0032109c007803508fa3d8c3bc8f830d460694106400f82b2124c0158015001628641cf8169003202c400d840d092615b411884890cce003c0db83a31b860722015c47d0926006c0ac802b01e239a427886bb1b521a943a48f47094a191c00180f50a420344067402b885a0562010c41b0041000e0018030804f000c0174019804e006400580b100ce00dc0b84025868a056200cc0270032002c058806703760094036802b00b207240a5838f006e004c2168925005a01cc16f82e3122500b6005802700320094016806c806f002c0138019004a0d140364019803200aa016ce4b143100ae00580b1004a065c50c802b1c960242015c00b0162009c23a806a804f002c01389651431009e012800b028a013401c82a911a900960698e27001602c47328025012206ac1348072804b002c0588e65004a01ac13181c2804b399400580b104c209bc0ce400fa12a01aa005c003004e00940e480030016099c007402984da0722013c0030392002c01b800e8017000c013802b005200940058dd30181002e001800b00a6009c105802a8017000c0a780030052009401d824100c2009c01585b70a26002c33681e1078e079481d40298006009c104802a804f000c01380531dd200940e480b700521b2c0274029800611a4658814e804f000c06d804f1dd200940e486511e4a02dc1208027033e012c0b54027800637ec032401f80fe148400f80f501ba043200fc77d002e0a14510401d827a041a00ac003005e00740bd8015019e06bc29081bd03e602fc0bc8098802b000c017806103da005414580bb09ca007c08786fd03920e0c12f90570111007e0018015005e1034089801f080202ac1b581fc803f00740bd80d9037a032423e8141006a10b47b4813702fa1a7c35186a5191236a4654834f02390056001802f081a036400e817b002a043c00f81250579007e06480bf029a00d421681bd1ed204dc06e86a3034a1ae200ac003005e04ec2068195091a007c00a8d55057a05c200fc003005e12342068f7b057a031200ec003005e04ec05d801d037a3b3c001802f027600740de80bb13ea0984044401d800601041fd802f081a07640f68f0e8037053409a81188027004c0c4800301b202c402740138006036402780130542033c0bf815504d2115c0c04013803225940c040119dce0562001c1c90006099c008400381c603a402180031bea1b2c16680f9039203ec001804307fe00440a183930296004c086816304da362407b401382ee36fc1f840118086004c0d380110007000c07740118392017c7a0801d0022058c0d980eb05420b0420085b704ba16242c585030036073a008c01d1e820a8416081b3002213841bb40118802021c69680111721006e00d801e803b022c00e81eb1e36058c2008fe7023e006c0f4801f01a2037c1938904803f0a841608f411dd2195c32a84ad096207d42ef830b05f60444238401d8392052c16f8f41080207ac69680870022016c0f78e77056e2452009c0f7034e03ac0018013011600740c081c700d20ff42b6801f004e00a4289858c804f139c661905706fe078c2ec82d90a16009c6ff8473043e058415b82b51bd9007e0018013003a06040758cc30116007c16c845108e5007e00e80130006060403481c70052138400f40298ada195c32a8fc90bbe33dc5e8401fa0ae0ff4688801f067e059a00ec029197200fc075808b005a02e400e402d81d60142014c03f01d6022c01480db003900a601f90071d4e059465c84010116025c061401f99ee10bc67b851d003d009e2e98575142d00262bc82a1033e124c32f83a3065e375c05a4007891618f411840038006010a002c45904ad000e01482cd0286000c00280708007043401681c9059a000c0388007001205ec01a842d08d2022401f81e30486080c278804501a900260168039016e009c0a14007859a000c03880590286158401681c90116017401f81e30486015c101400380e20724328802d1dd60b340a982a10582050c1e680f9008e000a002c005000e1024004800588fa1584204809d03b600143669068805b015410d4009801238d2013c02d008601c4013857909260724040865100de090c025406f80860724658805d80e2) (ReplayFast.packedGroup 5 0xc0b581ad0019002600380090016007c0168003002a0042004c003001205fc00f8017014d002600b801f0012070c00380131f7e0682004c017000e00b4004801e802f32c401a4003806213842408007004a00bc00b8023006a000c0b387768063005c7738034804b005c0128f8902b100be00b802502b20fdc017843500620efa01ac02502b100ce01180050375008e02c802280630f3c07c402f807a03e200cc01901f100460cf8010805b04b400f402b801e091a014c00f1a9d004e00281a08007004c001400d801a023a013c94500050096001800d019d008e00680c4804300341d1401f801a03a200ec0ab0005006e0ca8002803302a40014011801a0e8c178816c801b001c15082c1001a0b34008807d003a000c19c801a801b16d4001840d001a125a008c01901e900360038011001a0a84160801f000600440d382cd001a007405680cd005203da00fc339000500462358002801b000c0ca848d003e01846c68011000606541478c83001a0a84160848d081a353c01085b501fe04fc2d5815d0209007e001801f0a420074166401f803e000a00ec003003a069a010c00305f20c140c88a30803f0b3400dc01f01dd005e15c8002802b000c00381710e1100462018354800f000c783840d002a0e0c00380ab0142004400b863d04b5001e07a905101d23c1c8288007003600541c1826120ae03da00dc0cf02b63f440cb40079e0e414427280150c2e07040c6840d0036174c24580070c7a19c4745901d0b7210ec66d82f70a620eea00dcf07002a0e0c30b81c10cea35241c3800d002e3e0471640159e0e414400a85b9001603d4783818d09ca006c82880150b721154206807b04c203da00dd05101d1005682880e912761e0400a801b004208a407b401b831a139422a802300360282011c4e51cae122c0c684cd014611540e0818f20a2008c2728e57031a11540e083f315660aec2c44023819e2c9a010c93b031a139426684451cae122c55990510f020704206819f004640940108335065a02bc07140239296254c4ac802312ae33644a7802703621d4c3c38efd0049009e33e80259d122552011c67902521d440d84021822a0c3200dc00d01560212009cdcb07061bf2008c67503360042007c40d0005002e007897f0016067c2b680030802103415981250461002e00182910a4215b46d98965001e3c6c0e48401002602ac6a9837b010a021c15381d1024e07f4011813304b60a5427885cd0baa3cfc19b8e330a82150c23b84d50036097c0cb800b085a062200dc09f02361b1403a40138392000c29082110271003e0098f1b0006358400740198a42000a009c0030a42)) (q (ReplayFast.packedGroup 2 0x3600380328003000c007801f03920e44006800102de24a4327826503010036001801f03920e44004801d001603b40b5800d002219340bf400f800e006c009848d0052009c0078009000a008c005802b1b4a00d408480ff028d004e0048013000b001400440138046002c1fd8034800b001400c802c8023) (ReplayFast.packedGroup 1 0xe3000201f4004800700460012000c0030002197c004800b0019000600380210001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25783 : (runProg 6 (evenMask 217) (s25783,get4 s25783 0) p25783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h22 h35 h38 h47 h56 h74 h85 h94 h99 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s25783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4232,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z931 u86 86),Z6396,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1941 101),(R Z7523 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z4596,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u85 Z1175 85),Z6773,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u111 (R u101 Z2304 101) 111),Z3274⟩,⟨⟨(R Z590 u44 44),Z5076,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1385 91),Z6940,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2567 u52 52),Z3591⟩,⟨⟨Z751,(R Z5870 u56 56),Z751,Z751⟩,⟨(R u91 Z1591 91),(R Z7172 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2781,Z3854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z982 91),(R Z6521 u94 94),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2100 121),(R Z7644 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z348 u69 69),Z4676,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1201,(R Z6798 u104 104),Z1201,Z1201⟩,(R Z2351 u38 38),Z3373⟩,⟨⟨Z647,Z5136,Z647,Z647⟩,⟨(R u27 Z1403 27),(R (R Z6992 u35 35) u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2587,Z3661⟩,⟨⟨Z778,Z6018,Z778,Z778⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7351 u94 94),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2841,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4460,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R (R Z6592 u35 35) u99 99),Z1027,Z1027⟩,⟨(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z7699 u35 35) u94 94) u99 99),(R (R (R Z2195 u35 35) u44 44) u47 47),(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z403 u104 104),(R Z4755 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1248 u86 86),(R Z6840 u104 104),(R Z1248 u86 86),(R Z1248 u86 86)⟩,(R u111 Z2412 111),Z3432⟩,⟨⟨(R u10 Z678 10),Z5180,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1496 u94 94),Z7058,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u116 Z2684 116),Z3724⟩,⟨⟨Z814,Z6130,Z814,Z814⟩,⟨Z1761,Z7424,Z1761,Z1761⟩,(R u57 Z2929 57),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4532,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u22 Z1107 22),(R Z6723 u104 104),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u108 Z2264 108),(R (R (R Z7770 u35 35) u99 99) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u10 Z481 10),(R Z4866 u8 8),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1329,(R (R Z6892 u35 35) u99 99),Z1329,Z1329⟩,(R u111 (R u108 Z2462 108) 111),Z3512⟩,⟨⟨Z701,Z5616,Z701,Z701⟩,⟨Z1519,(R (R (R Z7119 u35 35) u94 94) u99 99),Z1519,Z1519⟩,(R u37 Z2703 37),Z3786⟩,⟨⟨(R u65 Z859 65),(R (R Z6316 u35 35) u99 99),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1889 101),(R (R Z7459 u35 35) u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2946,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4268,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z935 u86 86),(R (R Z6459 u35 35) u99 99),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1974 37),(R (R (R Z7531 u35 35) u99 99) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2998⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4612,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨Z1181,Z6779,Z1181,Z1181⟩,(R u111 (R u101 Z2313 101) 111),Z3283⟩,⟨⟨Z608,Z5086,Z608,Z608⟩,⟨(R u91 Z1390 91),(R (R Z6950 u35 35) u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2573,Z3613⟩,⟨⟨(R u111 Z757 111),Z5966,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u91 Z1598 91),Z7301,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2802 u86 86),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4400,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R (R Z6534 u35 35) u99 99),Z1001,Z1001⟩,⟨(R u10 Z2124 10),(R (R Z7657 u35 35) u99 99),(R u10 Z2124 10),(R u10 Z2124 10)⟩,Z3105⟩,⟨⟨Z380,Z4692,Z380,Z380⟩,⟨(R u22 Z1212 22),(R Z6805 u128 128),(R u22 Z1212 22),(R u22 Z1212 22)⟩,Z2367,Z3380⟩,⟨⟨(R Z665 u69 69),Z5146,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1423 91),(R (R (R Z7001 u35 35) u99 99) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2618 u35 35) u52 52),Z3690⟩,⟨⟨(R Z798 u8 8),Z6062,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7362 u35 35) u99 99) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2855,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4476,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1031 116),(R (R (R Z6598 u35 35) u99 99) u128 128),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z2251 108),(R Z7720 u94 94),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3160⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4782 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1252,(R (R Z6853 u35 35) u99 99),Z1252,Z1252⟩,(R u111 Z2429 111),Z3445⟩,⟨⟨(R u10 Z682 10),Z5192,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1504,(R Z7074 u104 104),Z1504,Z1504⟩,(R u116 Z2688 116),Z3745⟩,⟨⟨Z818,(R Z6252 u94 94),Z818,Z818⟩,⟨Z1831,Z7431,Z1831,Z1831⟩,(R u121 Z2933 121),Z4080⟩⟩,⟨⟨⟨Z185,Z4548,Z185,Z185⟩,⟨(R u22 Z1111 22),(R Z6730 u128 128),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u108 Z2268 108),(R (R Z7784 u35 35) u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3220⟩,⟨⟨(R u27 Z518 27),(R Z4892 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1358 u74 74) u94 94),(R Z6900 u128 128),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,(R u57 Z2490 57),Z3539⟩,⟨⟨(R Z719 u74 74),(R Z5648 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1559 27),(R Z7129 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2732 101),Z3811⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z6357 u94 94),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1894 101),(R Z7466 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2950 57),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4284,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),(R Z6463 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R (R Z7538 u35 35) u99 99) u128 128),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z322 u8 8),(R Z4636 u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1186 85),(R Z6785 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u101 Z2322 101),Z3327⟩,⟨⟨(R Z612 u74 74),Z5116,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1395 27),(R Z6971 u94 94),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u116 Z2579 116),Z3632⟩,⟨⟨Z761,(R Z5987 u94 94),Z761,Z761⟩,⟨Z1621,(R Z7332 u94 94),Z1621,Z1621⟩,Z2806,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4416,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u52 52),Z6546,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z2144 108),(R Z7664 u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z385,(R Z4712 u56 56),Z385,Z385⟩,⟨Z1234,Z6823,Z1234,Z1234⟩,Z2374,Z3386⟩,⟨⟨(R Z670 u69 69),Z5162,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1427 91),(R (R (R Z7008 u35 35) u99 99) u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2646 u99 99),Z3696⟩,⟨⟨(R Z803 u8 8),(R (R Z6068 u35 35) u99 99),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1712,(R (R (R Z7369 u35 35) u99 99) u128 128),Z1712,Z1712⟩,(R u116 Z2886 116),(R Z4015 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4500 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1035 116),(R Z6618 u104 104),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z2255 108),(R (R Z7738 u35 35) u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3178⟩,⟨⟨(R u10 Z460 10),(R Z4829 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6860 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u111 Z2433 111),Z3465⟩,⟨⟨Z686,Z5381,Z686,Z686⟩,⟨(R u22 Z1508 22),(R (R Z7086 u35 35) u99 99),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u116 Z2692 116),Z3758⟩,⟨⟨Z822,(R Z6264 u104 104),Z822,Z822⟩,⟨(R u116 Z1860 116),(R Z7441 u94 94),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2937 121),Z4100⟩⟩,⟨⟨⟨Z191,Z4564,Z191,Z191⟩,⟨(R u22 Z1115 22),(R Z6740 u104 104),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u108 Z2272 108),(R (R (R Z7795 u35 35) u99 99) u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u111 Z3253 111)⟩,⟨⟨(R u91 Z548 91),(R (R Z4900 u8 8) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),(R (R Z6923 u35 35) u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2541,Z3569⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5747 u56 56),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u27 Z1566 27),(R (R Z7142 u35 35) u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2740 101),Z3817⟩,⟨⟨(R u22 Z894 22),Z6362,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u101 Z1899 101),(R (R Z7503 u35 35) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2954 57),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4300 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z967 91),(R (R (R Z6498 u35 35) u94 94) u99 99),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7633 u94 94),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z334,(R Z4660 u56 56),Z334,Z334⟩,⟨(R u85 Z1190 85),(R Z6792 u128 128),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2341,Z3352⟩,⟨⟨Z640,Z5129,Z640,Z640⟩,⟨(R u27 Z1399 27),(R Z6982 u94 94),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2583 116),Z3639⟩,⟨⟨(R u111 Z768 111),(R (R Z5996 u35 35) u99 99),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1640,(R Z7343 u94 94),Z1640,Z1640⟩,(R Z2830 u56 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1021,(R (R Z6577 u35 35) u99 99),Z1021,Z1021⟩,⟨(R u108 Z2157 108),(R Z7691 u94 94),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z393,Z4728,Z393,Z393⟩,⟨Z1244,(R Z6833 u94 94),Z1244,Z1244⟩,Z2379,Z3415⟩,⟨⟨Z674,Z5175,Z674,Z674⟩,⟨(R Z1469 u21 21),Z7024,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u116 Z2678 116),Z3716⟩,⟨⟨Z809,(R Z6098 u128 128),Z809,Z809⟩,⟨(R Z1737 u38 38),Z7401,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2909 u104 104) u128 128),(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z141,Z4516,Z141,Z141⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z6716,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u108 Z2260 108),(R Z7745 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u10 Z472 10),(R Z4836 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6873 u128 128),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2450,Z3475⟩,⟨⟨(R u10 Z690 10),(R Z5414 u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1513,(R (R Z7109 u35 35) u99 99),Z1513,Z1513⟩,(R u116 Z2697 116),Z3776⟩,⟨⟨Z827,(R Z6306 u94 94),Z827,Z827⟩,⟨(R u37 Z1881 37),Z7450,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2942 121),Z4120⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4580,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1167,(R Z6747 u128 128),Z1167,Z1167⟩,Z2276,Z3267⟩,⟨⟨Z570,(R Z4933 u56 56),Z570,Z570⟩,⟨(R u91 Z1381 91),(R Z6935 u94 94),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2562 u52 52),Z3575⟩,⟨⟨Z727,(R Z5785 u56 56),Z727,Z727⟩,⟨(R u91 Z1584 91),(R Z7149 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2753,Z3830⟩,⟨⟨Z918,(R Z6370 u104 104),Z918,Z918⟩,⟨(R u101 Z1937 101),(R (R (R Z7513 u35 35) u94 94) u99 99),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2975 121),Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4240 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z932 u86 86),(R Z6398 u128 128),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1957 u104 104),Z7525,(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z295 u69 69),Z4600,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1176 85),Z6776,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2307 101),Z3276⟩,⟨⟨Z596,Z5079,Z596,Z596⟩,⟨(R u91 Z1387 91),Z6944,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2568 116),Z3593⟩,⟨⟨Z752,(R Z5911 u94 94),Z752,Z752⟩,⟨(R u91 Z1592 91),(R Z7296 u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2790,Z3858⟩⟩,⟨⟨⟨Z35,Z4384,Z35,Z35⟩,⟨Z985,(R Z6523 u94 94),Z985,Z985⟩,⟨(R u121 Z2109 121),Z7646,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z349 u69 69),(R Z4680 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u22 Z1202 22),Z6800,(R u22 Z1202 22),(R u22 Z1202 22)⟩,(R Z2353 u38 38),Z3375⟩,⟨⟨Z650,Z5138,Z650,Z650⟩,⟨(R u27 Z1404 27),(R Z6993 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2592,Z3663⟩,⟨⟨Z783,Z6030,Z783,Z783⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z7353 u35 35) u99 99),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2850,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4464,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1028 116),(R (R Z6593 u35 35) u99 99),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R (R (R Z7702 u35 35) u94 94) u99 99),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z404 u104 104),(R Z4757 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1249 u86 86),(R Z6847 u128 128),(R Z1249 u86 86),(R Z1249 u86 86)⟩,(R u111 Z2414 111),Z3434⟩,⟨⟨Z679,Z5181,Z679,Z679⟩,⟨Z1501,(R (R Z7059 u35 35) u99 99),Z1501,Z1501⟩,(R u116 Z2685 116),Z3733⟩,⟨⟨Z815,(R (R Z6134 u35 35) u99 99),Z815,Z815⟩,⟨Z1762,(R (R Z7425 u35 35) u99 99),Z1762,Z1762⟩,(R u121 Z2930 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4536,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u22 Z1108 22),Z6725,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u108 Z2265 108),(R (R (R Z7773 u35 35) u99 99) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u10 Z482 10),(R Z4867 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z6893 u104 104),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,(R u111 Z2465 111),Z3515⟩,⟨⟨Z706,(R Z5634 u56 56),Z706,Z706⟩,⟨(R u22 Z1520 22),(R Z7122 u94 94),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u37 Z2712 37),Z3789⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6318 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 Z1890 101),(R (R (R Z7460 u35 35) u99 99) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2947 57),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4272,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R (R Z6460 u35 35) u99 99),Z936,Z936⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z7533 u35 35) u99 99),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,Z2999⟩,⟨⟨Z300,Z4616,Z300,Z300⟩,⟨Z1182,Z6781,Z1182,Z1182⟩,(R u111 (R u101 Z2316 101) 111),Z3317⟩,⟨⟨(R u108 Z609 108),Z5109,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1392 91),(R Z6951 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2574,Z3614⟩,⟨⟨Z758,Z5974,Z758,Z758⟩,⟨Z1606,Z7310,Z1606,Z1606⟩,(R Z2803 u86 86),Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4404,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,(R (R Z6536 u35 35) u99 99),Z1003,Z1003⟩,⟨(R u10 Z2126 10),(R (R Z7658 u35 35) u99 99),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u57 Z3106 57)⟩,⟨⟨Z381,(R Z4696 u56 56),Z381,Z381⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6818 u94 94),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2368,Z3382⟩,⟨⟨(R Z666 u69 69),Z5147,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1424 91),(R (R Z7003 u35 35) u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2619 u35 35) u52 52),Z3691⟩,⟨⟨(R Z799 u8 8),(R (R Z6065 u35 35) u99 99),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7364 u35 35) u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2856,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4480,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1032,(R (R (R Z6600 u35 35) u99 99) u128 128),Z1032,Z1032⟩,⟨(R u108 Z2252 108),(R Z7721 u94 94),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3172⟩,⟨⟨(R u65 Z443 65),(R (R Z4795 u8 8) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1253 u86 86),(R (R Z6854 u35 35) u99 99),(R Z1253 u86 86),(R Z1253 u86 86)⟩,(R u111 Z2430 111),Z3446⟩,⟨⟨(R u10 Z683 10),(R Z5204 u56 56),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u22 Z1505 22),Z7076,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u116 Z2689 116),Z3746⟩,⟨⟨Z819,Z6254,Z819,Z819⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R Z7434 u94 94),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,(R u121 Z2934 121),Z4084⟩⟩,⟨⟨⟨Z186,Z4552,Z186,Z186⟩,⟨(R u22 Z1112 22),Z6732,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u108 Z2269 108),(R (R Z7785 u35 35) u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3233⟩,⟨⟨(R u27 Z522 27),(R Z4896 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1364 27),Z6917,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u57 Z2497 57),Z3550⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5671,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u27 Z1560 27),(R Z7136 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2734 101),Z3813⟩,⟨⟨Z883,(R Z6359 u94 94),Z883,Z883⟩,⟨(R u101 Z1895 101),(R Z7488 u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2951 57),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4288,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z947 27),(R Z6464 u104 104),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z7540 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z323 u8 8),Z4644,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1187 85),Z6787,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2329,Z3339⟩,⟨⟨Z618,Z5118,Z618,Z618⟩,⟨(R u27 Z1396 27),Z6972,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u116 Z2580 116),Z3633⟩,⟨⟨(R u111 Z763 111),(R Z5988 u94 94),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1622,(R (R Z7334 u35 35) u99 99),Z1622,Z1622⟩,Z2824,Z3868⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4424,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1016,Z6558,Z1016,Z1016⟩,⟨(R u108 Z2145 108),(R Z7665 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z387,(R Z4716 u56 56),Z387,Z387⟩,⟨Z1235,Z6827,Z1235,Z1235⟩,Z2376,Z3390⟩,⟨⟨Z671,Z5163,Z671,Z671⟩,⟨(R u91 Z1428 91),(R Z7010 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2674 116),Z3708⟩,⟨⟨Z804,(R Z6070 u104 104),Z804,Z804⟩,⟨Z1726,(R Z7371 u104 104),Z1726,Z1726⟩,Z2889,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4504,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,(R Z6620 u104 104),Z1036,Z1036⟩,⟨(R u108 Z2256 108),(R (R Z7739 u35 35) u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3183⟩,⟨⟨(R u10 Z463 10),(R Z4831 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6862 u104 104) u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u111 Z2434 111),Z3469⟩,⟨⟨Z687,(R Z5399 u56 56),Z687,Z687⟩,⟨(R u22 Z1509 22),(R Z7087 u104 104),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u116 Z2694 116),Z3760⟩,⟨⟨Z823,Z6270,Z823,Z823⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7442 u94 94),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2939 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨Z192,Z4568,Z192,Z192⟩,⟨(R u22 (R Z1117 u21 21) 22),Z6742,(R u22 (R Z1117 u21 21) 22),(R u22 (R Z1117 u21 21) 22)⟩,⟨(R u108 Z2273 108),(R (R (R Z7796 u35 35) u99 99) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u91 Z557 91),(R Z4901 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),(R Z6924 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2547,Z3570⟩,⟨⟨Z724,(R Z5749 u56 56),Z724,Z724⟩,⟨(R u27 Z1570 27),(R (R Z7143 u35 35) u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3818⟩,⟨⟨(R u22 Z896 22),(R (R Z6365 u35 35) u99 99),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u101 Z1901 101),(R Z7504 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2955 57),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),(R (R (R Z6500 u35 35) u94 94) u99 99),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z2067 57),(R (R (R Z7634 u35 35) u94 94) u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z335,Z4664,Z335,Z335⟩,⟨Z1193,Z6794,Z1193,Z1193⟩,Z2345,Z3353⟩,⟨⟨Z642,Z5131,Z642,Z642⟩,⟨(R u27 Z1400 27),(R (R (R Z6983 u35 35) u94 94) u99 99),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2584,Z3641⟩,⟨⟨(R u111 Z770 111),(R Z5998 u104 104),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1649,(R (R (R Z7344 u35 35) u94 94) u99 99),Z1649,Z1649⟩,(R Z2831 u56 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4444,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1022 116),(R (R Z6578 u35 35) u99 99),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z2168 u74 74),(R Z7694 u94 94),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z3138 121)⟩,⟨⟨Z396,Z4732,Z396,Z396⟩,⟨Z1245,(R Z6836 u94 94),Z1245,Z1245⟩,Z2380,Z3417⟩,⟨⟨Z675,Z5176,Z675,Z675⟩,⟨Z1470,Z7025,Z1470,Z1470⟩,(R u116 Z2679 116),Z3719⟩,⟨⟨Z811,Z6114,Z811,Z811⟩,⟨Z1755,(R (R Z7402 u35 35) u99 99),Z1755,Z1755⟩,(R u57 Z2915 57),(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z161,Z4520,Z161,Z161⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z6717,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u108 Z2261 108),(R Z7746 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u10 Z475 10),(R (R Z4855 u8 8) u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6881,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2451,Z3508⟩,⟨⟨Z691,Z5550,Z691,Z691⟩,⟨(R u22 Z1514 22),(R Z7110 u104 104),(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u116 Z2698 116),Z3780⟩,⟨⟨Z828,(R (R Z6313 u35 35) u99 99),Z828,Z828⟩,⟨(R u37 Z1885 37),(R (R (R Z7453 u35 35) u99 99) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2943 121),Z4124⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4584,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1168,(R Z6768 u94 94),Z1168,Z1168⟩,(R u37 Z2281 37),Z3268⟩,⟨⟨(R u10 Z576 10),Z5020,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1382 91),Z6936,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2563 u52 52),Z3578⟩,⟨⟨Z729,(R Z5847 u56 56),Z729,Z729⟩,⟨(R u91 Z1585 91),Z7160,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u22 Z2760 22),Z3833⟩,⟨⟨Z924,(R Z6372 u104 104),Z924,Z924⟩,⟨(R u101 Z1938 101),(R Z7519 u94 94),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2976 121),Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4248,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,(R (R Z6457 u35 35) u99 99),Z933,Z933⟩,⟨(R u37 Z1961 37),Z7529,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4604,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u85 Z1177 85),Z6777,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 Z2310 101),Z3277⟩,⟨⟨(R u108 Z598 108),Z5081,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1388 91),(R Z6948 u94 94),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2570 116),Z3595⟩,⟨⟨(R u111 Z754 111),Z5954,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1596 91),(R (R Z7298 u35 35) u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2800,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4388,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z6526 u94 94),Z989,Z989⟩,⟨Z2112,(R (R (R Z7652 u35 35) u99 99) u104 104),Z2112,Z2112⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R Z350 u69 69),Z4684,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u22 Z1203 22),Z6803,(R u22 Z1203 22),(R u22 Z1203 22)⟩,(R Z2354 u38 38),Z3376⟩,⟨⟨Z654,Z5139,Z654,Z654⟩,⟨(R u91 Z1421 91),Z6995,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2615 u35 35) u52 52),Z3670⟩,⟨⟨Z784,Z6046,Z784,Z784⟩,⟨(R Z1657 u128 128),Z7356,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2853,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z88,Z4468,Z88,Z88⟩,⟨Z1029,(R (R Z6594 u35 35) u99 99),Z1029,Z1029⟩,⟨(R u111 (R u108 Z2203 108) 111),(R (R (R Z7703 u35 35) u94 94) u99 99),(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3155⟩,⟨⟨(R Z405 u104 104),(R Z4761 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1250 u86 86),(R (R (R Z6848 u35 35) u99 99) u104 104),(R Z1250 u86 86),(R Z1250 u86 86)⟩,(R u111 Z2418 111),Z3441⟩,⟨⟨Z680,Z5182,Z680,Z680⟩,⟨(R u22 Z1502 22),(R Z7071 u94 94),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u116 Z2686 116),Z3742⟩,⟨⟨Z816,(R (R Z6136 u35 35) u99 99),Z816,Z816⟩,⟨Z1763,(R Z7426 u104 104),Z1763,Z1763⟩,(R u121 Z2931 121),Z4052⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4540 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u22 Z1109 22),Z6728,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u108 Z2266 108),(R (R (R Z7774 u35 35) u99 99) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3211⟩,⟨⟨(R u10 Z484 10),(R (R Z4885 u8 8) u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R (R Z1356 u74 74) u94 94),Z6895,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,(R u111 (R u108 Z2468 108) 111),Z3528⟩,⟨⟨Z712,(R Z5639 u56 56),Z712,Z712⟩,⟨(R u27 Z1554 27),(R Z7126 u94 94),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2714 37),Z3792⟩,⟨⟨(R u65 Z866 65),(R Z6320 u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1891 101),(R Z7462 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2948 57),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4276,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z938 27),(R Z6461 u104 104),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u111 (R u101 Z1999 101) 111),(R (R Z7536 u35 35) u99 99),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z317,Z4620,Z317,Z317⟩,⟨Z1183,(R Z6782 u94 94),Z1183,Z1183⟩,(R u111 (R u101 Z2317 101) 111),Z3319⟩,⟨⟨(R u108 Z610 108),(R Z5111 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1393 91),Z6953,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2577,Z3616⟩,⟨⟨(R u111 Z759 111),(R Z5985 u94 94),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1609,(R (R Z7311 u35 35) u99 99),Z1609,Z1609⟩,(R Z2804 u86 86),Z3863⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z4408 u56 56),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1011 u52 52),(R Z6538 u104 104),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u10 Z2135 10),(R (R (R Z7659 u35 35) u99 99) u128 128),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u57 Z3111 57)⟩,⟨⟨Z382,Z4700,Z382,Z382⟩,⟨Z1232,(R (R Z6820 u35 35) u99 99),Z1232,Z1232⟩,Z2371,Z3384⟩,⟨⟨(R Z668 u69 69),Z5156,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1425 91),(R (R Z7006 u35 35) u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2621 116),Z3692⟩,⟨⟨(R Z801 u8 8),(R (R Z6066 u35 35) u99 99),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7367 u35 35) u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2857,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1033 116),(R Z6606 u104 104),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z2253 108),(R (R (R Z7733 u35 35) u99 99) u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3173⟩,⟨⟨(R u65 Z450 65),(R Z4797 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6855 u35 35) u99 99) u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u111 Z2431 111),Z3449⟩,⟨⟨(R u10 Z684 10),Z5276,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1506,Z7083,Z1506,Z1506⟩,(R u116 Z2690 116),Z3749⟩,⟨⟨Z820,(R (R Z6258 u35 35) u99 99),Z820,Z820⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R (R Z7435 u35 35) u94 94) u99 99),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2935 121),Z4088⟩⟩,⟨⟨⟨Z189,Z4556,Z189,Z189⟩,⟨(R u22 Z1113 22),(R Z6737 u94 94),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u108 Z2270 108),(R (R (R Z7786 u35 35) u99 99) u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3234 u47 47)⟩,⟨⟨(R u27 Z531 27),(R (R Z4898 u8 8) u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1366 27),(R Z6921 u94 94),(R u27 Z1366 27),(R u27 Z1366 27)⟩,(R u121 Z2516 121),Z3564⟩,⟨⟨(R Z721 u94 94),(R Z5694 u56 56),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1564 27),(R (R (R Z7137 u35 35) u99 99) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 (R u85 Z2736 85) 101),Z3814⟩,⟨⟨(R u22 Z884 22),(R Z6360 u94 94),(R u22 Z884 22),(R u22 Z884 22)⟩,⟨(R u101 Z1896 101),(R Z7501 u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2952 57),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z953 27),(R Z6494 u94 94),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z7543 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z324 u8 8),Z4652,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1188 85),Z6790,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2332,Z3341⟩,⟨⟨Z621,(R Z5123 u56 56),Z621,Z621⟩,⟨(R u27 Z1397 27),(R (R Z6973 u35 35) u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u116 Z2581 116),Z3635⟩,⟨⟨(R u111 Z765 111),Z5990,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1626,(R Z7335 u104 104),Z1626,Z1626⟩,(R Z2827 u56 56),Z3873⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4428,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1018,(R (R (R Z6570 u35 35) u99 99) u104 104),Z1018,Z1018⟩,⟨(R u108 Z2154 108),Z7675,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z390,(R Z4720 u56 56),Z390,Z390⟩,⟨Z1236,(R Z6829 u94 94),Z1236,Z1236⟩,Z2377,Z3412⟩,⟨⟨(R u10 Z672 10),Z5169,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1429 91),(R Z7013 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u116 Z2675 116),Z3713⟩,⟨⟨Z805,(R Z6072 u104 104),Z805,Z805⟩,⟨(R Z1734 u38 38),(R Z7374 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u116 Z2892 116),(R Z4023 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4508,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z6667,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u108 Z2258 108),(R (R (R Z7740 u35 35) u99 99) u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3192⟩,⟨⟨(R u10 Z466 10),(R Z4832 u8 8),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6871,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2435,Z3470⟩,⟨⟨(R u10 Z688 10),(R Z5412 u56 56),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1510,Z7089,Z1510,Z1510⟩,(R u116 Z2695 116),Z3763⟩,⟨⟨Z825,Z6293,Z825,Z825⟩,⟨(R u37 Z1878 37),(R (R Z7444 u35 35) u99 99),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2940 121),Z4112⟩⟩,⟨⟨⟨Z193,Z4572,Z193,Z193⟩,⟨Z1148,Z6745,Z1148,Z1148⟩,⟨(R u108 Z2274 108),(R Z7805 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z560,Z4924,Z560,Z560⟩,⟨(R u91 Z1379 91),Z6926,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2558,Z3572⟩,⟨⟨Z725,Z5760,Z725,Z725⟩,⟨(R u27 Z1572 27),(R (R (R Z7144 u35 35) u99 99) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨⟨Z898,(R (R Z6366 u35 35) u99 99),Z898,Z898⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7509,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2973 121),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z977 91),(R Z6510 u94 94),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2070 57),(R Z7640 u94 94),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3052⟩,⟨⟨Z336,Z4668,Z336,Z336⟩,⟨Z1194,(R Z6795 u94 94),Z1194,Z1194⟩,Z2348,Z3359⟩,⟨⟨Z643,Z5132,Z643,Z643⟩,⟨(R u27 Z1401 27),(R Z6986 u94 94),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2585,Z3652⟩,⟨⟨Z771,(R Z6000 u104 104),Z771,Z771⟩,⟨(R Z1653 u94 94),(R Z7347 u94 94),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2837,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4448,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1025 116),(R (R Z6580 u35 35) u99 99),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z7696 u94 94) u128 128),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z401 u104 104),(R Z4734 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1246,(R Z6837 u94 94),Z1246,Z1246⟩,Z2381,Z3418⟩,⟨⟨(R u10 Z676 10),Z5178,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1487 85),Z7054,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u116 Z2680 116),Z3721⟩,⟨⟨Z812,(R Z6126 u94 94),Z812,Z812⟩,⟨Z1759,(R Z7403 u104 104),Z1759,Z1759⟩,(R u57 Z2916 57),(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4524,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6720 u94 94),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2262 108),Z7756,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u10 Z478 10),(R Z4857 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1307,(R Z6882 u128 128),Z1307,Z1307⟩,Z2455,Z3509⟩,⟨⟨Z695,Z5587,Z695,Z695⟩,⟨Z1516,Z7116,Z1516,Z1516⟩,(R u116 Z2699 116),Z3783⟩,⟨⟨Z829,(R (R Z6314 u35 35) u99 99),Z829,Z829⟩,⟨(R u37 Z1886 37),(R (R Z7455 u35 35) u99 99),(R u37 Z1886 37),(R u37 Z1886 37)⟩,(R u121 Z2944 121),Z4128⟩⟩,⟨⟨⟨Z247,Z4588,Z247,Z247⟩,⟨(R Z1170 u21 21),(R (R Z6770 u35 35) u99 99),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u37 Z2285 37),Z3270⟩,⟨⟨(R u10 Z577 10),Z5070,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1383 91),(R (R Z6937 u35 35) u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2564 u52 52),Z3579⟩,⟨⟨(R Z747 u47 47),(R Z5849 u56 56),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1586 91),Z7161,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u22 Z2771 22),Z3835⟩,⟨⟨Z929,Z6378,Z929,Z929⟩,⟨(R u101 Z1939 101),(R Z7520 u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2977 121),Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4264,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z934 u86 86),(R (R Z6458 u35 35) u99 99),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1962 37),(R Z7530 u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z4608 u56 56),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u85 Z1178 85),(R Z6778 u128 128),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u101 Z2311 101),Z3280⟩,⟨⟨(R u108 Z600 108),Z5082,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1389 91),Z6949,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u116 Z2571 116),Z3596⟩,⟨⟨Z755,Z5958,Z755,Z755⟩,⟨(R u91 Z1597 91),(R Z7299 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2801 u86 86),Z3860⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4396,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z992,(R Z6527 u94 94),Z992,Z992⟩,⟨Z2117,(R (R Z7654 u35 35) u99 99),Z2117,Z2117⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R Z352 u69 69),Z4688,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1206,Z6804,Z1206,Z1206⟩,(R Z2355 u38 38),Z3378⟩,⟨⟨Z660,Z5145,Z660,Z660⟩,⟨(R u91 Z1422 91),Z6998,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2616 u52 52),Z3689⟩,⟨⟨Z796,(R Z6058 u94 94),Z796,Z796⟩,⟨(R (R Z1658 u94 94) u128 128),Z7359,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2854,(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4472,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1030 116),(R (R Z6596 u35 35) u99 99),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z2250 108),(R (R (R (R Z7704 u35 35) u94 94) u99 99) u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3158⟩,⟨⟨Z406,(R Z4766 u8 8),Z406,Z406⟩,⟨(R Z1251 u86 86),(R (R Z6850 u35 35) u99 99),(R Z1251 u86 86),(R Z1251 u86 86)⟩,(R u111 Z2427 111),Z3443⟩,⟨⟨Z681,Z5190,Z681,Z681⟩,⟨Z1503,(R (R Z7073 u35 35) u99 99),Z1503,Z1503⟩,(R u116 Z2687 116),Z3743⟩,⟨⟨Z817,(R Z6250 u94 94),Z817,Z817⟩,⟨Z1818,Z7428,Z1818,Z1818⟩,(R u121 Z2932 121),Z4072⟩⟩,⟨⟨⟨Z184,Z4544,Z184,Z184⟩,⟨(R u22 Z1110 22),Z6729,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u108 Z2267 108),(R (R (R (R Z7775 u35 35) u99 99) u104 104) u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3213⟩,⟨⟨(R u10 Z485 10),(R (R Z4890 u8 8) u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1357 u74 74),Z6899,(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u108 Z2474 108),Z3536⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z5641,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u27 Z1558 27),(R (R Z7128 u35 35) u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2729 101),Z3810⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6343,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1892 101),(R Z7465 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2949 57),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4280,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),(R Z6462 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z2000 101),(R (R Z7537 u35 35) u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z321 u8 8),Z4628,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1184,(R (R Z6784 u35 35) u99 99),Z1184,Z1184⟩,(R u101 Z2320 101),Z3321⟩,⟨⟨(R u108 Z611 108),Z5115,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1394,Z6956,Z1394,Z1394⟩,(R u116 Z2578 116),Z3620⟩,⟨⟨(R u111 Z760 111),(R Z5986 u94 94),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1620,(R Z7312 u104 104),Z1620,Z1620⟩,(R Z2805 u86 86),Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4412,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1013 u52 52),(R Z6540 u104 104),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z2138 u44 44),(R Z7661 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z384,Z4704,Z384,Z384⟩,⟨Z1233,(R Z6821 u104 104),Z1233,Z1233⟩,Z2372,Z3385⟩,⟨⟨(R Z669 u69 69),Z5158,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1426 91),(R (R Z7007 u35 35) u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2627 116),Z3694⟩,⟨⟨(R Z802 u8 8),(R (R Z6067 u35 35) u99 99),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7368 u35 35) u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2858,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4492,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1034 116),(R Z6608 u104 104),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z2254 108),(R (R Z7735 u35 35) u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3174⟩,⟨⟨(R Z455 u74 74),(R Z4824 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6857 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u111 Z2432 111),Z3456⟩,⟨⟨Z685,(R Z5348 u56 56),Z685,Z685⟩,⟨Z1507,(R Z7084 u94 94),Z1507,Z1507⟩,(R u116 Z2691 116),Z3756⟩,⟨⟨Z821,(R (R Z6260 u35 35) u99 99),Z821,Z821⟩,⟨(R u108 Z1859 108),(R Z7438 u94 94),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2936 121),Z4096⟩⟩,⟨⟨⟨Z190,Z4560,Z190,Z190⟩,⟨(R u22 Z1114 22),(R (R Z6739 u35 35) u99 99),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u108 Z2271 108),(R (R Z7794 u35 35) u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u111 Z3251 111)⟩,⟨⟨(R u91 Z544 91),(R (R Z4899 u8 8) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1375 27),Z6922,(R u27 Z1375 27),(R u27 Z1375 27)⟩,Z2537,Z3568⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5734 u56 56),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u27 Z1565 27),(R (R Z7139 u35 35) u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2738 101),Z3816⟩,⟨⟨Z887,Z6361,Z887,Z887⟩,⟨(R u101 Z1898 101),Z7502,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2953 57),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),(R (R (R Z6497 u35 35) u94 94) u99 99),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7544 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z332,Z4656,Z332,Z332⟩,⟨(R u85 Z1189 85),Z6791,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2336,Z3351⟩,⟨⟨Z639,Z5127,Z639,Z639⟩,⟨(R u27 Z1398 27),(R Z6974 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2582 116),Z3637⟩,⟨⟨(R u111 Z766 111),(R (R Z5994 u35 35) u99 99),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1627,Z7337,Z1627,Z1627⟩,(R Z2829 u56 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1019 116),(R (R (R Z6572 u35 35) u99 99) u104 104),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u108 Z2155 108),(R (R (R Z7688 u35 35) u94 94) u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z391,Z4724,Z391,Z391⟩,⟨Z1237,(R (R (R Z6830 u35 35) u94 94) u99 99),Z1237,Z1237⟩,Z2378,Z3413⟩,⟨⟨Z673,(R Z5174 u56 56),Z673,Z673⟩,⟨Z1447,(R (R Z7015 u104 104) u128 128),Z1447,Z1447⟩,(R u116 Z2677 116),Z3715⟩,⟨⟨Z806,Z6094,Z806,Z806⟩,⟨(R Z1735 u38 38),(R Z7400 u94 94),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2898 116),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4512,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z6715,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u108 Z2259 108),(R Z7742 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3201⟩,⟨⟨(R u10 Z471 10),(R (R Z4834 u8 8) u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6872,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2449,Z3472⟩,⟨⟨(R u10 Z689 10),(R Z5413 u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u22 Z1511 22),(R Z7094 u128 128),(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R u116 Z2696 116),Z3775⟩,⟨⟨Z826,Z6295,Z826,Z826⟩,⟨(R u37 Z1879 37),(R Z7445 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2941 121),Z4116⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4576 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z6746,Z1158,Z1158⟩,⟨(R u108 Z2275 108),(R Z7815 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3265⟩,⟨⟨Z565,Z4925,Z565,Z565⟩,⟨(R u91 Z1380 91),Z6934,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2560,Z3574⟩,⟨⟨Z726,Z5767,Z726,Z726⟩,⟨(R u91 Z1580 91),(R Z7146 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3824⟩,⟨⟨(R u22 Z901 22),(R (R Z6368 u35 35) u99 99),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u101 Z1936 101),(R Z7512 u94 94),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2974 121),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4312,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),(R Z6512 u94 94),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2093 121),(R (R Z7643 u35 35) u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R Z347 u69 69),Z4672,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1199,(R (R Z6797 u35 35) u99 99),Z1199,Z1199⟩,(R Z2350 u38 38),Z3372⟩,⟨⟨Z645,Z5135,Z645,Z645⟩,⟨(R u27 Z1402 27),(R Z6989 u94 94),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2586,Z3653⟩,⟨⟨Z777,Z6006,Z777,Z777⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7350 u94 94),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2839,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4456 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1026,(R (R Z6590 u35 35) u99 99),Z1026,Z1026⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R (R (R Z7697 u35 35) u94 94) u99 99) u104 104),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z402 u104 104),(R Z4749 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1247,(R (R Z6839 u35 35) u99 99),Z1247,Z1247⟩,(R u111 Z2409 111),Z3420⟩,⟨⟨(R u10 Z677 10),(R Z5179 u56 56),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u85 Z1493 85),(R Z7057 u94 94),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u116 Z2682 116),Z3722⟩,⟨⟨Z813,(R Z6128 u94 94),Z813,Z813⟩,⟨Z1760,Z7405,Z1760,Z1760⟩,(R u57 Z2926 57),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4528,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u22 Z1106 22),(R (R Z6722 u35 35) u99 99),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u108 Z2263 108),(R Z7767 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u10 Z480 10),(R (R Z4864 u8 8) u56 56),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u10 Z1324 10),Z6886,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R (R Z2460 u44 44) u47 47),Z3510⟩,⟨⟨Z699,Z5601,Z699,Z699⟩,⟨(R u22 Z1517 22),(R Z7118 u94 94),(R u22 Z1517 22),(R u22 Z1517 22)⟩,Z2700,Z3784⟩,⟨⟨Z830,(R (R Z6315 u35 35) u99 99),Z830,Z830⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7458 u35 35) u99 99),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2945 121),Z4140⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4592,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1173,(R Z6771 u104 104),Z1173,Z1173⟩,(R Z2299 u47 47),Z3271⟩,⟨⟨(R u10 Z579 10),Z5075,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1384 91),(R Z6938 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2565 u52 52),Z3589⟩,⟨⟨(R Z749 u47 47),(R Z5858 u56 56),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1590 91),(R Z7171 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2774 u38 38) u56 56),Z3839⟩,⟨⟨(R Z930 u86 86),Z6394,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1940 101),(R (R Z7522 u35 35) u99 99),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2978 121),Z4228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25783 ok25783)
