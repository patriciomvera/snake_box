import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33723 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 1135033558256893980) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 990899682174271556) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104127639725) (lf 8781713106670514438158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900803497552822404) (lf 17046790270) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403519221927) (lf 9298194957620464107604) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852499029) (lf 693629114774667272) (lf 7852499029) (lf 7852499029)) (node (lf 16980582645) (lf 120957017227296) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780631) (lf 94569274638376) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 806241099852414990) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 8781289767206029213708) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 8707863092075386617892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 98417297195044) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604253569890156580) (lf 9445732841830971326476) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260685) (lf 8781713131959281877052) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 9297942731852075089960) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503909065) (lf 140749501890640) (lf 15503909065) (lf 15503909065)) (node (lf 131407411994799) (lf 8781388854094412939290) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 94567463469188) (lf 783718703467708456) (lf 94567463469188) (lf 94567463469188)) (node (lf 4362477615) (lf 806221308240166920) (lf 4362477615) (lf 4362477615)) (node (lf 6510272597) (lf 8707601867903835865096) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 8781496943784004911136) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776339) (lf 136350985551916) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 16577151002) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621446814) (lf 6936696424625011425292) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099734106302) (lf 129754989428796) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625756967207516225564) (lf 1134999473395925020) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 12617441340) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 720654011073822734) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490079) (lf 1153042459476590672) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8486457131592242069548) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 1071986465699643500) (lf 1925325) (lf 1925325)) (node (lf 8657707057) (lf 8117414153830718210074) (lf 8657707057) (lf 8657707057))) (node (node (lf 10109185075051814371347) (lf 1135043454868357240) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1466419) (lf 1112518859460280328) (lf 1466419) (lf 1466419)) (node (lf 6241869851) (lf 8117414143935113560072) (lf 6241869851) (lf 6241869851)) (node (lf 16846250171) (lf 9445795903220870905888) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164998020239958042) (lf 125356808634426) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138001394393243) (lf 1062934182441615386) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010313297) (lf 96766418878476) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067521) (lf 130856648556636) (lf 8658067521) (lf 8658067521))) (node (node (lf 15235080355) (lf 1008901980485435420) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588751483038) (lf 16577822828) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16711999689) (lf 107761669537806) (lf 16711999689) (lf 16711999689)) (node (lf 3309873) (lf 9445804952201567518828) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208351879) (lf 10201686040) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 1135017069743407162) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 8781280757807751200776) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 8707863086577828479002) (lf 2023651) (lf 2023651))) (node (node (lf 954862087250788484) (lf 15435874332) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12685058213) (lf 98415686582284) (lf 12685058213) (lf 12685058213)) (node (lf 68725987057693) (lf 8707863076682223829000) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 8707655926492527198244) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014166282395) (lf 123159530176596) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860077) (lf 1112510064977739808) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 9445525676248111906828) (lf 6913040483) (lf 6913040483)) (node (lf 1157564759124213952) (lf 999895880608383024) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 95119098552453) (lf 123158724870172) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744829) (lf 1062946277069520944) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906726115) (lf 8707709957593427836942) (lf 15906726115) (lf 15906726115)) (lf 3440961)))) (node (node (node (node (lf 286727) (lf 3178845) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 7822176178857304195102) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 1071964475467087940) (lf 565315) (lf 565315)) (node (lf 1135037413930598572) (lf 87971265249306) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 900812294652502148) (lf 13422911516) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384938639) (lf 9150593984532266614870) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 87970057289736) (lf 14295916741) (lf 14295916741)) (node (lf 16980549845) (lf 140748226822176) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416458905) (lf 123156577386536) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 990890333842407438) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 84671790792716) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634747966) (lf 9445804912619148918820) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1318945) (lf 8265105198911463276568) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 990882085961695268) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789605) (lf 84671925010446) (lf 15369789605) (lf 15369789605)) (node (lf 3211535) (lf 1071964470836330564) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 11342766217) (lf 8486457129393218813992) (lf 11342766217) (lf 11342766217)) (node (lf 14362935430) (lf 1112511168515915868) (lf 14362935430) (lf 14362935430)) (node (lf 139654017663150) (lf 10335420442) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1171471) (lf 1135001673426501676) (lf 1171471) (lf 1171471)) (node (lf 4362477609) (lf 9127223304) (lf 4362477609) (lf 4362477609)) (node (lf 6510272537) (lf 107761266884616) (lf 6510272537) (lf 6510272537)) (node (lf 17249018041) (lf 990879885126402080) (lf 17249018041) (lf 17249018041))) (node (node (lf 981886983751221386) (lf 105564793733166) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953526441) (lf 1112492472388780058) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051153) (lf 8191075021639542636556) (lf 53332690051153) (lf 53332690051153)) (node (lf 2105473) (lf 120959433146436) (lf 2105473) (lf 2105473))) (node (node (lf 123705863954585) (lf 837764092583575580) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341871) (lf 1466448) (lf 8523341871) (lf 8523341871)) (node (lf 13208400242012121219110) (lf 8781370833098833657870) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277089) (lf 1071986461069115472) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350157) (lf 8265105209906579554348) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925259) (lf 1153052358504087662) (lf 1925259) (lf 1925259)) (node (lf 1007733) (lf 8707745992987516633114) (lf 1007733) (lf 1007733))) (node (node (lf 10403111059) (lf 10603446300) (lf 10403111059) (lf 10403111059)) (node (lf 417811) (lf 1153019920025387016) (lf 417811) (lf 417811)) (node (lf 16846135515) (lf 8191237149027105013768) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 107763145932836) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52229017165851) (lf 13423345728) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 806234503990509600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510223393) (lf 120955675049996) (lf 6510223393) (lf 6510223393)) (node (lf 141304359002361) (lf 130857722298476) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 55528357404707) (lf 837768490630152220) (lf 55528357404707) (lf 55528357404707)) (node (lf 70922862583857) (lf 17180917811) (lf 70922862583857) (lf 70922862583857)) (node (lf 16711983273) (lf 129751902421006) (lf 16711983273) (lf 16711983273)) (lf 3359031))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 9298276008120105762874) (lf 130304812884109) (lf 130304812884109)) (node (lf 184724396580942) (lf 78074452492296) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056371) (lf 9445804907121590779930) (lf 2056371) (lf 2056371))) (node (node (lf 2080563219) (lf 92369580261406) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424759972) (lf 999897532962947084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861148) (lf 9445795890026731372552) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719037) (lf 8707709969688055742500) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014166282383) (lf 139652204838996) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 1112518861070893088) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 8781532961585907662860) (lf 15369789603) (lf 15369789603)) (node (lf 3195139) (lf 8707854091473201627184) (lf 3195139) (lf 3195139))) (node (node (lf 6641602578041397330052) (lf 1117009263874179100) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171377) (lf 1153019922709741616) (lf 106115557171377) (lf 106115557171377)) (node (lf 1126030764565946594) (lf 8191237152325639897102) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 9297942726354516951070) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221259480481796) (lf 120958292295760) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135037413527748780) (lf 8117288053041151606810) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1155211) (lf 138547794247708) (lf 1155211) (lf 1155211)) (node (lf 1071953480082833550) (lf 9298276032309361573990) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443416773) (lf 8191075019440519381000) (lf 16443416773) (lf 16443416773)) (node (lf 16443416757) (lf 8117360113933724549152) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269787) (lf 102266124582956) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 1112518859862933518) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862871) (lf 8117261023746805940236) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985951) (lf 120958090969136) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 53328528793625) (lf 963857187447488540) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135012671898730668) (lf 1071955128611618852) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16443613413) (lf 8707556835206096961550) (lf 16443613413) (lf 16443613413)) (node (lf 3358995) (lf 9445723865418042146884) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 9372080988917983051816) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646789) (lf 1071977669606621276) (lf 1646789) (lf 1646789)) (node (lf 7449976913) (lf 6936768489915630878746) (lf 7449976913) (lf 7449976913))) (node (node (lf 9961593105863866925062) (lf 109964048228416) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751783081) (lf 882803942382665736) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120868889) (lf 129751499767816) (lf 8120868889) (lf 8120868889)) (node (lf 8523833403) (lf 1153009474127659040) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521691) (lf 102266661453876) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 98416626106394) (lf 16711622809) (lf 16711622809)) (node (lf 8657838175) (lf 90169349013516) (lf 8657838175) (lf 8657838175)) (node (lf 8658083961) (lf 140750642741316) (lf 8658083961) (lf 8658083961))) (node (node (lf 123156108132504) (lf 1008900880973791260) (lf 123156108132504) (lf 123156108132504)) (node (lf 12953575583) (lf 14765416540) (lf 12953575583) (lf 12953575583)) (node (lf 1958119) (lf 7231862345302922264590) (lf 1958119) (lf 1958119)) (node (lf 3309861) (lf 8781650099156684619868) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 9372080991117006307372) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758931085) (lf 6051162634893771505672) (lf 13758931085) (lf 13758931085)) (node (lf 811059) (lf 999883785980477466) (lf 811059) (lf 811059))) (node (node (lf 14295441555) (lf 12080021532) (lf 14295441555) (lf 14295441555)) (node (lf 1466515) (lf 1112477078286237708) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 999873890375827464) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419772) (lf 129753378816036) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882915351) (lf 139650862661696) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738222026805) (lf 792721498770374688) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025212065) (lf 140746884644876) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358969537) (lf 8191201142220318539824) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88253503491431971867082756) (lf 109963645501468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567457) (lf 98418102501424) (lf 70922862567457) (lf 70922862567457)) (node (lf 136354878750888) (lf 7231916388498450808846) (lf 136354878750888) (lf 136354878750888)) (lf 3522871))) (node (node (node (lf 1188972293469052934) (lf 12886040640) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025420) (lf 9371954901322555981888) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698602707) (lf 8117206978352254140424) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 8117306070738196004896) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 102265185058846) (lf 10671546515) (lf 10671546515)) (node (lf 417815) (lf 1071933685114978316) (lf 417815) (lf 417815)) (node (lf 139103322218709) (lf 6051171644292049518604) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527069) (lf 990882084149657636) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606218076311) (lf 136354475212896) (lf 122606218076311) (lf 122606218076311)) (node (lf 95507501207548606221221916) (lf 11006271524) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1053968771944571042) (lf 1071933684510752780) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3178761) (lf 8781650074967428808752) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113556504708) (lf 1144031961552699420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 1112510066856788028) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315742765) (lf 990869989521752078) (lf 7315742765) (lf 7315742765)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 9298194927933650157598) (lf 31338833158153) (lf 31338833158153)) (node (lf 954875284611965060) (lf 135805524607056) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8523735143) (lf 6936714446720102334490) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206980094170578948) (lf 1116979578335592478) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 135800423866400) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631447) (lf 90169080578056) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 7231970441589584003104) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 117659287601196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 720660606197432346) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 9445426597056309575692) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358756543) (lf 140749300564016) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53330676293661) (lf 774711497837576220) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 12013928496) (lf 4362592315) (lf 4362592315)) (node (lf 16443547813) (lf 87970459942926) (lf 16443547813) (lf 16443547813)) (node (lf 3277083) (lf 9445804930211334963268) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 12416589993) (lf 7084387488397454164012) (lf 12416589993) (lf 12416589993)) (node (lf 745551) (lf 1112518865231642718) (lf 745551) (lf 745551)) (node (lf 7449747505) (lf 8191147086930162090010) (lf 7449747505) (lf 7449747505))) (node (node (lf 95667109314694) (lf 139651399532611) (lf 95667109314694) (lf 95667109314694)) (node (lf 97318457409704) (lf 999897532694511624) (lf 97318457409704) (lf 97318457409704)) (node (lf 1549304248956272664) (lf 792708306576998408) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980598971) (lf 9445723845626832846880) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477261) (lf 138550545711156) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751533025091634) (lf 1112510064575086618) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010329633) (lf 8191093036038052151308) (lf 70925010329633) (lf 70925010329633)) (node (lf 8658067577) (lf 15972810832) (lf 8658067577) (lf 8658067577))) (node (node (lf 123158188531864) (lf 1135001672419213340) (lf 123158188531864) (lf 123158188531864)) (node (lf 17114325179) (lf 16577708126) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 9445804943405474496604) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 97318390243469) (lf 9372080992216517935150) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472097415308) (lf 630578719991365640) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007267) (lf 8191345245313766752282) (lf 2007267) (lf 2007267))) (node (node (lf 14295670937) (lf 14227767324) (lf 14295670937) (lf 14295670937)) (node (lf 11363716799950966136882) (lf 806241099718197260) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1810525) (lf 8191345235418162102280) (lf 1810525) (lf 1810525)) (node (lf 141304224768237) (lf 7231916400593078714404) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86441664369572614550798358) (lf 15436677222) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 87966299349024) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709958095008) (lf 8117360102938608271372) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224555201) (lf 8191237171017337569328) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517145063587) (lf 1116994970222805020) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288176160) (lf 999895880608145456) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925227) (lf 8781442890692871716878) (lf 1925227) (lf 1925227)) (lf 3277117))) (node (node (node (lf 92919001325701) (lf 15033524320) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060943) (lf 8265105231896812109908) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 5903651732698609958920) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 96767761055776) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 125354929586206) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 9529876494) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520916) (lf 639588118269378572) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345131228) (lf 1153011673150914596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122606218043535) (lf 138553766936676) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187765) (lf 806241101328810020) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162274341) (lf 8781641047976964751372) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326217) (lf 8191345264005464424508) (lf 3326217) (lf 3326217))) (node (node (lf 3154452519) (lf 1117018059967332380) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 1071960077420576828) (lf 141300197695649) (lf 141300197695649)) (node (lf 8389500973) (lf 8781641049076476379150) (lf 8389500973) (lf 8389500973)) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3211609) (lf 155653) (lf 155653)) (node (lf 11342766215) (lf 1135043453861691420) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595480224) (lf 1112510067393658948) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104127590605) (lf 9445795893325266255886) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 900812293645844612) (lf 92368305192988) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015240155279) (lf 9298276022413756923988) (lf 105015240155279) (lf 105015240155279)) (node (lf 7852433477) (lf 8117261021547782684680) (lf 7852433477) (lf 7852433477)) (node (lf 16712114389) (lf 122056528871456) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893321) (lf 95668786282536) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 1112485874513608718) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 9445372553860781031436) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 8781650068370359042084) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843104910) (lf 7896161310237346398232) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021037) (lf 90167940087844) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418382180388) (lf 8781713105571002810380) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293453) (lf 990899676335702084) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 7822257249148155150376) (lf 11342766245) (lf 11342766245)) (node (lf 15503794311) (lf 140746079264848) (lf 15503794311) (lf 15503794311)) (node (lf 140203773452463) (lf 96767358402586) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112159649513604) (lf 783720902490964012) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737416605737) (lf 806222407751811080) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120885333) (lf 9445471630853560107016) (lf 8120885333) (lf 8120885333)) (node (lf 13872528070710259515448) (lf 882793493264105504) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 837756402512576650) (lf 138550008840236) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622761) (lf 792718200235491354) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530088606) (lf 7231844329804901122060) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881521099733975230) (lf 130854501072956) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516225560) (lf 1144006672784883740) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341791) (lf 13154803780) (lf 4228341791) (lf 4228341791)) (node (lf 134705543946405) (lf 8117288046444081840142) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178785) (lf 1062971565098647632) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 33538393350181) (lf 9150539918246993887276) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679499) (lf 1112519965682810988) (lf 1679499) (lf 1679499)) (node (lf 1657395038999380048) (lf 8707709964190497603610) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 1237139) (lf 1144050654123114616) (lf 1237139) (lf 1237139)) (node (lf 434227) (lf 1071931485487259656) (lf 434227) (lf 434227)) (node (lf 6376087579) (lf 8707709954294892953608) (lf 6376087579) (lf 6376087579)) (node (lf 16846119099) (lf 9445804910420125663264) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (node (lf 138001528610971) (lf 1071941381091909658) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332555735073) (lf 103363488743436) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658034785) (lf 140752253354076) (lf 8658034785) (lf 8658034785))) (node (node (lf 1017911383462019235) (lf 1026916379263352860) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 15972810803) (lf 1581121) (lf 1581121)) (node (lf 16711999657) (lf 9530114062) (lf 16711999657) (lf 16711999657)) (lf 3391797))) (node (node (node (lf 1171591) (lf 1138716) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 9150539925943575281722) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 9445363544462503018504) (lf 6375989263) (lf 6375989263)) (node (lf 2023635) (lf 8781650062872800903194) (lf 2023635) (lf 2023635))) (node (node (lf 116560313335940) (lf 16643981340) (lf 116560313335940) (lf 116560313335940)) (node (lf 134702859460773) (lf 135799081926668) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725718556701) (lf 8781650052977196253192) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 8781442902787499622436) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606352326811) (lf 125358553464916) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860061) (lf 1062937480237834272) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778806307) (lf 8117414146134136815628) (lf 6778806307) (lf 6778806307)) (node (lf 1157564758855778496) (lf 1062946276331094064) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 125906229469349) (lf 125357748158492) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 1112518862144634928) (lf 106115691323553) (lf 106115691323553)) (node (lf 16846266603) (lf 8781496933888400261134) (lf 16846266603) (lf 16846266603)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3195229) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 7895981169550786134046) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 1112519962998456388) (lf 1613893) (lf 1613893)) (node (lf 1067481769849749676) (lf 6936696432321592819738) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 106507) (lf 116557561364508) (lf 106507) (lf 106507)) (node (lf 131404458745999) (lf 9372081014206750490710) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 6936696422425988169736) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 6936768493214165762080) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 136350717116456) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 999897533097164814) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 6493947545257412608012) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634616894) (lf 103365904662576) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18144022470681) (lf 9150548914451132366872) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971885) (lf 999897534573559844) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681093) (lf 6493947546356924235790) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244303) (lf 1153029265336959044) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 101716705222821) (lf 9298113868637915480104) (lf 101716705222821) (lf 101716705222821)) (node (lf 15436677254) (lf 1062970470351863900) (lf 15436677254) (lf 15436677254)) (node (lf 139654017630382) (lf 120956614574106) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 43432789794823) (lf 864793392365174842) (lf 43432789794823) (lf 43432789794823)) (node (lf 11215908654132681343016) (lf 12013600776) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120885273) (lf 9127460872) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284664) (lf 999887084515360800) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539877081226) (lf 13423198254) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526425) (lf 882803943590625306) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 8707583855704349605900) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841401) (lf 122058944790596) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123708011454623) (lf 864785690750451740) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 974928) (lf 8523341855) (lf 8523341855)) (node (lf 1612353545167495206) (lf 9445453619753585475598) (lf 1612353545167495206) (lf 1612353545167495206)) (node (lf 3326241) (lf 1153051255569743952) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 9371909854331165917228) (lf 59927477755949) (lf 59927477755949)) (node (lf 128657491853450) (lf 5239505895649074839560) (lf 128657491853450) (lf 128657491853450)) (node (lf 958563) (lf 8781532969282489057306) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 11274616860) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 806222408020246540) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 8781532959386884407304) (lf 14832853147) (lf 14832853147)) (node (lf 70926889361469) (lf 11006509092) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 18144022421519) (lf 123158187999296) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126003273486450842) (lf 10737836064) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838113) (lf 122055186694156) (lf 8657838113) (lf 8657838113)) (node (lf 141304359002337) (lf 140753327095916) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528357437477) (lf 864790088797028380) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222010401) (lf 17181335680) (lf 35738222010401) (lf 35738222010401)) (node (lf 15369576617) (lf 130851414065166) (lf 15369576617) (lf 15369576617)) (lf 3408183))) (node (node (node (lf 9740061028098481635332) (lf 11275427880) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 846773498580074636) (lf 9372080998813587701818) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5704933395) (lf 6493893499862860808200) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 90170691190816) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 94568603549726) (lf 10268893331) (lf 10268893331)) (node (lf 466995) (lf 1112511163147206668) (lf 466995) (lf 466995)) (node (lf 12839492372788973043740) (lf 9445804897225986129928) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653533) (lf 882795692287361060) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606352326799) (lf 123159664394326) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221912093) (lf 1071944680231256096) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 990868890010124300) (lf 15772475619) (lf 15772475619)) (node (lf 3227907) (lf 8781641067768174051376) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113757855906) (lf 1135023662652096540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171361) (lf 1112496872717058108) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941613) (lf 8707745986390446866446) (lf 1941613) (lf 1941613)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 9150539910550412492830) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 122052099571763) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 8707583863400931000346) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 783713205909569566) (lf 1171595) (lf 1171595)) (node (lf 1071961176731410574) (lf 9372081023002843512934) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1098999269653364932) (lf 8707583853505326350344) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 991351) (lf 8191147090228696973344) (lf 991351) (lf 991351))) (node (node (lf 17044376608787) (lf 105564659515436) (lf 17044376608787) (lf 17044376608787)) (node (lf 3825639449) (lf 1071955127135223822) (lf 3825639449) (lf 3825639449)) (node (lf 123710025162911) (lf 8191048000041778364428) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985919) (lf 122057602613296) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 53330676293663) (lf 1008893184392282140) (lf 53330676293663) (lf 53330676293663)) (node (lf 1135011022429913260) (lf 1071946879254511652) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15906676933) (lf 8781343811501069385742) (lf 15906676933) (lf 15906676933)) (node (lf 3391763) (lf 8781650085962545086532) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 12416524453) (lf 6862999537914772619308) (lf 12416524453) (lf 12416524453)) (node (lf 13490495625) (lf 1153042459476590643) (lf 13490495625) (lf 13490495625)) (node (lf 7449976881) (lf 7231916395095520575514) (lf 7449976881) (lf 7449976881))) (node (node (lf 9961593105864873598986) (lf 1116998270033264704) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751766697) (lf 98415418146824) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967193) (lf 130851011411976) (lf 8120967193) (lf 8120967193)) (node (lf 17114833147) (lf 8191345248612301635616) (lf 17114833147) (lf 17114833147))) (node (node (lf 33537051025421) (lf 105565196386356) (lf 33537051025421) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 135800021450778) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338081) (lf 6493992581253686394892) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808577) (lf 14764703824) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1008911880453079192) (lf 1026915279751708700) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114341567) (lf 16577691740) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 738668409583337486) (lf 16040911015) (lf 16040911015)) (node (lf 3375401) (lf 9445732885811436437596) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 9297996778346138517550) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611405) (lf 76974940848136) (lf 15906611405) (lf 15906611405)) (node (lf 111830139851395718072385586) (lf 1062934181703188506) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295670931) (lf 12482723868) (lf 14295670931) (lf 14295670931)) (node (lf 1482805) (lf 1112479277309526028) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 1062924286098538504) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658288700) (lf 130852890460196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882915343) (lf 14228717652) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 1112485875721568288) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490593) (lf 6936768482219049484300) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358772929) (lf 8707709976285125509168) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274378863047984037892) (lf 954865381221548060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35737953509409) (lf 135801497845808) (lf 35737953509409) (lf 35737953509409)) (node (lf 126459139653800) (lf 8117360104038119899150) (lf 126459139653800) (lf 126459139653800)) (lf 3359035))) (node (node (node (lf 1188972293469052932) (lf 1638467) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062952877763625100) (lf 9298276011418640646208) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 8190993954647226564616) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 8707601881097975398432) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 116558836432926) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 1112519959240359948) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717709) (lf 78074720927756) (lf 139103053717709) (lf 139103053717709)) (node (lf 139104664527037) (lf 999889283538616356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014032031887) (lf 138553498501216) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899919687724) (lf 12013830180) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1876069) (lf 1152998479011381260) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 8781713125362212110384) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113757855876) (lf 1117015860944044060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728417) (lf 1062952873400696883) (lf 141300197728417) (lf 141300197728417)) (node (lf 68726792478821) (lf 1071934784022380558) (lf 68726792478821) (lf 68726792478821)) (lf 3195211)))) (node (node (node (node (lf 1138823) (lf 3342687) (lf 1138823) (lf 1138823)) (node (lf 10920724719606218145828) (lf 9372080983420424912926) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1026932878649892996) (lf 130849266335795) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927727) (lf 738675006653104154) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206988890263601156) (lf 1134993976845107230) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3288719405) (lf 2023475) (lf 3288719405) (lf 3288719405)) (node (lf 14430134423) (lf 6493992579054663139336) (lf 14430134423) (lf 14430134423)) (node (lf 2089207) (lf 8117414157129253093408) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897477251082) (lf 123156845821996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 806234503587856410) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621479638) (lf 6051252709085342334988) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 140204578824415) (lf 107764756545596) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53330676293657) (lf 837761893560287260) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 16577331248) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 6493974567954688507918) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 999920069864292432) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 11879653513) (lf 7822257251347178405932) (lf 11879653513) (lf 11879653513)) (node (lf 876635) (lf 1071978764487606323) (lf 876635) (lf 876635)) (node (lf 8657936465) (lf 8707655920994969059354) (lf 8657936465) (lf 8657936465))) (node (node (lf 95668115988618) (lf 1008922874092453972) (lf 95668115988618) (lf 95668115988618)) (node (lf 105564995961004) (lf 1062924286098300936) (lf 105564995961004) (lf 105564995961004)) (node (lf 1549304248956256280) (lf 8117360100739585015816) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114816747) (lf 8707863089876363362336) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521677) (lf 105565599039546) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 999883785980239898) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321745) (lf 8707601870102859120652) (lf 6510321745) (lf 6510321745)) (node (lf 70926889590881) (lf 17180917840) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1335331) (lf 1144008871808172060) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 15838576691) (lf 12819226783) (lf 12819226783)) (node (lf 16711999717) (lf 9445471634152094990350) (lf 16711999717) (lf 16711999717)) (node (lf 3359023) (lf 8781713150650979549278) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 7084387492795500675124) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 8117197971152999383048) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 8707854079378573721626) (lf 2007251) (lf 2007251))) (node (node (lf 98966248243332) (lf 14362001436) (lf 98966248243332) (lf 98966248243332)) (node (lf 103916265447589) (lf 1112485874379390988) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555817045) (lf 8707854069482969071624) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224768221) (lf 792723699739787300) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 86441664369572614550765582) (lf 16644636792) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064504349) (lf 87968916832288) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 8191147079233580695564) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303956119745) (lf 8707746005082144538672) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 99517413499043) (lf 1135009369000722460) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268019740704) (lf 999897535378866224) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449976939) (lf 7231970431693979353102) (lf 7449976939) (lf 7449976939)) (lf 3309885))) (node (node (node (lf 110511187370117) (lf 15436177510) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026049777679) (lf 9150548947436481200212) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933445) (lf 6051225685288554807304) (lf 5704933445) (lf 5704933445)) (node (lf 8389566549) (lf 103364830920736) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910025) (lf 136350046027806) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 12013649934) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520908) (lf 8117206980551277395980) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9445872513900345131196) (lf 8707854084876131860516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122608365592719) (lf 138553901154406) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187757) (lf 846775147242684452) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328208785445) (lf 9445723834631716569100) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178765) (lf 8707854098070271393852) (lf 3178765) (lf 3178765))) (node (node (lf 6912548903) (lf 1135032458745249820) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 1112519962461585468) (lf 141300197630113) (lf 141300197630113)) (node (lf 68726792429613) (lf 8707863079980758712334) (lf 68726792429613) (lf 68726792429613)) (lf 3211601))))) (node (node (node (node (node (lf 548869) (lf 3227993) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 1144050653250650140) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933327044768) (lf 999906881429028932) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127393965) (lf 9445804900524521013262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7379454317793297612932) (lf 94567328481308) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458762415) (lf 9372062998708729348180) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510330785989) (lf 8707556831907562078216) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114357) (lf 129753110380576) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520954929289) (lf 102265856147496) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 1112492471583473678) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 5903651734897633214476) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 8265096191712208519192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557138605) (lf 135800692539428) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676963) (lf 9445795892225754628108) (lf 15906676963) (lf 15906676963)) (node (lf 3326221) (lf 999906875724660804) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 9297996775047603634216) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503908999) (lf 140754065293392) (lf 15503908999) (lf 15503908999)) (node (lf 139654017663206) (lf 103364428267546) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 918828891447050372) (lf 837764098019508268) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288703017) (lf 1112467182413004808) (lf 3288703017) (lf 3288703017)) (node (lf 5839167513) (lf 96766150443016) (lf 5839167513) (lf 5839167513)) (node (lf 17249018101) (lf 8707745996286051516448) (lf 17249018101) (lf 17249018101))) (node (node (lf 981871590588432522) (lf 139649520484396) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12416622745) (lf 1112485875318915098) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 720652911562194956) (lf 1843297) (lf 1843297)) (node (lf 9445881518900173848766) (lf 140750105870396) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625756967207516209176) (lf 783720896249823260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341883) (lf 16577495108) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 8191075022739054264334) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 1071978764487606352) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 9298113870836938735660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 1153051258992459884) (lf 1925339) (lf 1925339)) (node (lf 1657395038999380016) (lf 8781496940485470027802) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 1269907) (lf 1144052853146370172) (lf 1269907) (lf 1269907)) (node (lf 483379) (lf 1071955126732570632) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 8781496930589865377800) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 96768029491236) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022454287) (lf 138550948364346) (lf 18144022454287) (lf 18144022454287)) (node (lf 855787295844221082) (lf 1071955127940530202) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010313249) (lf 107761535320076) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658034753) (lf 129757271130206) (lf 8658034753) (lf 8658034753))) (node (node (lf 1351717) (lf 1116988373152940060) (lf 1351717) (lf 1351717)) (node (lf 35738356260897) (lf 15973376110) (lf 35738356260897) (lf 35738356260897)) (node (lf 15503794345) (lf 120955809267726) (lf 15503794345) (lf 15503794345)) (lf 3424565))) (node (node (node (lf 1237127) (lf 548892) (lf 1237127) (lf 1237127)) (node (lf 130304812884133) (lf 9298113878533520130106) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731087) (lf 5903597689503081414664) (lf 7449731087) (lf 7449731087)) (node (lf 2056419) (lf 8781713113267584204826) (lf 2056419) (lf 2056419))) (node (node (lf 116560313385092) (lf 16912449564) (lf 116560313385092) (lf 116560313385092)) (node (lf 16443220149) (lf 990890333708189708) (lf 16443220149) (lf 16443220149)) (node (lf 12839492374438441861204) (lf 9445732839631948070920) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719085) (lf 9445525689442251440164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357582479) (lf 126458065109076) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977645) (lf 1062947929088426016) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 8781496932788888633356) (lf 15504023779) (lf 15504023779)) (node (lf 1157563659344150720) (lf 1071953475720052784) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 125906229502117) (lf 138551887888412) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 1071955129416925232) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040943843) (lf 882783597659455502) (lf 16040943843) (lf 16040943843)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3244381) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 8264916051025648255006) (lf 15503581351) (lf 15503581351)) (node (lf 1459221260487139394) (lf 1153029268759904324) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1135037413930401964) (lf 7231844337501482516506) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 122891) (lf 123154631229468) (lf 122891) (lf 122891)) (node (lf 855780697969049742) (lf 9372063005305799114848) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832804037) (lf 720650712538939400) (lf 14832804037) (lf 14832804037)) (node (lf 16443547861) (lf 7231916398394055458848) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715631349897) (lf 138549740404776) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 1112511163281424398) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 6936669403027247153164) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711701987074490430) (lf 107763951239216) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 35736342749213) (lf 9150593950447406153752) (lf 35736342749213) (lf 35736342749213)) (node (lf 864795044787683500) (lf 1062939679261089828) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 130307497681061) (lf 6936669404126758780942) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260687) (lf 8191345268403510935620) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 9371900844932887904296) (lf 97318121808009) (lf 97318121808009)) (node (lf 126458200129670) (lf 1112518865097424988) (lf 126458200129670) (lf 126458200129670)) (node (lf 1144045712696983726) (lf 129752707727386) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961448981879698046982) (lf 1116994971498381370) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524526761) (lf 806241099449761800) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967253) (lf 120955406614536) (lf 8120967253) (lf 8120967253)) (node (lf 8523849851) (lf 1062937480238071840) (lf 8523849851) (lf 8523849851))) (node (node (lf 18143888236557) (lf 123156980039726) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 1112496870435356698) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051105) (lf 8781370831999322030092) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658083965) (lf 129755526299716) (lf 8658083965) (lf 8658083965))) (node (node (lf 123708011454617) (lf 109962705862684) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 2023504) (lf 12953575611) (lf 12953575611)) (node (lf 16040911075) (lf 90169483231246) (lf 16040911075) (lf 16040911075)) (node (lf 3195173) (lf 1153052355081388112) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 9298167914032467279916) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738501) (lf 5682227753418909384712) (lf 14832738501) (lf 14832738501)) (node (lf 958515) (lf 9445615755937240875034) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 11543085084) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 806229005090111500) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 9445615746041636225032) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 120957285662756) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52229017165839) (lf 136352327729216) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004372998078618) (lf 12013797408) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010214945) (lf 129751768203276) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304359002305) (lf 140753461313646) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528894308389) (lf 109963242799132) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221944865) (lf 1112492473865175088) (lf 35738221944865) (lf 35738221944865)) (node (lf 16711753897) (lf 140747018862606) (lf 16711753897) (lf 16711753897)) (lf 3424567))) (node (node (node (lf 1188963496369373188) (lf 11543863340) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877965025444) (lf 9150593972437638709312) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14430150867) (lf 6936615357632695353352) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 6493992592248802672672) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 95668115193886) (lf 10671562903) (lf 10671562903)) (node (lf 516147) (lf 1112518859728715788) (lf 516147) (lf 516147)) (node (lf 12839492374438441811996) (lf 5682236762817187397644) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224653501) (lf 8707745998485074772004) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365609119) (lf 139652339056726) (lf 122608365609119) (lf 122608365609119)) (node (lf 33538661785629) (lf 1112519960582537248) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504007331) (lf 999876089399083020) (lf 15504007331) (lf 15504007331)) (node (lf 3252619) (lf 9445723854422925869104) (lf 3252619) (lf 3252619))) (node (node (lf 8412490009117514285188) (lf 1008923970718318620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728441) (lf 990895278289027123) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742821) (lf 8781532962685419290638) (lf 7315742821) (lf 7315742821)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 9298113863140357341214) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 122057803939920) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523735147) (lf 90170288537626) (lf 8523735147) (lf 8523735147))) (node (node (lf 1269899) (lf 837756401438113822) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 9372081032898448162936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 8781370829800298774536) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 8707655924293503942688) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 13423181868) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 1153019920428040206) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 8707556834106585333772) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 129754184122416) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 35736342732825) (lf 1026907583170199580) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135012671898681516) (lf 1153019921904435236) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676901) (lf 9445426598155821203470) (lf 15906676901) (lf 15906676901)) (node (lf 3162395) (lf 9445732872617296904260) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 11342749833) (lf 7084360466799689891884) (lf 11342749833) (lf 11342749833)) (node (lf 1646729) (lf 1153042462899437660) (lf 1646729) (lf 1646729)) (node (lf 8657952849) (lf 792718202181648410) (lf 8657952849) (lf 8657952849))) (node (node (lf 96217938911367) (lf 1135012668542779456) (lf 96217938911367) (lf 96217938911367)) (node (lf 864788446912544936) (lf 135798813491208) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549291054145634328) (lf 140746616209416) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599019) (lf 8707854082677108604960) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069837) (lf 13423247412) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 990876586591281178) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 738667310071709708) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658083937) (lf 14898937936) (lf 8658083937) (lf 8658083937))) (node (node (lf 123158188531870) (lf 1035922479140667420) (lf 123158188531870) (lf 123158188531870)) (node (lf 12819325103) (lf 14898937907) (lf 12819325103) (lf 12819325103)) (node (lf 1892519) (lf 8191093037137563779086) (lf 1892519) (lf 1892519)) (node (lf 3408169) (lf 8781713149551467921500) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 9150539919346505515054) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832738445) (lf 6493884492663606050824) (lf 14832738445) (lf 14832738445)) (node (lf 2023669) (lf 1071941381092147226) (lf 2023669) (lf 2023669))) (node (node (lf 12147957893) (lf 12885426204) (lf 12147957893) (lf 12147957893)) (node (lf 11363464596172608782372) (lf 12013633548) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16846119067) (lf 1071931485487497224) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672121417788) (lf 140748495257636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882882575) (lf 15034024032) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738222026781) (lf 846764694902824992) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474209) (lf 7231916387398939181068) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751841) (lf 882802289357127728) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274414894044026257412) (lf 1008908577555300380) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862469153) (lf 990888681219186736) (lf 70922862469153) (lf 70922862469153)) (node (lf 136354878521512) (lf 8191147080333092323342) (lf 136354878521512) (lf 136354878521512)) (lf 3391803))) (node (node (node (lf 92919001325703) (lf 14228217940) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709976289488437388) (lf 9372062987713613070400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 8707502788712033533960) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8781388857392947822624) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 117658348077086) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 1153019920293822476) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 6493893502061884063756) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664395965) (lf 1062939679261327396) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218076303) (lf 139653010145376) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714816837451367415836) (lf 11006828580) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930162520133) (lf 8191345237617185357836) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227913) (lf 8117450201319434911804) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 1135030259721961500) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 1062952878165819452) (lf 106115288670369) (lf 106115288670369)) (node (lf 8389501029) (lf 1152999578523009038) (lf 8389501029) (lf 8389501029)) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145800) (lf 7822194198753371848744) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026937276696404100) (lf 135805658841168) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8523735087) (lf 8117306067439661121562) (lf 8523735087) (lf 8523735087))) (node (node (lf 1206988891270258698) (lf 1144001176099864606) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416622121) (lf 16576544819) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038103) (lf 738665111048454152) (lf 14967038103) (lf 14967038103)) (node (lf 2023655) (lf 8191201133424225517600) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957988797898440714) (lf 125355869110316) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825541145) (lf 10335182874) (lf 3825541145) (lf 3825541145)) (node (lf 1008928926708973726) (lf 87970325725196) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 140203773386943) (lf 12617121852) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625612834976808796184) (lf 109962437394460) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592287) (lf 12616958003) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 6936696425724523053070) (lf 134706081079493) (lf 134706081079493)) (node (lf 3522845) (lf 1062970465587003472) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 12416524425) (lf 9297996777246626889772) (lf 12416524425) (lf 12416524425)) (node (lf 12175328519692063621130) (lf 1071978769118249054) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8657936433) (lf 8781442897289941483546) (lf 8657936433) (lf 8657936433))) (node (node (lf 783713206178758790) (lf 1135023663659057236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995961000) (lf 1062947927477813256) (lf 105564995961000) (lf 105564995961000)) (node (lf 1794139) (lf 8707655911099364409352) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 8781650066171335786528) (lf 17114816731) (lf 17114816731))) (node (node (lf 51131384602653) (lf 116560715481146) (lf 51131384602653) (lf 51131384602653)) (node (lf 11585104751532957909018) (lf 1062934181702950938) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838173) (lf 8781388846397831544844) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590849) (lf 122060555403356) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11208532131) (lf 837765192095219740) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 15839158380) (lf 17114325167) (lf 17114325167)) (node (lf 15504023753) (lf 96766553096206) (lf 15504023753) (lf 15504023753)) (node (lf 3440943) (lf 9445795937305731367006) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 1008916279774150708) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 8190984947447971807240) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 8781641055673546145818) (lf 2007219) (lf 2007219))) (node (node (lf 116558434287748) (lf 15033171996) (lf 116558434287748) (lf 116558434287748)) (node (lf 12685090997) (lf 1112492471449255948) (lf 12685090997) (lf 12685090997)) (node (lf 68725987057749) (lf 8781641045777941495816) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768189) (lf 8117360116132747804708) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88521357615255) (lf 16913072252) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860085) (lf 135800424103968) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668512) (lf 8707655913298387664908) (lf 140752589668512) (lf 140752589668512)) (node (lf 1157564759124410592) (lf 8781532981377116962864) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229436579) (lf 1144016568389681180) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228420168508112928) (lf 1112511165563125808) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8255283307) (lf 8117414147233648443406) (lf 8255283307) (lf 8255283307)) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 16644137080) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567662002214) (lf 9150593983432754987092) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 51132995625029) (lf 84671522357256) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 107762877497376) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797321) (lf 138549069316126) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 9530433550) (lf 2023609) (lf 2023609)) (node (lf 1135028616763703500) (lf 8190993956846249820172) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445872513900345000124) (lf 8781641061171104284708) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7010483411371519295630) (lf 138555109113976) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472891) (lf 846766897885577252) (lf 139101174472891) (lf 139101174472891)) (node (lf 13134604257418382426148) (lf 8707863078881247084556) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195149) (lf 8781641074365243818044) (lf 3195149) (lf 3195149))) (node (node (lf 6912598055) (lf 1144039658134208540) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 107764152664132) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13429788191944845590572) (lf 8781650056275731136526) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244369))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 1144052852273938460) (lf 11745419427) (lf 11745419427)) (node (lf 9445602263833815416992) (lf 1112518863486812228) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1135037413930598604) (lf 6051252716781923729434) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 900812294652502150) (lf 102263909990428) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403519221903) (lf 9372081013107238862932) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804051) (lf 6051252706886319079432) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 130852622024736) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780617) (lf 105564391079976) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 882803942785318926) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 6051225687487578062860) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 9445795905419894161444) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140077751713934) (lf 9150539907251877609496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472885) (lf 990890335318802468) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789637) (lf 9445804899425009385484) (lf 15369789637) (lf 15369789637)) (node (lf 3162383) (lf 1062957271447371844) (lf 3162383) (lf 3162383)))) (node (node (node (lf 729663413244969092) (lf 3539303) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11879653543) (lf 1008916278968844328) (lf 11879653543) (lf 11879653543)) (node (lf 15436792008) (lf 999920075568562268) (lf 15436792008) (lf 15436792008)) (node (lf 131407344877742) (lf 107762474844186) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112161729912970) (lf 1008900883859898412) (lf 112161729912970) (lf 112161729912970)) (node (lf 4362477613) (lf 806229004821676040) (lf 4362477613) (lf 4362477613)) (node (lf 8120967255) (lf 103363220307976) (lf 8120967255) (lf 8120967255)) (node (lf 16712114361) (lf 8781532972581023940640) (lf 16712114361) (lf 16712114361))) (node (node (lf 981886983952621706) (lf 102266258800686) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16711622837) (lf 846761396367941658) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 8117288045344570212364) (lf 6510338141) (lf 6510338141)) (node (lf 9408965512754617893054) (lf 13153992772) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677910169) (lf 810742494416699420) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243487) (lf 655411) (lf 4228243487) (lf 4228243487)) (node (lf 1612353545167495266) (lf 8707583856803861233678) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3244321) (lf 1153043558988234832) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 59926672416805) (lf 9371900847131911159852) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794187) (lf 1153057310131617900) (lf 1794187) (lf 1794187)) (node (lf 1657395038999150640) (lf 882790194729222170) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 1728659) (lf 123155503644696) (lf 1728659) (lf 1728659)) (node (lf 417827) (lf 1071931486091722760) (lf 417827) (lf 417827)) (node (lf 14832853203) (lf 882780299124572168) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 103365099356196) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121435) (lf 139650460008506) (lf 34636831121435) (lf 34636831121435)) (node (lf 1126004373065261234) (lf 1153006175592538138) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838161) (lf 9395896332) (lf 8657838161) (lf 8657838161)) (node (lf 8657838145) (lf 130856782774366) (lf 8657838145) (lf 8657838145))) (node (node (lf 55528088969251) (lf 1135002771930857500) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356162593) (lf 15972884590) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711983305) (lf 122055320911886) (lf 16711983305) (lf 16711983305)) (lf 3473717))) (node (node (node (lf 1368199) (lf 10604339230) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 9298194943326812946490) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 6051171642093026263048) (lf 6510223439) (lf 6510223439)) (node (lf 2056403) (lf 9445795899922336022554) (lf 2056403) (lf 2056403))) (node (node (lf 2080579607) (lf 17046683676) (lf 2080579607) (lf 2080579607)) (node (lf 16443154597) (lf 1112510063635562508) (lf 16443154597) (lf 16443154597)) (node (lf 12839366271999406669852) (lf 8781713103371979554824) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719069) (lf 8117414159328276348964) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606352326807) (lf 138552693194836) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977629) (lf 1062937480976498720) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 882782498147827724) (lf 15772459235) (lf 15772459235)) (node (lf 3162371) (lf 8191345257408394657840) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436549) (lf 1026937269984591900) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744801) (lf 1112519961656279088) (lf 141300197744801) (lf 141300197744801)) (node (lf 16846282987) (lf 8117450176030667472910) (lf 16846282987) (lf 16846282987)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3277149) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 9371720695450234617886) (lf 15503515783) (lf 15503515783)) (node (lf 1459212463387459588) (lf 120952453726259) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9298226494919463764140) (lf 720660608143589402) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 221195) (lf 136348770959388) (lf 221195) (lf 221195)) (node (lf 1071961176731410598) (lf 9372081019704308629600) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443482325) (lf 8117288043145546956808) (lf 16443482325) (lf 16443482325)) (node (lf 16443547829) (lf 792721500716531744) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635278472) (lf 95669054717996) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023575) (lf 1062947927880466446) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 693631313797922828) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985967) (lf 11811815472) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53328528793629) (lf 109961766223900) (lf 53328528793629) (lf 53328528793629)) (node (lf 1135012671898730676) (lf 1062939679999754276) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 125909316706469) (lf 8117261024846317568014) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326223) (lf 8781641078763290329156) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 11879653541) (lf 9298167911833444024360) (lf 11879653541) (lf 11879653541)) (node (lf 15436791942) (lf 1071977664975962163) (lf 15436791942) (lf 15436791942)) (node (lf 8657952877) (lf 130852219371546) (lf 8657952877) (lf 8657952877))) (node (node (lf 9961593097067773902854) (lf 1135009370007896122) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751783085) (lf 1112492471180820488) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510256153) (lf 122054918258696) (lf 6510256153) (lf 6510256153)) (node (lf 8389615675) (lf 1071944679627030560) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477275) (lf 138550143057966) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 84667764465690) (lf 12416524441) (lf 12416524441)) (node (lf 6510338129) (lf 9445453618654073847820) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841345) (lf 130855037943876) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 105563922088088) (lf 954857684640038940) (lf 105563922088088) (lf 105563922088088)) (node (lf 12953575599) (lf 14764703795) (lf 12953575599) (lf 12953575599)) (node (lf 1892579) (lf 6493992582353198022670) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 8707863122861712195676) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 33538124849165) (lf 9371954890327439704108) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480325) (lf 5903588682303826657288) (lf 15906480325) (lf 15906480325)) (node (lf 1007667) (lf 990876586591518746) (lf 1007667) (lf 1007667))) (node (node (lf 12147957907) (lf 11677319196) (lf 12147957907) (lf 12147957907)) (node (lf 1466531) (lf 1112473779751305228) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 990866690986868744) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419804) (lf 122056797306916) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 17044242358287) (lf 138551351017536) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 16577200160) (lf 1548349) (lf 1548349)) (node (lf 141302345490653) (lf 130851279847436) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969569) (lf 8117414165925346115632) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 55528894341157) (lf 864793387331960860) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567473) (lf 96762392371248) (lf 70922862567473) (lf 70922862567473)) (node (lf 136354878750920) (lf 6936768483318561112078) (lf 136354878750920) (lf 136354878750920)) (lf 3473719))) (node (node (node (lf 1188972292462395396) (lf 12483387450) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062946280693858444) (lf 9298167925027583557696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 7231763262812585050120) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 738678305187987488) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 98966650126366) (lf 14429659287) (lf 14429659287)) (node (lf 417831) (lf 1071955127001006092) (lf 417831) (lf 417831)) (node (lf 139103322218715) (lf 5903597691702104670220) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224522429) (lf 8781532974780047196196) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 87421577519247) (lf 125359358771296) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 1153009474127421472) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772442787) (lf 1062926485121794060) (lf 15772442787) (lf 15772442787)) (node (lf 3383707) (lf 8707863098672456384560) (lf 3383707) (lf 3383707))) (node (node (lf 8412526037914533249156) (lf 1117010363385823260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557105825) (lf 990895284127760444) (lf 106115557105825) (lf 106115557105825)) (node (lf 8389501035) (lf 9445615749340171108366) (lf 8389501035) (lf 8389501035)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 9371954882630858309662) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276964864197) (lf 129754385449040) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449960495) (lf 6493992588950267789338) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 864777999202385950) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 135800021213210) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 9445453616455050592264) (lf 14967038163) (lf 14967038163)) (node (lf 974951) (lf 8781442900588476366880) (lf 974951) (lf 974951))) (node (node (lf 85231410240267290920763402) (lf 116559775957036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 1153057303823384590) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 8781343810401557757964) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887615) (lf 130853695766576) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 53328528777241) (lf 1144001175226662940) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564735) (lf 11811577904) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 6051252710184853962766) (lf 16443547845) (lf 16443547845)) (node (lf 3195163) (lf 8781713136357328388164) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222793) (lf 8264952087519248678956) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490495625) (lf 1062971569863491678) (lf 13490495625) (lf 13490495625)) (node (lf 8657952817) (lf 8117360110635189665818) (lf 8657952817) (lf 8657952817))) (node (node (lf 86871016292486) (lf 1144019867797536832) (lf 86871016292486) (lf 86871016292486)) (node (lf 864788446912544936) (lf 990890333439754248) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12691900407449786155032) (lf 7231916385199915925512) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980599003) (lf 8781641058972081029152) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 123157382692916) (lf 51131384569883) (lf 51131384569883)) (node (lf 67624059232283) (lf 990890334647713818) (lf 67624059232283) (lf 67624059232283)) (node (lf 53332689952801) (lf 8117306059743079727116) (lf 53332689952801) (lf 53332689952801)) (node (lf 8658083905) (lf 15838576720) (lf 8658083905) (lf 8658083905))) (node (node (lf 1008911880453079192) (lf 1116987273641295900) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 14899634270) (lf 12819325087) (lf 12819325087)) (node (lf 16040911075) (lf 8707601871202370748430) (lf 16040911075) (lf 16040911075)) (node (lf 3424553) (lf 9445795936206219739228) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511141) (lf 9298276001523035996206) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480269) (lf 6936606350433440595976) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 1153006175592775706) (lf 2056437) (lf 2056437))) (node (node (lf 14295441541) (lf 1638428) (lf 14295441541) (lf 14295441541)) (node (lf 93091568025198314593337380) (lf 16577036300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675162) (lf 1152996279988125704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 6936768495413189017636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52231030431759) (lf 15302459492) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723839311931) (lf 1112492472791433248) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668572) (lf 792710505600253964) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751809) (lf 8117450194722365145136) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 95119098552483) (lf 1026922976333217820) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228421268288241712) (lf 990890336124108848) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136354744303784) (lf 8707655914397899292686) (lf 136354744303784) (lf 136354744303784)) (lf 3522875))) (node (node (node (lf 110511187370119) (lf 14362435670) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 1008922878186094676) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 8781289765007005958152) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121131061) (lf 9445471644047699640352) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 123155906297886) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 806229005224329230) (lf 1564857) (lf 1564857)) (node (lf 1008927827197329612) (lf 7231763265011608305676) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 139104127525053) (lf 1071946878650286116) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122608365592731) (lf 136354743648356) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714830349899516968988) (lf 792723697793630244) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 64328745918533) (lf 8707854071681992327180) (lf 64328745918533) (lf 64328745918533)) (node (lf 3260681) (lf 8781532987974186729532) (lf 3260681) (lf 3260681))) (node (node (lf 2751782947) (lf 1144037459110920220) (lf 2751782947) (lf 2751782947)) (node (lf 141300197695665) (lf 1062952874139287612) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693613) (lf 8707854072781503954958) (lf 7315693613) (lf 7315693613)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218129416) (lf 7822203205952626606120) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1026937276964839556) (lf 140746078945331) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438291503) (lf 8707601877799440515098) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887652997285959254020) (lf 774711504212951080) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719401) (lf 135804450734131) (lf 3288719401) (lf 3288719401)) (node (lf 1108007568553951382) (lf 8117306057544056471560) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 8707709967489032486944) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957989897410068490) (lf 126455380754476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 12013748250) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621479582) (lf 6493974566855176880140) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881521099734106334) (lf 122058407919676) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756950164884652056) (lf 1026913080728420380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 12617932860) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 7231844330904412749838) (lf 134706081079461) (lf 134706081079461)) (node (lf 3359007) (lf 1071977664975962192) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 6789194545579406164104) (lf 8265096202707324796972) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794253) (lf 1071986461069115443) (lf 1794253) (lf 1794253)) (node (lf 7315529777) (lf 7231970438291049119770) (lf 7315529777) (lf 7315529777))) (node (node (lf 1204243) (lf 1135030260728823904) (lf 1204243) (lf 1204243)) (node (lf 105564995944616) (lf 1062924286836965384) (lf 105564995944616) (lf 105564995944616)) (node (lf 6376104027) (lf 8781442887394336833544) (lf 6376104027) (lf 6376104027)) (node (lf 17114816699) (lf 8781713116566119088160) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569869) (lf 123157785346106) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 1062947928685772826) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321697) (lf 9445471633052583362572) (lf 6510321697) (lf 6510321697)) (node (lf 8658067553) (lf 129757136912476) (lf 8658067553) (lf 8658067553))) (node (node (lf 15235063971) (lf 109962840096796) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 15838666860) (lf 17114325151) (lf 17114325151)) (node (lf 15504023721) (lf 103363622961166) (lf 15504023721) (lf 15504023721)) (node (lf 3506479) (lf 9445804944504986124382) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 130304812916909) (lf 954873084648259642) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465167) (lf 8707493781512778776584) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 9445723842328297963546) (lf 2056439) (lf 2056439))) (node (node (lf 116560313385106) (lf 15301640220) (lf 116560313385106) (lf 116560313385106)) (node (lf 12416622757) (lf 882803942651101196) (lf 12416622757) (lf 12416622757)) (node (lf 53332555767837) (lf 9445723832432693313544) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 8191147092427720228900) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357615247) (lf 17047289982) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064438813) (lf 990879885126164512) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589652128) (lf 8781442889593360089100) (lf 140752589652128) (lf 140752589652128)) (node (lf 1157564759124410560) (lf 990888681219424304) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 99517413531813) (lf 109964048203804) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691421873) (lf 1062946276330856496) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040960235) (lf 8191201123528620867598) (lf 16040960235) (lf 16040960235)) (lf 3375425))) (node (node (node (lf 756688309476966532) (lf 16912572540) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318524477583) (lf 9150621005030519259220) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241820741) (lf 6936669400828223897608) (lf 6241820741) (lf 6241820741)) (node (lf 7852564533) (lf 10738073632) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410057) (lf 139648580960286) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 16577052686) (lf 1564851) (lf 1564851)) (node (lf 1135030266232471756) (lf 8707502790911056789516) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9445872513899808129212) (lf 9445723847825856102436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191075032088930599054) (lf 139654620758136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399665325) (lf 90165322604580) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134568224772871192612) (lf 8781650055176219508748) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244301) (lf 8707863105269526151228) (lf 3244301) (lf 3244301))) (node (node (lf 11342766243) (lf 1117019159478976540) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545776) (lf 135802840023108) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127639781) (lf 9445732842930482954254) (lf 139104127639781) (lf 139104127639781)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p33723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2262829c55109f540f604a8e22a05f01347a7c09b0efa211c3b9806c9d171aac81e47f78fee10f2718c409006611a42078dcf8fce1fea443c095110e388a6a9c033179b026c452c469112b1e143ee8800910f03ac04888871a3e04cc74548878886111c048888709fa13ec0ca80150042024c2a885551e3222546e78bcd1ea2054c247903110ce21f40d486ab064e036a44ac09102663502449c3b70689221e4438137026a354a443cd5902663d3a397c3b307fd06ae34c86aa832b065443f8893035a06ac397886710c60254443886f022a388a443c0150042221a449c87f088e110c43c84fb10c61384788488786f2036a442c09b0efe01bc43bc8390ee921861488892905320a44438361110920a61b1836f11491cbe80c886f012a06ac431886706c6045471843ab851a083431241959cf203ae41480eb03120eac397819501d606243a6819911290eae1d58195832a21fc41480eb03121d64397c72f10cd20a6075819503120054010905510c6063c829887f10f2153c2788403070e038a0ccc4470a3e415c28d418d908e20a2075c199032a21fc817818d012a0624049817f0a2620fc075905d1e321d5443e887710c14176394903d1fb71a647ed502f81d606340c48095012603b40be819510fe0c240bf902f1e32153c8298862a05f1ca482c903c81d70624075902f031941661988fdaa0af025404983b101ee05f2075c0eb10e122560c48095012605fc82b4195832a1b1c1d5c4470886218c27d9052833321e4438819910c506561d5819510e10eae22383ab0312225420283b306123c64363844310c6414c27e848f0d5621f43958880912b0eac78c832d0656225482a887d10c21cac440851110ef12ac43b4895912a219a1d5c195075621c2829c095012241746859051827638da1d5c75b0ea61ca444a8867110221f4829869507561ab4339870b10aa216442b884d10921f54828901910c621bc1b1833b858a045419d5051869e1b4c36885f910da0dec431886f02624126162833a912b06540c48095012605fc289889510ee21c41d8875b02fa21f407684ab10c122560c481950e5e21c241fc09501260bec17b817c8e5f02540499048832b06240ca8f190e5e20fc8178880907f4164433474f873e1ca4816874f112a22641ab8693063619cc1eb87e1108220fc351439f87320e7c44a902d11390656394905920a20624433902f20be21840ca8862a0bf22043568695012a0624049817f0a020244076817d072e0edc437870b058a0d5c4318859109a1f5419d905d825a04c46ac505b90ae215282cc3c302860632828d0510a9e1d0478c5051a0a2415e4339055812a024c8298e39028a3752829c095012605240a68d8aa0a3062404a8093205e05fc2a78f190e5e2202827c4c302a60462826c19b0135412e3c487e7908e1f9a824c3b1080a0bec0be50479f921dea822c409208300cc8208098a087102404d9041881e066e3c287dd0fdd064e40988450ff103ae0c480950046005400d8093032605fc28c83bf02fa03ac43c819b10c1064e433819310f11f1642087c48fa7215c3e9503f87760a320c6c863031a219a63cc13518f140f6438887d0e66220281bc3af206d40ee2c2866ea073408c16c503784020ac41465035877a189a7ebc21b05e63f5c3d9502d877240b216cc2c305b140ce34d86b30e3d06360c68870a06321fc39e8870906b409410e47b9906a1ee2817c095012614540bf502d812a0b3435f834ca05734746a481311a1140a63f09027908220fa80cc095059a4062812c7b9106a210a811c7c31079060e1df817c82ff05fc1838182a043067c80fc77d203b211c3d25011877e404280dc68b0df940661d68344a023025404980f720211f0e42687c28f931afc391476f8ede1f2417950178fc21ede42087b6906720d441950158cd20c42809c2810621404628c8186a01f0b3434d86bf0cdd230e16582e891833b1478a82531a8122ce46088c30e5e22ca806c2551e150ce616283388527072c10d429185220c14149500b837a0842804c4cb02491c0e0b0815d02520b341a3865f06211bfe38186570dfd401e16686b9069503be34f80ef08da127a802c2cd0689400e3448700880f0e6c1ed82f31fae1f7a201c40705ee100a800c48d09ed3fde0488ff69fff043c0b683109ffb0cac0d3810e87ef0fdc1f283109ff70244133845700820292415c82b0fd320e43f44ff988aa3fde01f80a290071f9c42388029f8f010c7e3498d8122010c22880a49317195c333849293130964052498781de043a075c0ed01d614742238026930b26144c3898b094226324c2c9831312128c4c24983894e12b44c14ff5812602e27f9c0f70a320efc24f86670e453fc604980b70172020c04080f707760cbc1024fef88121f942078fed88f213f23b6c09b0efe1db43f484109fd71e047f4c82f101d3f9e2048579006a10427f2c5df08953f8e08380da9fc31fb43d8c8190f613f7e13c80b09fbb134422547af80621ebc04dc08b01353f6e34086aa816302340584fd98476020a41bc84d106d3f5e42b87c89fab0ebc14a4fd384ee0ae27e8c22d01053f3e11a80829f9b1dec7e5c8450f0d041608283109f9321143ca47af83a61dfc41c87ae840b1a7410283109f8f114420d4fc581de127a7e1c239044e0c420f0c5610b51075e0eb81e1004d) (ReplayFast.packedGroup 6 0x3023ddc8570f751e7e42b879e8fb720643ed47f3905e201a3b5c8390ed51fc641c88048f9721143e54767908a1d9a3e7c845102510f63fa843c8f9b1fcc21e47cb8fe210f2179c7cf05e51e4e3e682f28f231f2c17940c18f2203023b4c793018100463b480108ed71dac00847678ece004288fc0a3087e049288ec03d0835416634c9058873f0ea41cf40f388e603ca804c09520113fce34d8ff2824f02540934123812a048a094c095025104ae04a812a817b024c05e471f8d361c7a1a6c2cd06990d2e166834a8e4f1a6c39347218d361c82092c0950249029e04880a68143024405047258d361c920e1c2cf038502de04980b6814b024405240a38122028a7e2c69f1f89127e34f849ea23711e427b4817905e205a88cc31102120b7c06d51178fce1dca88ac5af0cdd444e024844d0916168c20f50ef899243ba83ac09320e9444613f8310a21f161c2cb866e912713142a88892a21b15541fd910b820e06e287fc10721fd44261fa8058a20f01140f6476d8066094c2bc876c836302343b9878900da02bc02dc0f9028606c202cc05900b544161f182850579016e02d8310a1ff43fc06e5103812211540515101a0be01b418e8fd6a1ff007403f50fd8122115401b80a28ef31f743bc408984a63b1a043c0870026022287dc43921f31b34274483781fa14fc0d2465385e6194c41b87caa1ef08cc18850f585a607ce13881eb83e600640f540b98126018414480b8a1e70c8c06d50f182de0c42877c4c70cdd43b6019876ca18b429c31250c1847a0c42707ce0f02724312707cd250266383a3e8c2f30fc61f4284ac761212a1d8a3cbc8470f2d1ea686087a8a1d743ac09b813d1c1d43ae754812f1c9d43a601280e0a03b0694405d01d1015439e3528764a1cb121c3374e598d021bea690c09309a205d472c4d0da1c6348468681311ac5438e871812d02763902871ce9b026a382a870c24d1a85437e3b9877d908e1df286ecbef17e20c4286dc3d51e494366024841aa0df0254837480f901e20bc3f550d7895e13aa72cc125003a02da689ce591aea04dc6894e59826604fc72c507582be41d235ec6bd0d55435602b90d3807201fa867c3b1219e0612850c3cd214138463be88470ee6344607e806c9a0b341409c812f027a3442682ce11027e04dc6824e119a4e04cc70850d18a8a13a21a4c2cd0691433e17d83fc904b210441250cd88da19ba865c2312193042c03f50c7807e0314071481d803e07b23d0c81d0f4143160978d0ea18710dc41650c1905e1dda85fc53f09cd42f607e8070a177052429990b981fa067a85bc4e70eeb420c3fd407390721dd4038c073000201c285ac47f20893ff60768ffca1671e0484281a4a163011c20f47958f2a21143f250af84020a3a856c7e70f490d1e1668346a1571e5442287a2a0a713148294ff981223fe23d5c7dd0f5542a622590a78bce179433740bb812602ea852c3cd0341428e45a83110d521d92850c2711225427e16f8310a13b14f4272509b81f2037282ec55320b9426638e851ea12f1c5431450958d021c02849c5512003113480050918d720d1a847c533211b03f40d2508b8a5613a2844c10701011f6641787d88f0b1f743c2508780ae3fd2842c82f0f51420e423880aa103131428f507d898a1c5483e507f898a41f62a7851ea0f71a2437d5071812241c283cc4510086166c20d5077812a41d60629008a0e7024c838c057016d41be06284d1024941b622a8093014541ae015809aa0d31a7c34d8522a0cf10fc832c69f0d36146a831c44120c316c431346a78d4e19ba82fc02b00dd1e664178798a0bb1c5428f5057807a021281ec6dd0dd219ba7d9c05d086610aa759c441116f16c431248b587ce0fe418848b3888622b616882cf004d22ae10b81d0913b1f7c05e489b8a76152475948998b6210c421548978a8e3e423e0c8190f81224e0b5851c910f2004408886188d210e4273485590aa2184297853b1f65218642a8fa10a4e3e9a42ac5310a8e14f47cd483f847a042c042482d808e113424684188fbf05940b483108f932064416474f80921072399c32f021d03ce079849e8e471a6c1dc87c88d571a6c391434587061ae437d42e9859a0dfc1748345008a076c1ecc0c5004d0e7e35686950e5a1874384430f859a224a172c19501d6111c2218091002a0084443903d05ca0b741c780db205a04241988b53107e1aac27d8f190e66219a172c887069e06540758093061e0b9439488ab112e226c1cf83d90fbe215c42a88990e9e227434a86ad0e12184c30e88609133065418780eb207a111c2218091113122ae172830f207a0654075844708860244399889989f606d45a9473381d6024404987331b362d4c0a9854f1d251cce04985530aaa1ccc09a8dd302a63d9a399c091012633d40a98d5a85cb0c3c81e81951e320b9444c81150d5640b445588af0e7a22b2355c8b30e6622d439588b685cb221c00a80210d321aac172868301c51cce399873d11893a2e03687878f0e21143b8430f861e3a2c0488d409d1740f409a8f1096a7347c09a8e90861f06540758447088613ec27e848f061e15442a7851516a63a2c78c430f8886111c27e848f09f6065404a809302fe155478c830f030e0c241df8e8a861f3c640ca830f0d5640c282ac2fb05ee061a818d03110f9226644b889b0e7a)) (q (ReplayFast.packedGroup 6 0x1bac27a520f8b42483a942c89501314a0e26087cca50305ac7ff527f8a9e13ea93ec5b5062149ee2688184a27700bc89d52798fce103a93bc4fd0d6a17a293ac78f0fed412e8258410a4e7121424f52578d1e495a938c0c3062149be004806ea4db001c688526b868e1b04225526981f203827f0cfe103a5499e017926588fe42fc407840ea4c7084c15c5261a222497e0bc80b6a4bb133c266923ea4b700d42bc8412a4b3130485f509b805e103c03684792135203685f8809101a3f243f481190006103a92bc1e51185481607e9204a3af10dc8eb52558e2a1892843d0710776421a929c50d092a10a2928c279016547be09491ef024920be02e842b105e10a27efc4651fbd493e18a86a28f6f1edc10e524d86160a3a344c4fb09ee1a2435a866ea497050c85a5249876e04a2923c17520e1491613080a4a48705342969202a4831354269923f8b161674337523da2ea47e491dc78f102148e60a180b2a46f051485a5205809a481291ac59b03dd42fe23f90be8adb08242b681c2a467015c888823702164352401c40f100612d2860c2292181452e26092170a5a3f248a5523188c21f2a917c2830179444605b91111fe948b6144828b062148ae24391caa45305e4913c17b062144461dd9110a2eb14b48ba5225818a04a2911c44b02521b041a352218ee61df48934499893211da90fc0c7092e11da90ec59b2249486e0ee8026a43302fc84d52178292130c08c521580be01841885213809210fc26a84d30b46107a878c17321e1484609481730fc5483e12d81eaa41b472c22550ab8982051408c90ab033d482e0268e108f3313040a28799023148260858058a40f007c0f75205829a14cc901d1f92403067c842878ca3ff1dc47e591f8a3fb00ec04051fb80ce0c428fcc463029a02ba8fbc0af1f9a02628fac4530de2123c27e51f38bbe3f7604a8fdca3e313f409491ef876e1f8a8d7d1af0cdd47b62198047091a037407180ed23d70c9408751e981fa44b28f3c19b013147962c98fc6a3c700dc05151e188ae3fda8efc45723bb098405351db848a026a8d8c6852361476627d81610fc5475e22785932239459601d9164a3ab036c34880dca3a705ac83951d181721f7c83951cf8aaa13ea8e6c09b0337066c20851cb8bc647262f0866ea38f036c06e86911185471636384e4a3871e143fb51c1a1de19bc2f1844aa353177c2ca91a8a37f164c89251bd8ae610428ddc7cd102946e6227844aa357113c8d551b78bbe41828dad1470f0e01aa8d9c1bf0b5e15c28d8c327035546be0638476a35b00940f651ab8b424362072c1d105a6037e072801701bd46a6820919ca34f091410b90dfa0d6437c82f51a58482182a8d1c4d30cdd46867ff8287017205a40b287df1f860fd415e519f90461fd42be519d88a6181c37890ef0895466e0af9128a333096c1179197808a07b401280dca32b0ed43f151938bbe096c30551918b4244928b1c03d22c5463e11b807ea31b1b94337518b88a646263758606a30f00f40839162a30b01242d0841ea3071d943b191818d661c9a1dcc3b90d7e1c9a81dc591207545fe3a486fca2fb02dc02f8310a2f711b424f514788ca451a8bcc5df0c1545de260811ca2eb12fc2734105821a04128a9c4bf22a545ce3c28098a2e3072c208516f8b2a182a8b6c77d013145ae01787e9227545a638a8eb2a2cf010412c80a0a2cb08d403f516388660174040505da0ba1c548a251618e2a146a8afc0f101ea009a8aecfcb015d1e663cc878d015d456e23c840ea2b300740405157878606ca8aac5b1084d454e29384e6a2a30174013514f81de10a28a6d1170821452e40484e6a293114402180a2a28f01347ef5145888a18928a1c273057d41060df9040a28322642188013083944fe11d82bca27b0a0c1a3513b88fe103a89cc1bd004d217e244866e8faf1f5c42f5137887613a22d1c58f0b4619ba89ac4d120b944ce38a8760a233011488c512f9f9213048978118a2631e4c42d512f801e1f2a895c03b225544b6026806ca25708b403f5129818a0492884c3e32211449e0158098a1a7041c8695125889a011c246841ea2470a1c7fa51218066103a880c431105942d602680aea1230934835504f8202042418850458b661742820c5890b5a15c27ffc28701750bce41982f29fe301340584989818a03724c1c4c70992163c337489d8d7e0ee41a3480782a6201c42bc007015d21362d8842a9097018c44c4237844a08dc188484780c602da422c04d0ef63f2c058484180564402381c0950e0520fe049889c907303b47ff482f80ae3fc2410c08b2081207e04590b49033022c822476d88121db2409c039107d201e047904e8e1702444c444b38966260a0f0c69703c116ae34b85aa8b4f1a5c2d345a98d2e16a2207c409081d104e2048412881b102420644118812104219ec2c506791a8e34986a28d2b1a54385470d8d2a1c32384c6950e11047e047811e822f023c08b411d811e047208dc08f0235046604781188167023405942d585860b5216bc2c305ad02b604680ac815f023405740998116026204ec08b0139027e045809e8fc70b3484847d78fc61f5a3cec7e30f391e4e42087928fbb2104410478f8fba1e3a3e6c8470f99004642380108f5b211c3d64769909a1da2402c84d10951fd6426881e8fab21343ea40c190ae) (ReplayFast.packedGroup 6 0x447c00e80b6a8131c640b6851ea7bb4f74286481b8f1e206aa03c13b0139501601b80a0a807092409f809ca7c74f8c25a54018062476a9ffc22327fb16d480553fb8dea19ba9fcc12d01314fde0318026a7eb1bbc9e8535388c64d4a9f7c04127dd4fce0b980c524454fc61e6813d106d4fbe13180a4a7db070c01353eb80ba020a9f4c495085d4f9e07c81a48eeb1dd427453e5850e4b729f1c7f10ff9052e029814b015d4aae955806ca7c3031489484d32012475424980dc903b004c40e53df80ba10aa9eec81b0f1e02ba9edc0f900e14f6612e80a0a7af03240ae8124a7ab0b840f453d380c621329e8c3f307294f3e09a8118a79b3fac04e53cb845a0afa2cfc59f0b1a19ba9e4c45d08b63e4a962c43f25894f1e01e841c8fa30b141d187d0a78b06f488c438987121bfa9e1c54901fa4aba9e0c5df08a64b4c35e844aa77f165422b826722f14ef622b8269014d4eee260813102314ee609e852d097e43e29dbc02f081d4ed62a38468a76710dc88e5253897e1f3c7e5852d23f205340259252a763013497d81cb20bd4ebe10b806ea75b093404d480f881e203c27253ab81ee127a9d4c5950c114e9e0af8846a74b13a48b9d17310214e8e26884972743033423b539f826a207a9cec16b108d4e6e3f4840ca733411c04c53979f860c449cac3e9056d4e4e3768608a7230fa411582bea71f13142a79286a71b211c2898954a6374c6c04e50d9886243629c5c02b255d47ee03291faa713114420c538782ea04aa28dc4c50a354e160998806a707010c20f5381804a006407050e9808a43a40f8537f805e47a29bec54b0a623aea9bdc34702511ffe3ff8468a6f305cc1a353778762060417d8400a6eb116c2345339809a117c85a878726714dce0969244a6e3018c214498f825e05244c7536f865610029b6c30705ee043a9b5d24508be22929b4c1cb039a0dda46dc8e311b2128c46d53678b621742957c04d08be4abc03652078026481a9b2c1430a92067a7a7c04d00563d3a9b1c8e3095a23729b0c54908d14d7e02280e126bb00940f7535b8a6e11a29acc6e70de23d2a9abc52526ab117c234407380e61dfa9a9c15321694d46109807094b7093c04f4a3588aa02924d5c0d701a2009a1b6c36b06da0d7c52d436786ce0d6c4d3835113550d6e1b3835506b628d29a1c25526854d3e02692ab00dd4d3622d8a398a5e11a2519c5b10c4e0a34031849f085d0d9e4d48a3306ce28e29a5c249201a3c52997c2cd05964cba9a4d00d1a814d1e7708d5ca68b330c0998c84a1cf1b9c8735343849e3b429a0c0ed030d4cfe017914d26714cf6246804701c54cee2088dcf08d14ce6017806ca66f00cc04d533588be02c2999c45f1d17013474580b0a6631bbc27c532f87e61bbc1c748079f923f2c2318806a65b161487751e78066479a995c5ad0c4d3d4e2db842e9daf09541298ed69dc34cac7a9824f1dc14cae12482451dd1090e1218d3a894f246c48c84a71241405e02680ac87371ab496d86d3100a216214ec39b053a07e480b53299f964c9e22f80b2a49f19dc9275325a04e20c2991c7d31091410e0199042a6431114544c69d0d36189253ec02d14f701340374a79826602724c2c065085512ce02280da8957030c06d44a9930a12ac25984a9094a29f2259ca7b095e2a22255c4b1096612ac53c5271808a037c06e82cb24e14576026915d0ef54c7e3fd928aa63b215c08c531b9fd6139a98cc6cd098213a298bc7fb26214c5625f845b0f9913fe3bf877d0fd21fec207846908f2149427cc4f9087e13fa989c3bb051d4c4629d8468a5eb1df47e592f50131020607a80ed01014c3e01992b0a61b3fa42764611806e1842985c25d014d4c261f782baa60f13440b1851ca60b00f4219882e89d7203c275530382120fd40dc5301881e203c27352ff8e0e27da97ec10700720f8c1f783f5238e0164061918ea5f700ac0268ff1015e417c03683a701ce0a640fc8840a5f3042c97bc2dd01b54bd600080ae8be717cc27452f38a7611fc2348dcf081d4bc609a92458066026280bc317202d184622b92448c1318242208610a5df134409352ed804e22b41038310a02f087480b83da8d6b1ad435b844aa5d70ea438452e98026007c0f852e7851605a405d52e5886a017442652e3889a112a970c45509ed43b620490eca5bf1ac482452dd80c63fd296dc6ad0e114b660c9850aa5af177c30652d58d661aaa845c4bf211549d60468153098649d405752d3898a112a968c03104a6026a967c00101314b3638a862a8f6f1edc427528582764a1494552cb877e1c9a964c47723914b1e2ec86c70c191c2e020870aa493492489447b5843615f63da857ca58b111430552c3899613da3dac7f50f694b0622284f687af1a8c81483d6a57f153c8b052bda52211a295dc5e32573178442fc49110bd4ade2a492af1a214ad6959889525154ace01592b182760262957d28908d14ab62658128a55745743b852a982c644a28ccc59523314a9e34c85d0a393184430586b523914a96117825b057d1dae3b5877ea547164c8bc52a182d602da94fc16b03694a76375855509f64a6e2228606a5331fec23452978bc6178424584850cdd4a568ae87f8a527117c9478468a5231e3c400528f8ff23f2c85a528d828a02ba945c54308d14a263bc88008ed300443b48790a50f))) (q (q (ReplayFast.packedGroup 6 0x3b5e1268ed6a01b093480652f980724be2044c255011152761438626a2df096c8b740c1859203022f4c56f0bd1510e1d89442a83b0e94a0e54318aaa4cc2985c45526154b7e1d292dea26b058c89a538982f60ef405e538388aa029a820c45527dd3fb61c394308eab1d5482c4aa980864e2254ec4512705269e2f2904081e71a7c07940ab8066102404682c9058e269c54e89a701560234a4e85732982114c37b860d088a2aa47f654c98c12531e37b8baea9531bdc229825f0c19528e17081ea934f269c9728bc3172e18e45d3549d81565304a08c6f70c11476e29284fa934f02348ed8441088a530405586f704be18242b98fed009608ec5bb82c115362d2c4d38435163a52742154fed8066102416482c70ece1f947f68412a3b702ac12f8fcf29810b8e33782e303e1411e01991da930325fc4a8873d13013f3e229941096ef0fbc15f49a785920b14096904681572e740198409011a0b2416389a70492026c3bd876701562aa24d3c9a7172d02ae02e80ab086a1ede01d8fce815701a44d38b9d015617aca5180330812023416482c726d61edc04d877b0ece012c58e94a916951ede019809b0f061f6c3d882eb0c9e0bbc32682c5058e0b0c09c948d06ea0dc45bb83d103a21edc36754b1879e0dcaa54c435081602a4a54536b849e2dc28c7cdcf0821269e0198409011a0b2416389a7231e2a761208a9ca31f269c5ce8ba72982114c8c78b710b2a464ca63518f8066102404682c9058e093c54ec09b29621dea4d3c23b134e090412d8435081200cc04682c9058e026c3bd876700962e745b894b30ae602ac2e985af0b6a00e40e18b1d07b302541ec49a7973a02ac16082c326d652f4a648a9d165e2dfc265805d086a093c40991f5231e230c5ac8139134d52f611d803b0b2a07b430486eb086a007ca5e54cba3621742a5ed4bd010953269b58b7108a62e74a59857322f2531e3048bc30dd618d45e454b38066093ca59809aa6d72e7405594a3081602a459a8c0f00ba10d4a548b5f027215249b55239a47244a2a62c0ed030902ae055813317394a1e22f85471c6102aea628409011a0b24162876b248a1dec3bf877d1f92201c3f487fb022e047405584bd176a528c5d784530aa22e9c89093b508f24a1c5e454c585920b14a628b4b208f05149229047022d5316096813316a9530e375845309f55306a518baea97f132c27d54bda0b2175aa5dc65b035552e63fd94b78a924d52a5ac6f72915476e8ed824529671e0c3d881d4a9631d9c554c04d155152be11a8086a95b12fc28645e98d8217a2a55c61d0a1d064e0c9850ea95300e4954810727c205840ae9089030952560229494a94f11e4a5054a58d5618a2a46c249291945de09a92f1208e45daa51c033292e2e9aa50c039020e26228bbc2c9058a45da3b5c2c9058e00cc3b59244a06b40d4312549f87c606d2a4ec4290072025406284cb201204a401380f7076e08244098310a5ef413c97b549b898a154427b518f818a04a489483b70072041c9eb918ea93300cca4bc45f25e54f5602293d4a92b0b847059493a09e12caa48c59b0e9d075616382c300620752a47d11b224122ae16382c31155523616282c302720f341b8548b899613f2a44c33f02c2048aa43c163290b13440925089807242227e8c03b1fa1520e19881aa9fb300f421b8fd8a9031feca3d547f84d645e2a3ec03921fd51ee22f9310a8f300cc979547788ba4d82a3ac5ed0f954c7e22f931ea8e711fc8a954718fca1fbc7e5877925f506c602681b0a8df114c27b546d819e009aa35cfc3057d45ae8b5877ea8d3116c2948468a8cf11e4821535b88b64d6a84fce0b213d519602691f8a8c746c42eb54618276207aa2fc7e3068e178c30651ff809a47fc688545d88aa47c606284cb23e244a2a2dc02f25e55166062909a90c34edc3f587e91fd21ff44305457887211a2931c27724c544f626a80bb227a3a72954c4d12551515622790b0a8a71ff49b0545189ce116c3ffcfe90ffd513e22f8135289b449c98bc77d262d46162279184a89700f42198418a51f117c947928aa8931f943f78fcb0ef202c414f806ea58711549614fe19fc210429eec14d08c614b425f93dca88f117c945544588c602ba918c4bf2461480e0a69202a887069c9b75023874a1ac419c87d70e110b5e16b9023249d510622b80a49d3b03140914e0b80ce44e2686c7250e460ecc1c846d39c16054c74e467f8d5e1b4a16cc67f05b1341604a809103fb341468641e183fa186c0f0543f888e06640d3851ea87b0c7c351543b87760a521d5c44901260eac148543981ee061aa1bc2e103e150d61da828ca86719cc35142d78cee0b5aa18c321285f1a2c461542d8eae0cb47ed542b84a63b2aa14d05b25b5509e1de87248d2b1ab434a5425876a0d32a11c3b50c5145760b3816d231d1f8622f915d224d014e02987e0a84315440d953cf89824f3c823809ca83f1bbc27d541d8d621a52910c02b009a4884037541b8ae6479a029c05300aa1e4aa0cc3270d0a230aa0bc38b09f9505604f83750fb31f643c054138f261ef413e540f8892110c048832303be09cc461868f0d16181a45fc277057922eea0788bf09c622eaa08c6f70c19503ea0784df09c222f2a07c88b09ba2242a06c7e9087921e643c8026a8171d247ed472f865a1d44397511f82be) (ReplayFast.packedGroup 6 0x3fac04f405f80be497a86ac4c1026a13a2823c69b0d3e05ac2914f7985c239461f783949c0f10fc222860c987701848884c2f80c6211c0b2911098371a7434f8063085d304e6098133027e3972609ce45026a3df25d7c25b0b2a08bc14981eb05962eba607c13921c634847bc4bed9d4204fc75b4bd988da124a5e4cbc91da505a6141816901792f561f783fb1e492f261278f22975f2ebc13f82830b962ed61fa8239057d2ebe7fa80bb0572017c0b48fc2973b041c86a4b9784be50425b8cc970a82323a5b7cc950c6a325a591c4530dee2c8ca544b4b9d8614d475e4b4784764b74141827f108e015c0498039299e4354456810b24660bac59dc69d085d2c7622991c095f304ec8ba4a9788a6181c22284f48fb3031490891288f3f463c9ad46cf88b6193e26187ca8c9b0b8487481eb079f03e49a8437384562a5a1b8c4c1097e3942178d45709d10bb616582cd07250b0e16882cd0251075673881351c0d056e02281eb03e2084c01284b301c603e423c8071222e4eda08bc0b702de4442055c0ab15f22d2c0ea8ba7016a0904019809b0f061f6c5d78117173a1bac36382c5058652345a38373079e41d45b74117816a0904019809b05921dec7e487830fb62ebc26c80ab05e2193c176864d058a0b0c2f587d903122cec5ce837506e20f3c36788490f3e41d458e811d022e130c0ad4b3b8fb200cc05a824101362ebc2299053173a04cc83a8bc91675075601980b50482026c3c187db16960b141618b9d03aa1b1c1ba8133174e2ebc5da84cb163907565cb8ba7016a096c120803301361e0c3d88baf08a62dc45da81d5088a15cc3034bb5816a2ebc2298093176a2f3e300844a976b02d4120803301361e0c3d88bcf16e207543be87fb208611e422984f50a4a2ed25e7c25b172d2ed62b9846908ba181c2ef8bc296972ebc5a586f7016a114c12080330136414c5d38bb51793116c27f4b4b975e1bdc05a8453048200cc04d877b1f920b241628ba716962f2458e812d023a10e427f4bc9a8ce522a5d7cbaf016a09045afc47f20851f665a587d917392d560ba80b696a311e42928e308fb300cc3ec40b5815602d457c4231846201fa58cc4cb16bd104e062804505c2038a05ac413016a2c62209c413174d2d0e26a91a28827104c58c857300662d4422986f720a62d0c22d8bb496a32c642b98413006610443f487fd16a22c748bb8bae96a34aa45d7946917692d0e37b845308221fa43fe8b5108d12c8e22284fa88272c6420980b58ae602d401984110fde1e145a1441396aa2c645d386f708a615cc05a8b2308252d4629284fb088a3f3a591c573208e2f22209cb5108265364591441396a200cca458479082634843f48bd90ffa4d6a5aacb190ae600cc0cd8b54979316545b84b55975e4c3c5a54b4784920b1416186c70dd60dd41b98133079e2d1a5a1cbd501352cd60ba9076965f116c9794b27887e11143074b19816a4b1430486c7165e2f245938b4316322f3c5f68f1c964f2cd48bb8b5517da466c5934bed858a0b0c0198bec96ab466c5914b19858a0b0c0198b4316322d445aa8bed849204fca0a4bc98c121b1c05a82c5058600cc3758bd501361e0c3ed8b97173a52c45e44bd5972e09245ce4b35858a0b0c0198bed17aa092404d87830fb60dd4099919b16692d7e04993f320ed2d0e0198bed17aa2d7c3ecc249291a1f6404d4b2f8c122cbc96294c922ee466c58e4b2f8dda1bdc3638b43183e303c5ac9177261e04ec59787811fd234848458c1296871b1ca638b4b16334c3c09d85430f023fa423f84ec953f05847059118953748ac27e40b5816a4f3a54cc16b01752a5e16d81ea8ca31a3c46145cb8fbe45f22bec7fd28d10bbe2ae84fa85d71a7c07b831085831bb496a42938d3a4a9a05ac0b5052e0bac177864d0ca20b142f58293016a0b145ce936b12224b7414187e316e218242b994b2852707142ca822f0c120ae414187e3122224144a0857d052502d605a82c118762a5c2e584530dee3f3c30484450ae6306a54bc0b505822a5c15c82bb017a089c1ef83ef00be2a649cb4a97816a0b0413f828316962a6c1f7876ba09e06ba2e5c2c10b960ae415d83df07de2a645af8fc322ee05bc58c45cb85820a0c5a583ef02ca057c15f8fc3152e45dc54f40b5858202d422986f71f9e182422285e30bc2164454d90e509f902d6204808b016a30bc3b5804b016d02d61608c3b016a0aec1f88b42816b02d41608c3b16861bb41f88609057e16fc2e5842a98770a1c2ef8a89224618a415c80bb01ea0efc7e14c338b625272617c2c129b6535c09d84d5258a134c54f903a983700cc27d84fd0a4a11e420987e90ffa2f0c5d3845d08d12d0e0a182c9058a00cca6e80990ef61df47e487fb022e30cc60d8c2f168605d4a348c3aa9bb04ec5d74c3398662e9aa6dd12929ad30ce22e803301321df43fd928b0c6a30caa6cc12d23cd535e09d812d166953563b38770a9a70fdc15b54d188a61bdc82954cf820643526e7c4111b9e51a29e7c0ab15f13f8601a8fe0a4eb118c93a479982621e62855c131215547b68f6882ca25f023c8974d0da06634321b6c135279d0d6e1b6835aa53b114c94e514b8262452aa66c02f1a2152f612d94bc915700b445542d7862a0b5aa60c1fb0b5550262a99408a8671ce4a194a7984aa29e29a5c34f2695)) (q (ReplayFast.packedGroup 6 0xb841319313000e00bc91387e51f921fac84287ef0ef249a423c804b27de54ac08f87f3087e0d3c93780710a6612ec19a81a307aa0a8c16b8a36866b050c8948e28823f0524261811f066a03f4299838d0786068aa95c02f1f3603f429f80711006084c24a950b03d554960979524aa53050c83b552788da3f1406d5219829204bc90c9216a03b14b49dc813d203954960a4806d033a001c3d28797242d486690c819caa4703e406f54f1a9e239fa989c02f244e445c037806d042603e498954f1a9e2348471454f199563cdca78951ba4de3b2aa78ccab08163fe403194f10fd61fbc842877901fa01c4109951b1e3a0f3409788371e65546e13182e124d207ac3468493092e542e21494f98b7a10baa78d13b1e654c4e170931327e70094259526f805e3f9c2bc82471fc3085c3f78fe10ef249ba933c1310982499a934c2e10082037c07180f9004a01c41099312a44f1044207857324d11e5602294150f2a043a88dc045213d42a60728d469edb011401784110ae6017c03680710096084c0f9d22705be1e540f940e5801a0394a2e46878c623b8a072d50b01ca1a1c3994b798c623a5a399c6311e2d1a1e0728e792a361a1c031802f2a02125407e8549100611e401f87ac8deb4bcc7b34687aa36542c07286871cf2018c0179501092a125c37a854901fa53c440146f5983600bc0498455098a1ccc3f487fd26c218ec23386f50a9e03f488d88028deb2fa437a47339fce2de437a4687aa36542c0728e7900c6010404988ad272e306c0179501092a127424b86870a9218ec07e880308fe3db42d890f70e2a489c759862527e618aa343c497093a12540318041012622b460d8455098a42a42a4802f01fa200c23c87330d0e53e2a90d2f31e211cce02082e701c6037c012873303dd547e85f843925e51bd622a84c50dea547624790a8aa370394652530da61a1faaa29d4531fcd5466360834aaa2b130c287550b81ca3c5237ac455098a42a4a7c93830dea09b2a7ec5b9085d039631f80e4930f1fec310c7e7227503967428c1b29fa1884072863f00c6261c10b950b0fde1de485e49878c7200bc77d8f050a865452072c63f01c91eb607980e301ba0c944c340e58c4253f4072935b01fa19047a28ed1042e01c43b987e7276e11e426284551e96153c27b40e5805e1fec3fe87ad0fce21dc9db84791da2085c038806f01f200249c1824101c9545e10b90bc8c4318fc310526988f249a2a89c1bf0ae1543618886a90ba1188631095098c723d22310c04129fa00bca8486412a1a4d6c9b084672a26018c31095158b6210bc24a94e781fa539a310c09300c622b49cb8fb70e2a16c431586251d6610bc1448445093a125c18890a921ee1882a89c02f1f5e03f423f80630b624fa440155118e361892a87c47926bd54363fd87e72a1744ec79f5509808253f401780930c8254249c180fd0a92018c2d8842f092a03cc401802708f2076c071550988aa00bc049854900c622b407e95090a9e3d2aa84c093098a112c7a59161092a125c40190a708f21b9c27a5507825e0692a82c04129d949fe262927eaa0316c421754fd8c7e32c2a7dc54f09e953e622a84fca967009407153f3a14e1114310c6a90b321882934c04104c6491e170919f81c600940f8516588fe336a2d4c561233e16a2865c7fb08f243263f393b6a10f02fc934479585c2103c20884790ae65054071832f26b9003660d94b31e1e52cca7e9501001a042e3198f38801b102c0069087017241c401b805701263fe408591e311661e54a7c90c121911e5601b80f129f64fb2085c0572196040c8b2400d9cfe491c84380b920e200dc7fc81790286015c5d493f30622042c03f82131d9638a4799824729ee1304098800d02321e547f3462d8e0a18b2a81c3cd025e4f3c257819ca377023c8dd54d78216535a8ddc4c323761432913d22d017a4a9c9135501a966351a92ccfe924b153fe0018fc9277553f6a598f36a9f719ac32c849329bd53e601b83111166478a926c3072499188622586210ba153de2bc8fe0a9cf11fc40150cba0e202e486594e6a9eb1c542a78762a9e7193c71154f188fe3c42a77c2cb059e07baa76c263014153ae16882cb01c153a62a18f66a9cf421c0c09070a19700dc02b90cb29cb22cc7fb54e3806a4bcaa70c7972775514e3f49452a9bf00e408180c301b953761828180a9b741dc68a54d9891e19baa6bc2df0965533e0f781ed05c209c2a64d00b062152ce02b8093296600dc4568435105d52cea598d4ca98f43c483b54b38c7e52c6972949d8c62357a406c47f098204c4406440d88f2103293ec435102649f4215545da8ba3502a46c3b5051d517631f8d4ca7e700ec02b817927e5432e01d8057219643c2a0bc02503d1505617080dea7e7432c18853cf825e42929cbc17b051602ea84fc09320ee0314071816f02e6427a9a8c4c126a14dae863845509964e0ca0b945ca6a304c427340c981da0324804531384c64f5287bc22321ed4a9e2d9900aa4bf1f242fe450d8292130c2865233818a12ca093c4cb024d193e047864ea4371a242255211908e4c4c96e51c182720682619c5df186546b626592248a8b15148d1c3d10341463e0498057007622b28bec28301760ec415d41e783ce486a8bbc017235943a611582df03d53aa609c813f1d5143961278ecaa1c7) (q (ReplayFast.packedGroup 6 0x474c2a894311cca4b9c13a8b651f011f7e31f800d0236081c32091c50f061dfc3e088770fd2448423c847f0fbe09147708efb28623c1a3efc47f08f2025c0f989e11e0230e461b8faf1f7a1554a1890750fbe09d47bf8e6119c22d960998217136212bc03849e1a3a605ac5b28c2d0b624e5c05d905d04ee0a247838c451f6e085c827855122ae0aaa3efc05723a241cc7fa810d0fbd081e08d800d006627841038241049209343208639054a3f047c08b691f76116c9798ec11f692da67e083f323a605ac2a98cb116d24edc3f7877927b606ca5b4c47908fe50c479f4207801a046c4f08033012e026c82181f30efe11e423f87e9082218e42b986410c7e310c6208fbb1f6a3f04022816b0aa2131427c907f28121d340d98101209e02ec87b82072959278631f80330c82278412082491e963c845b48f4508b64bcc79f8ec185c24fd25b4cf4b244e44d479f939f1c5927863208093208611e423f89e100c6306ca8080f303e630dc85449e182d630b403193970176540414489e096cb336c9138ce893c316c482e8c451ea23eda08dc63f001a046c71c8e85001a00cc04d877d0ff618e43bf8877208611e408d809726b611fc2a4864113c23ed47dd8fc10a9e246c998827493c3278478092e52a2e33824f0c0632a02211c0bcc51304de246a08dce85001a046c01989e10ff618e49ad864102f21fbc3c28099025a54947a24179a24211fc7a48bc11e8a2ef479f81791e952786019877d0fce0264890812d08f253da08dc00d0066026c821877f0fd218e423f811b16d22d9475f8eb50c823b040bc8ebb03e7116c2978d5282f3011401984110ae6025c83e817902f643dca67801f03e5046e00690430066026c23f877d0ff618e43c090850ef63f2423c854926b6354c320811b188631047da8fbb1f82011484f854f1cca04b44f08ce7108e03f49b249e1886a278208dc11b2a4a3ebc61c8e61186e446aa92c84702ea38b208dc111025a046c0319501108e4b7407b83bb0301046e21c80632a02211c0a185130a32046c9e7902312e953de1248e2d08263c82a79cf35231e38a2a76c3ad06fa1f8aa56c1ed03de09c41c584f8a73343c405d52199dee486470d5217825a4e6490b545d837e009a90bc12d242d4dae30a850aa5cf18e4673464d882211e42b9864ca38b5004768432186420c42762c2531d89447e1378914a0db116c7dd4e39848a3b42616d32120d12186031842b020b4b741069210801b2184082800d1c7238a45e8d4ad223d218671c803f10c2211a459c47f28b92186973800d020a05ac9b588b302162182459d36b001a05ac9738e3920da0444082840b11662f445e98f5f1db63d84260847f1fce149c3f58fe928e6139409b86c7185a3c72459c00d020a38e4973936b20da05ac799847f0982044420588b3014209b4a7687eb1fd22eb45d48f35185a149c8e254ed9fce44ec64e48b3820a003471c92e702d64dac08888b304da0282459c05720da102c0499405014609044598b9d04263b2ca7b81bb175a009c31e8c2d01e6031c79d86e90dba3d4c337536b801a4b9c71c810529da3c741188cab26d611fc26081370d9a5176275913aa6d741b479952e7820a3cda90cc5db231f11843275099818e124a7b2c551098a42627a8c5b1134e1544262849d092e147c38d866f0b3228da71cc1051a8d21862048f611db63d94230886097bb05ac05e47338c461742082c00d28ba1ccc0824861811e130c2ed92188e6721848c78733007e102488f939d17ba116c2978e39097e44ec23f87e50fd63fa427285ef29e538e68368f1097bb41b488f840b1ece2f745ed8e39227611fc29d84c10fd63fa427286c70d9a30b47a8518f8c7e2182616d2e70172172c82782dd07d6037c1c7898b0699218601f886108b630b48c7852928d21fe403187cf26d5463e8368f3e985b218422d802f25e602e4973886108b614048368c2d185614bc23487fb0fce4edc031950108f203cc8c74861a0da00bc4309525273a3eeca95c45d25e52186836911f25ce02e4a92939d187230dc730853b08fe172c43081371efe018ca80904f05ba03cc06d5525a73a3ebaa78c479276d53960a18846a95b004c0af80b6a6d7211c96e9211028608349f494aca0e3261ca344c47816e007406d8321035d2e6e16f80de820b0034a2e8b9b020a18fc3994b9b820a542478a4105988e329405c92e700ae00dc838816517362e640824c478c7e311a082c105218201fa623ccb101724b9c02b803720e20594a728641188e01fc5e090c0988f04140d481a70d321a6c3b18c46a6270b7c19952698d3e1a6c290423d847a4742913c16b20f94866a068fe6a31f413c06e50ad88421742854c045107f0374705828b8212413c145883ea03b01144594a37862243dc35385d090571b3409b84e88fbf0a240b28777916a06e2118c107046112ee079842e8463015c118803b00fe306c4238221231e1f7a118c03b021a08c208fd42f01bd03961d7828e801b003407290a9023e3c3a19ac411054720ac2fe411f9cfe53c46558f3724de3b2c1518f35023e3c741e680fd203a3cca151cf35023e3c741e6803f005e0a8c3b987770f2e1f9c842840f08f24dac90c8e2885af018ca8042a381fa3cd408f8f1d079a00bca9285331c5241dc9b5814308f2068c856840e823f41042ac80fd2082) (ReplayFast.packedGroup 6 0x13da913c033209a042408092268c9b0fbc3265227845e0d3401984110ae60a4c91683e3045e18c431d92271c0a2c542d891fb299148b61a682bd244f18c431d8b152026381290cc22f069a00cc91383e307ea413420885732431489e117834d00660af48268033082215cc5b491b10ba216c42da8295077606ba8e6c573239948661498033081e2da423c91b124e2474e2da85d09fa301747e851d18d321a6c3b151c59e3a456e12b94a2815b06dc12082bf0576084c13b80ac90831194026877b0efe3f2c43b80af0162210403650f5a1ea06e28abc4631e69450e026806d00de03e410981b3187330e415b40ad809a417c3b881b51f9602b2882d12f0ef5404e8829012a21b1db46d950f581da06d27bcc2571ef1101e705831084f709ec20350d18eda36b21a6c34d211310d402e9088909b16c442689850e2e3f0a852d3d71f85136e1298c98869b136c1a6876d1931428e8ad9430973b2d0c09544db845e0fec85184db221a0d345ce84db214a32ac854c6311965429611783fb057a09dc655803308be026c0f9877b1f9602cc0a1907d195d136e11783fb09b6428e12082be89b72e741a684daa0e7050c0da44db845e136c825c03b1d8310d49f544db9d823e04019808b0812117c04d90ed208618c46a9877b19ba136ca3a4ec1845e0fec7608f8196be333a760c0330116102422f809b1aa643b4821877b0bda15cc3e58293097a136c55b845f1aa614940f98cd90e2a45843b185b1092e1a948624b9d869a0fec5ce8241279631a2326c257057d0d361a683fb0c9a3e043b68ec10eda0134019906b20861dfc3be88770ff601b4616847f1de13e063268f811d8b094c6d6464d869a0fec117864d20e63b1412082551cda0adc5d48bad20963c72762c04d1d8941ce326822f07f63e041208255056e2bfc57d8dbf20970a04142904f1f834f5417093f29f030d347b6c03301361dfc3f4828a9dcb11fc6ee464d845e0fec45f8ee5048209547368f1d056e09dc3268f519fe2119479c464d80661e243c587e710ee19342074ee5917e01341a68ec5806641ac821877f0efa21dc3fd806d185a398623f8f3297bb166434581ea869b2f7412983fb069a3984760cecb1cdb013412080330d7e09dc15b821300de17dc8a64e6184aa09041fd822f056e09dc35f8f1d0dde3de235fc03308be3fc42fb904a869b2f7412a8253048222fc6d6855507f6439c4d3822f1b7e2bfc57d82b70dde0e448778281050a1d8435f834d27ae428a622c7fb188311e493c484d8b6221342ea898500ce1aa41888717850a1c5c31545658bae17542b285a497bb2f741fd8555036f00cc04d877b1f961dfc43b804d00da03e40378213036e0af461cc14304ee405a61bc1430365210607383a704f62102616c4af26a92f768218479286200cc04d877f10ee0fec2f58097117e2e748a1821300de01c4025884d0b9a12c41398920973b22fc1fd822f220a0af414090ed0ae60a4c2d885d10d52370c4f0cafb23f60c440f99501093a371a45fcdc30c62372a3cac7e7291d0fae02687730f12417c7f88213117d02b60a180ac851744ec6e2420784164bb20bcc47f19bd056e36490d082370b8491940c3825a506a006c0c31e2a030c006815b1d8a056c08d800d0eda030c82181f30c6211fc76f8ee31dba05e4913863b1dc905e608d800d0eda056c06181f31dbe18c477180971cda211c03195010a9205e20adc11b001a27840618093008a081c3ca824100c6306c45686311e2e540480682e102b615cc8f383eb01e6382c14580da87d7306c031816b25522f7424e8e23051248b409a828b07d650847884795840e046c00680c3208643b40f984790ae6018c5ce95011e2601140498063115a306c3ca4207823600344f080c3006630b4031884725ba0eec3188f172a02403473c849501ee152407e880308f2104c1038181025a144c46e4c2d93c2003404b80450236030c0198093013607cc3bf88770fd22e740318c1b115a39e478980fd1ed92e7608d863101863c5a5b4c033082244842b9950e93c3046c0618ca50c6220fe9728f16840f40342098e2282373c3c061c11b1e6e081c08d800d0186546c3efc76d19391e560319397093a2f7491690f705be04249af40c38f2a2784006824d0186024c022904308f2018c60d9501115a03cc41f4795801a2784126904308f2030c0b58093008a018c60d93972a0202ec24e88ad051248b48278b9a847b154427c42078f2a030c006811b049a43b42bc8033275a1dec12691d30812410c23f823117022e147798ef120ea2e7411e92188187046c0618f3680e7085c03994008187003412690ed023615e4765800d0066046c10393ad0f0242143bf87e9049a1f7c8218479108e050c061813916d1030e0618f1c8fbf046c73f4207823600340198207185a1f7c77a819b280130b608d8f370236081c2bc8eca96d30f340ce84af21492d9675685791cdd278608d810a840f00343ca824d040e43b23efc24d21d90dde096819e840f046c73f800d00661e549d687830fb615cc126811b012e410c23c85f5046a081c78e813906ed081e01d8235040d1e5608d8f368187011417087950186038a1bbcf1d079a43d41bb420785c252cca67411b8c7e1f7c006811b040e025c32086391f823c14a0082450efe410c0f9887708f211fc7dd8fb520ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1c2d895010c5607cc28c8e8289b7136c117825504820fac60d8063184636d49fe80bb1b4216c415b95010c563fcc07b83f1173e0fda6d0c63104aa3c8c318822f006636826dac22f04aa00cc14386311e4636866d09127025a38bc8ad8d210ae61e7c7a34da180661dfc3f485f70821308e1f584db04aa09040bc8c1f0c6239ec05d8063045e3a1c2d882b72a0218ac1f88ff2983f05e414386311d0d136e3b683eb09b60a1c9f544db84aa1db476383eb00c602ec60d82410eda136c2d8950116e618ac07b83bf1fe63f0c5acc3f1056d136e318876d1da50fae60f8cab183e05e41f58dc31846136c019804d20d61dfc43b806f042643b42b9876d052e36845ac80fd205d2d665ac8b5b1f5a3aba6d0c5b105720af431585d104ae36841d98c67865a100226dc17909b5308e1208c23285530b63f391bc983f0fac0bc8c1f0eda30b422f8c671aa636d411782bd21da15cc0bc876d0c62117c6a98db5045e18ec2a48c951b42325a6dac549190d319e3b6824118463262616cc69183f00cc60f845f185a40bc8218c65895e354a616c24107d6308c12a8c1f0eda30b473683f11d8d30b63b6863b1da9062e22f87fb0ff21ff43be8fcb10ee449c85a818b2259307e1f58033185a026c3c0908521da15cc3188179183e08bc63282b9057a095c1e18da11b52319c6f14da18b6218ac3a885d098cb30b460f822f0066026c3c0908502f2319415c82bd04ae0f0c31d8f2518cf04e42a4908c98cb18ec6d54c1f8066026c3be87fb0c621db40bc8d971b724d6c2d88db50c561c5460f4c2d84823b14611c22f0571278607c811a917f05e473f464f8a92354a1f5c64f1956193c1f582771b86013445f906b0ef61dfc7e588771fe2405c23284630286410c0bc80331bea398483e8f34917f0fac327876d1d961afe120825529260fc478e464f87d605e432786bf08be22fc6a98549191122fe3b68c9904820954a4983f1194d1afe0bc876d006631946338aa5154608bc35f863121da026c63b85730efa0a1414085b10ff61744354935b06224d9c63946bf84820954a4983f118d9193e1f586bf045e09dc3278c2321da15cc14988bf050a0a042d885d10d52278245fc64f117d308e120825529260fc46df46bf84ee4344327c03308be1afc422809a87d70fac3278cab045e09dc0bc8033185a3684026902f20d603e43bd877f1f9621dc7f88465184637d66888eae9b4305e40198da11bea43b404d854b01fa15cc3c0915b210a3c741e88139034930b6117827702f200cc1208255057e3c741d793911b8630b414085b117522eb473f80fd06223a2c9b39156985b370c01991c50ae610443f28fcb1ea1193e0bc942b0fbe136e019910d205e1db407e8e6e87d748b426d822f04ee30b42d8904d21da15cc2e891b103d60abc327845f07d530b6019904d0c62410c04d877d0ff618ec7028c2d2665413635f864f8c76373226dcc1f09b609dc3274c1fa09a307a8e2c2552389193e35f8ec48bdb0fec89f417982f24f940bc884702be4e74989948f00661024a0d8f471c5e116c876809b0bda193c3bd531382f24c4c96e5463827e04cc72753f589ae112a989d3f5045e05e41419463273a306c42394ad07f64c4c617863117514c4e354918303524c4aa56c6311e754fd60bc939d108e057c2ed840927ea3f9c31894f30fc9523ea47824128c651d47a683fb2925523ea31825517aa0904a479493845e0afaa47c25327e90dce12b8372a837506c79c547584a63b4a19ac5790669518e0bc93e50c7618bc79c541b975a2ea48d04b6996d23b4a9fac6311d954fce14382b8a7d718c476951c38bb6470a9e5c5b122aa26143129035093e199c355539f88c61f2a9cbc05d08594d9e8fd849d085d44ae884912a98730134896905f01f2084c61c81aea557013495553658d3618aa9afc4bf09c94b9e29281b8a4f3009400c80e2a4671dcc3c492faa45b18ec65a5227a0ee395272cc5b120c6174431384450bce396427e521985960b341c6504b845e412a87fc7e7081e11e487f43eba0d61df41f5501380723b02611c5b1184505e60bc8fd38072377e11d8ec0876b09cc5da434d8e0641da15ad2a91bbd05e60bc8253056a0d3476582531932095431d8bd51cd90d3615a8ec502f10ad60bc8255048208bc1a68fd31e3a0fbc15a82e127aa2ea45d6838d004a06f41da94929fa708bc7e982550c9a329a7e9c2411fa61afa1a6c179045e09543268dbe82f30d340bc9013209a0a5c3ef8033009a41ac817876d21da410c3bf80f916fe2e0c2b9847910ee21040378ef70426037c8d89366a09b00cc04d845f0efe354c3b690430c7621dc65184af2259404e0bc834d1b86307e31d8dbb16d315e48764179806605e48099219183e08bc1a68033209a10445b4857328c5307e1a6803302f2404c60f921981f240bc6554a9f89964f5c54f4fad908241aa60fc045045e0a5c3268f1d183e3eb42e085b1084218bc82184791312395409988da9f5b08bc611d0ed208615cc23c9218983f07140198cd7183e308c835884121da410c7d6857308f216c490cd4cb26bd404e0bc8dc2953f011404a84cb2252031454f4179845e0d34019808b0812486407c92270136117c3bd877f0c6243b48218d530bda18ec3e588770ae611e429284bd052644b4564817919d60424080901320c6) (ReplayFast.packedGroup 6 0x4bc42078e1909be1dc489445c58ae60904229929d22f23c9431a8bc88afb117c12080c300660a5c7748bf719862fcc026857d08224cfc3f287ef1f961de47f880af14f609dc0fc83a701ce084c10c8793056e1ef45ea863504f915f622f80330812022c0e481cb244229ec826801110ee390c3fe92a928d23dfa15ac0330812103c41087e9026a1ff46c69469056902b605682e1038a09040618033045e07ac2b9859508221f943f78fcb0ef215f42e28b6719263ab45b1845f25f51716117864c8afb08bc061864d1b4d11ae22f9355015e03e40e7c525186d030637b84530c1d02b605680c1039e11ac01984110fd21ff43f787790fca3f2c1208e7f0066117c9aa8525164615ec5b883f10dda1d9415f85c90c1115ee53d92631fe111ae12083ef057609dc01984110fde1de43f28fcb18721fa43fe8cab08be4d54059852520e5073e01984110fde1de43f28fcb0482030c0e78c931d5a0df60268a7b08be498c05841cf806610443f787790fca3f2c12080c307de30e41be8cd2818300cc20887e90ffa47148f38d99048203040e78dc287bb525c65643818cc6124a1bec3ef0fd21ff43f787790fca3f2c061803326aa14948a18cb086371e6c53d41d59dea117c23541cf9b8a04d4a348d892552371a060caff07de4864a0894a90dee114c2c88445153502b61208573171a02b4060860928221b1c37681cf039615ec910803301321df43fd81d5192e323c8cb8c8c83ab0a5c1f788d7119623542e688e306361d14351902907b9073e01980990efa1fec0e78e6f1cee465c73841cf87de455a060c0c30066030422f80990efa434423540ad971a15cc120857d0c124b14a0886ed015a073c0e481cb211a0b0c062912902520cfc1be8381057e0aec49a822704720a542e285df15122da43128171058102b60568e6f1cee07546438e7108be1504894804d0ee34d540a19294815b0fbc5da9219057e0aec1098277015a328c64e8c9f0a82117c9aa81350ff231ec7e59238815b09dc019804d015a01bc292877110ee3f2c3fe8ff126aa11942318b851dee3bcc2d8828526ce2da25c7cc79191d15f60618e852412072c0e480c30066022c2be8f371962136422f8010971b15cc12080c3171a4714a08910c971b15cc8e28d990482504496283ef24320afc6e28aff026a362406293d729123f0a235cb8f171a48cc65040c19dea334c0e592208023102402680c100de1dcc3f3801108d6103a904c0c31da147160618dc8a2af00cc04c877d0ff6455c6518c9d193e465e2a09354a2af00cc04c877d0ff61e047f4877f10ee1dec7e59221225a427c10980f902860adc0d982770a4a3fc49aa843909d23bc2886c03301321df43fd87811fd215cc1208dc90c121b1c3768dc51b8637342a082f0a1a3072c9108cb0a11b4234019840901160134037877310ee1f9c00887fd081e11ac868813509be4d5471450d19e66117c060509f809a405c037879b84ee084c15b457d9da2072c79f8f37196204d40268e2d00de4aa443b857d1e8903a67e58ff081830134037877300224d3c82680e9028203043cd508d98fa04d46564b89993e2e24919504d809a4d3c037811329a93f5e01c80832412021a7d6cbab05720afc1d783f726dd3d461d986289cdb1b6c3b04e118822103c2b98479232d37d613982b896d30a045b44db58066026c6d0c77d2971308e34e86990ba9307e9728db8981f0fc415f4bab85960b3c0f44ba787e2524a5b4c2850621030e7e980c2912b511c44a930e917f1044207857308f2011412b92468d7f11fc6564653827204ec6604577819a19ba2bac2531cd50fae14983ea88f73f6c0d5868309f90fae0f7832185960c821e2c57308221fbc3bc94cc86e700cc8ad82e127aa15cc012841109661fbc07c8779225906467088098823b026c3be87fb0ef63f2c22f902f216a06449aa40c3823a32ac1f5847b01860f1408e884721da15cc0a182971b423c74019809b0f0242143bf88770eda2e9c5d58372878b1db408e8eca86e704e407e94cd217a06740278051062e0f147eb40c3823a030c117942a8187047412a8f1d048211ec1f5942b06e64fcc0614373a2b615cc8f3812d02763ccc83b8e288187030c96e83ea81870fac08e847b2856095478e817905063ce435f8f3b01863cd439285390e0e15744ba40c397522eb413f8175245238a4061837289b7407c04c447b917e047608e83eb00c6448c85443378d5248a20a3c061254d047626d90ed0ae60fac60d8063183e2da4117811d27fa02ec0a385b12a0218ac2e880f7077e14647f986a9093e19b41884147823a02ec0a190ed0ae618c40bc8da10066026c3be87fb26b61e04842877f0fd2410c23c8063012601144568c1b01fa152489d819f181e04e4096909f1c89047611790ed0aea15dc2b98631050e00cc04d8c1b0f0242143bf87e910ee1dec7e4904308f22f145e38bc301fa1524a6690bd227611ec6a98007009e01447a0804522b610e484f8f231c5e04e408c81a5023a051c18b83370ca52da601984db01361df43fd8c1f26b60fac0318c1b0f0242143bf87f10c6243b42b9876d16d202ec61185b12a0218ac24a80f7077e14645c580fd0a923f0c25c86a10ba1308e0a18f0302ea03f42a483771c412da61438b68983f0fac26d863102f2307c6114da1845e456a611c0bb00c6)) (q (ReplayFast.packedGroup 6 0x3192029d1c50022030c029807f19a636d4649407f806640bc835877f0efa410c3f487fb082203f4257935516c9014e061807f19a6410c8b280330136117c27f86c7208611e46a98297018602b43bf87e9082215cc3be87fb0ef63f2c3c187db0f622af455f8ac1157632840c480970a8e07cc25084ad19d233841fd94310db64aa42628cc328120d2402980b500120744169827306cd02d6262940907f6117c05780b502860424080907f1f86502c0644053839a4da41ba829d07320c5c1ed8053016102b622f8d532086137c66d84790a8e07cc6748ce128624aa49a2407f818600cc817906b0efe1df482188770fd21fec53d807f015a1dfc3f484110ae6084c23c80f901be11e425884a501925064a1891b0819317442eb842113dd01fe019906b0efe1fa481790430efa1fec061807f015902d622f9355039e02ba056d13b095e4d547ce407f88f203e406f80330efe1fa4208887714f61df43fd877b1f9601340618409015a01fc22f935509fe02bc2928fed186d01fe7e5809701163bd40e3876700fe02bc2318fa304e60e2c11e40ad80661dfc3f484110efa1fec43b877b01861024045857314f6084c23c8fcb009a12bc9aa8ef5038e1d9c03f80af202e427c232827707de0fec72c8fa880ff050c0898afe80233f4c05a8045045e090403f859503da06f487493a900220d3c0568189254a0ae41d781e9080102b6120801100fe02d4145822f27522f742ca90e9049e02b401980990ef61dfc7e58877019239fc1be8c88819310244108045048216548bb82f101921afa178c03301321dfc3f48877009a426a145c22f27522f742ca90e9069e04cc09f828b1d024a9415c86eb075e1002145c0450b2a07b40de9177258a0324715870322510326022859503da06fc0119177258a0a4c5d58453253a2c7423d84870ba2175c210857a816b0044127824100fe02b405a8033019202643be90e519322dd422f92328193093c1a78241026604fc70a8ecd235a41dc22983b728bd02b605681391b5a0114117859527522eac95282b9052607b436383af004606f46e18c69052a449c8d487810efa37147f487fb05e102b66d68045045e16545d592c5052607b48bb90e9004606f46e18d9918d202b4893877f0fd20a2c2ca91a9253a372c31a8dcc815b0d3c099813f1b120d346e2407f8022030c01980ad00fe04e48e280990efa52e479b407f81860904064823b1e6e3a1422f807e819308ec01c8da7161e2c4406440ad80222c8c09c80ac96474714061803323ce02643bd877f1f9621dc79b8cb117762efc22f93b0815b00440618dc91962093c12080c300664d0c79b8e8517762ef45e08bbf045e117ca3880ac95ff41dc7294a9b88c64aaa49ac1cb21791dc606280da8c9b04d4704457ba58a4b221e2c5730f3d0dce21a8084856b368404c41d5886a10a2008cfd3002101fe01c8033020e0ae403f8277009602c487f8788839316548ad40c9820e01fc88482be802300440c482410186032478e81c9038a01141178373056a117c0198bf719862fcc0ea916d24650dce11780450312378415ac59527524a9415c90e903da0ebc20081bd03d30a543a68eb32325072600880c91e3a09040198dbf08be07240f491e7013215cc3bd877f0efa18247e588770ff615eca239355198215343758f2483d3329c0eac45f0066062c0cb846883933c7406181d51985032612080c3006607241178ba722b615cc2ca84110fd21ff4064837319a633a42a69354819300cc117915b0ae610443f787850b2a011417081e90046007c01280c318ea2c4495991271bee04b49c882bf0572036c6c883df01924bb20e4c0c3056a072479b8cab048200cc204804d078a479c04c8821244215cc3bf84790426182443b82bf225a0e1ca9143c582763ccc1208033078a504223bc7ef0ef234420e4c2410066117c23b81c90c9a479c04c85730efa504430487fb0dda511c9aa854d19bd1936120813b195a1bdc2298b231c0e2d4427e41c9848202d422f803303164ad40e493550822065c2b98099244250443be81cb171111de0618cb103ab117c12080c30066062c9aa81c90822065c04c92210efa072c0ea4197831e065c95542f18a860bc215ac2410186372415a91e7221a15cca0842b5848204b409d8dc515f62bfc6c494110dee114ca5485912456522a056c4110ae6011470881ed037a1dc2008c0ad1e3a09040618033002208bc15a8d9d1d3e322c22f82b9039209dc207933308f203e48cc42b5845e3c741208033056a17149d4864d008a09042ca81ed037e008c5ee92c522ee07ac5d58f1d08ee525c660464d845e011412085c50b2a07b40de829317561dc4326479b8ef61dfc7e588770af5193612080b5038a3c74019864d1c211dc682783e3057d193622f87e7174248ca23bc29308ed17160618f208afb1b6433742b5845e09040618de127522f742be8ddd1dca0ad22bec045048216540f681bf004645dc0f592c5160a2eac23bd29d163a46c42438477215a175a008c0ad002239ea0e4c7e50fde3f2c3bc857a802302b478e8dbf0afa329c120845f0066004420887e50fde1fa47e587790ffa3fc453d827704260adc9da8bd4802309042b992c5016a117c019808b0b8a19340e481cb24424d3c0088135028644a4712464d809a117c0198b7d1dce48cc3be87e70132) (ReplayFast.packedGroup 6 0x20449188785000a027a5eacb4717a92fde2469125089a131490f92e309fa159c3714ba18f46067a286cc9f004d003e29681492376143400794e110290d06062834102512c4609e8b10866f351c63d8337174120c642387c9828642e219bd10100c610c49b885db0c5e0cdc28980b6866f00ac690883101321e047f487830f92018c218842b0b5e16d49b88497093a024c02388ad18360cdc79d83f1207a31e219bc8311e3a095419b8bf71f424c6472b433780c610c421585b526e2127404988ad183617ac1fb8c790d8e17f42b9841d0836400c21f8711066e147a5d0c02b18f6440461b855908624dc40798ba11062325a5d0c063008e024c0138431085616bc2da8c9f1e3a04e404c8063086210ac2da85af008e024c0138c9f1e3a184c3c08fe90c5e2e846324c9f971a070a64bc55911b92e860318047012610c421585b5115a306c5d08c8785f6045a63dc0c31e4d31e63b287610d521c641884c7387d206aa638c3f70a9e439c33787111cd931967d093b91f4d30e6a72819e986f14cc29f8f9a97ef14fc7d04b718b362dc25d0c06318360fdc5d086a923061d8c14183bf01750cde19b876297e71e047f4853f09d92f560618cc6974343c4917831085e30bc45d04bc194b63fac2764bbf80624a12206c57308192eee3f383b6975716449964b8f808a095c11782e1171d2e9e06380e285e3113c0238593083e12241784ba181261234892844d0b0e165c877927725c52e3e071802527a92e36117859b22b52e2601f93d8873300bc22986f707321f943f487cb0ffa12f48ed8468839308bc0e44b8790ee53325bec25d13192dde1bc82b696eb05d405e4b718092113420d4b678dee215a5b2c2130ba11f6e22987da96c71314a7d4b518a6e1b3a5a4d4611e652c8e0ba92ee96231b3427643cb879644c2587c0d903d52bfe01e88ac95fb04cc52d46cf89860524096808b08c2485c04c800f0ef61f3c36786150a1d296e0188a5a95af15644aa4acf9d92094c6a24ac19e36093c7644abf959e2b341884abd95ae2b541884abb80762eaa552c6351aa12a8e22e845b1afd193609d864c939b04b472e485780661f9c1cc4831825a04ec7274821898a114c2a787b48fc7097c60747db8dee52fa3dac6eb09f51b8e37193fa894b197c80a408981121292381c2e107190a7614e8da30272377235fc487018e03721dbc2e1076d15ee5c7813b025a320a2b1cb4902762e1a1dbc045076d13be2778133027e396a277ce43026a3dea258d27b025112969a18f2088f71194955440182c20cfc09343dd828a215c9dd43db87b604e409f8eb487b73a7c09d8f7a876f1044207857308f2467a1ccc4110ae618221bad0e51e390d36976820b06210ab63758555152d014e17c8052851704fc40f422788a6381c27d41b7826a201a008cfd30021047e1b489cc81574164a1681b880a70bdc14a401180a600440558e61208502ae02980ab002201fc01983dc80a702ac02980110066047c8e681b7195600cc81780fd1cfd06de22f8d532086149423c8a970dd6117c6a9807f0a92151c64b411f802200cc8e6801100a602ac1a68453006603241ba8f1d07321dfc3f4840f08f20a2c117822704720edc15682b3036e13f408f80f9205e2acc55a83da836f114c222860709de06dc65543db88a600cc1a68f1d07321dfc3f4840f08f2526c3bd87cf09ee13f42929007023e03e482781a9205e0f046688c810e0a118c0a99514876f032422992c50c1213dc803811f285e06b41b34399806641ac04f813319010a2e149828b0ba2175c2d7842117520e64223844523390e6622991f509fa1b7c8d7437580a64a7400880ab08a6410c23c949b08be354c821803303e612bc2a3902f19c90d36229825f0dee381ca3384fc81573f4c05543318476097c5bb432788ba193a178c25f0c121bcc8e4429d827604fc6ce411fa332047a0e7c033027e438c070c6cb2115032622991ad20ee0edc5cb83470fc6178c30340ab8022410c23f8dc51b860044064864f08ba07cc02984530066026c3bf87e9082215cc821847901562a945518c7318ee13140e785df22f20a747f283270662008400a80e081570044327845d0a9200cc04d80530efe1fa42088573172e1e0484288770156030c14b80fd1a2242f4028804f1b7e04e40d2819f073a0c5c1e8864510622bf43c940c99b32004402980c91b850a762d88627055a1742145d29d08a60a740849059253611ea064c0c9208611fc14541cf8bbe16c40e7903526cd0a768cc80df283207dc8d8428b9eda31c20fbc25f2725073e2ef85b116d2189a064c1f30066026c3bf87e9082215cc43b904308f2114c5cb80c9045e08e40e780df285e181c0f4c44509f9073e11c8227042603e40808071154a2a8c6398fc310721544a4f40c98066026c3bf87e9082215cc94e81f3208611e40e78109019215446e340c98526114c06441cf8066026c3bf87e9082215cc5cb81f3208611e48cc80df283217442eb84210b6212a429285511aa6044e22e8dfc81932a5c27b8fdb088e111426285d1161616bc8ce40539fa6014a056c10722564bf2029c0530022471405680b5818632c2056c045038a030c019840901160a5c817906b009a03e43bd877f208621dc3f4847914f6104418e867d015a1d9c05f80dc815b07dc2b187b480ff410c019902f08be))) (q (q (ReplayFast.packedGroup 6 0x1e403a802687270ad4438894f02b60a5c04e94010ac609941c942b586020bfc15a8ab095972b2c0ad864110e20a5c17f82f5059a0b2c5668405186a1bdc1c74acd8602056c14b8acc89ff00cc27f809a95972d342a184d902b6190414b830105fe0a3c5658301159b0bfc1478ac58bbe0c0417f866d06062b12565c2f506064b94087855f15922af607e88c69267113c2c98606915b4d6c4108c3c90e3056c14b82ff05ea0ff45a682b506022af45cf83cd10e20a3449986010c7241845e2487185fe0bd41fe887104d6018c02288ac957b056c4a78abd16992b162d8925514652af614b82ff05ea0ff45cf83cd1225253e15a815b129e2aee55c8249173d2a8621c9300929f056c14b8241072523be22986f7098a13f20f8c04904ca07c215ac8ef056a2a844a7815b15562e8c5b9926f277a2ef215ac15b15420a5c17f82f507fa2d345cf83cd05690e4e17f82f5059a0b2c1c683930dda1012550c94f17463fec555802f02b60a5c0068b4d27862bea4a7c45123c6010c17a830305960b4463c4933859a0b2c1aec93312760d744a74869958a085c5c842b596e60a5c18082f5047e2aac10b890682b72e640ad8b4d056a21a2477c09111dd21a657d845f10d22a840a2812d296e2a9e3fd92f50ff12a864348aa105862c24553411d80560472550cb13163d21a6550809111de21a45508abb05862cdc55391491b7e2caa55dcff9154321a41668acd159646b404a845f15ca150c95e8ae508be02bc85a804b00022a8457f949715bd21a622f8abb10d22b9455bcaf70ff2511a434c2ff060604440be886891df00dc6d1486995d202440a2845f0cd2197416782cd05960b4455b803710d223c44778027009602bc3c48b0727b21c0455e8bee960f420c22f808d0a8604c426087cd0bde13a255bc14508be00fc5838ab70a8604c42608af70f4620240cf84e701f2309a583c14508be42d47e587f9296d2ba60a2803f0cd2197416682cb11e223bc9ec8bf50e022af61ae88fc95773fe455c42b5969a056c5cc830105fe0bd41818de115d22af457d812d160e0ad41208da101390ad60968abb16e600c415a4b07825a05143f08aaa95ef3f2c7e483dc95d337845a6815b15ed2b2e0a182cd05a22b2c566814d0256134457442c385fe0c0c16682d1024649ec1614af7859a2bdc8d68b1e95ef2bdc70a8afb160e2c2c55b8b371627025461b4b0b88be511c09d87fb0ff21df47e58099013a00040148031048247e40578143180a2c2c0f8c2cf059616840f84b0b859a2c6c9778b8a960f117c1668aa1159a2b9456f8095288e2bfc3fc804b1f9647e40578ae902864bba57bce1515ee2c1c5728b0980564f0a583c45f059a4a3c95a8e1895ef2c1c57b8b091596113c95a845d08b62c4c8f98b0a9c332b340a1814d25de2ba270ac30105fe0bd41818abd15f622545d84de1a3be2e626dfc543005e2bdca2392af007e1fec07c87e729e253aa661c03f2881301616682d1028605140a68b2b198630126dacfcb0ff24c42615c02f292d309e23c94ea976f0b3c16592348f3700ac22f879a957708b455d415b969a024c16782d102b6018c176c047004d064637b82ec82b736fc0c88b9902b62e8a193c54d08d1056e166815b235a024c17f83031572030c1938287017606042628bbd167f114c7f24327978a37845db845d01260b3c1688063004e011416691ad064e2cfc1ccc12d0a9236d2193c4c508ba022c204809308a6112c2ec832704820e64606cb731803093c5cf4ab986020bfc558c2f506062af20adcb4706020bfc17a8303059a056c5728ae915422b7c5919267157d056e5a382cd02b62ac46028c011646150c09d92b316561e042608fe909ce11e417a83030596043c06f415b82b62d1c1668c0d15722adc591813b261e2a9c92c8780981b51841668c2718562c8c59b812d224e1df43fd8c3328ee30c20adc00502b630040618ae482b72d1c1668e151562301456f8c0925662c8c09d82870f022cac7f484c102b6303438a85b10c5538565a3830105fe0bd418182cd1c2a2c8c0618abf24ce2a8270ac0c315d1384636689729b7f024c16782d100c600fc01341919b7e3842003c02b242e04b400381909c230bfc18185010302211a6dfcb99168e36fc5554de1968e2aaa6dfcc651762116c95a8dbe9b9b0a1c2ef86269b7f116c04982cf05a2018c0138029008e00fc9798ade9b6b22948934da3859e0b448a84c3780ba30da6c4c05715fd330e268812a994717042174c9f808a07c263dc93f126e0d444a54c79821e036a632c4cb058530de01c88ac97ef2ab431c8ac497ab037419280e294f3114c8e486f10c111436031809326e210ac07985b527d90cde2c88b1c800b18c400242f187ee1d8a007c49d092e16bc2da8c70800b2d1c0498c1b066e31645598005001e3484640812d0186331c5fb8ccf0a7e2d1c6908c810126306c5598bf7199e1304023806308622e349b8842b193a12742da803104a6027c3c08fe90c5e43542738cd70d8e11e41f88c79083a14442dd875e801f00142ed8613168e33442308bd5008e2d1c55980631836024c21882f126e210ac66784950b5e16d40078c81018a1432002cf1d000a2d1c0618cc7086234844168c81199e1b3429f90d510221e1453c4005968e33445ea80052202333a002c2550272022c2ed93b91012) (ReplayFast.packedGroup 6 0x22861de91808cef19dc81c924e913f227c152829b1141227e44f829f1145282e5058a49141a14245274a0b9496282c2818a0e949714142838a4a9cdb0be4185810e9cc34d6c94891f8986b00f4219805d01092fde9a58bf6960f114c5834a75848a29d20a3c223028d30be60d8c2e905f1f144174bdb8aa230d22c6c58d17b53966062924895770e9455d4e57899a487a15ac2b52609390e0b68f649c73004c8814e1984b64ea270ac31f28652e2e07b8b8a982f0b3c60b4de1812a488a344c4450d1136fe35d844a9b6b14fc98d4da3828a14fc23f84c1217e4c04a7f880886cb031492483649b13407c9224c9fa4164aca63cc05d1fb1312601e859b046a10740f580d920ad30f692993dd0ef64b3a61bd021224d12363fc8a388353132c023848d20ee40040d48988986b13149704c31a0de3c7a613c0c509a2050c0924c0d8e2a45148b04c0988c602347e587cb001647e2602c087170e471c0ef80da9803017493e4bf98286054c28f8f1e8f3304d42328145225e1dec958800100061e6238ec77d29010f0638e83e307812fde8068f208fff1ffc27344ff848213fa5fac43300ba08d42cd905717e7453c9e34bef80ba1eda57ac7fb15ea1fe25f4c02d275d0cde2c2833697cb010c2b14bdb837e2f5e2db8acc94fb085c53e484d886221325e7c02f10ee1fa48b88a7a979700b49e14bbd9132004c2b14bb7a06a0a32310d1470c421e225d8c47f02762fcc9874b9f88ca49425cad529255526164c2917a972341dc8ec91ac9717144c8bd4b87802e45625bdc24d1c712dce08381ae968b1c142854b379dae3b82595c3bb26812c7e122824d1df529ce39887370e5a29ca336c3030cda127a58dc253049a3b6258acb870f152c4e57c813b247a2044000878525610d0626a8340961703148f64b078dd6473a580c57315392bfe1e881a495f702c440d850a9593178c02e944b159211b42144af7898a424a51ac26914692bd63cb8fcb07b9272e04889cb2705020e02e842b0b7e020a420c77b1f96451c4204aef8aa644ca23bd13b005e013423b4ae98abe100c4a54a6d826a449a4e7c45d2621272e5e784fa9393114c9c7465d80ae02f22fed1370bf911be5a38010870306b49b78403075e0ae21b2c0c529ae02541b38365007601641c0810322720c421c0c0c51316475408d849308de4dea1b3c65507010d96336865d09250d6e09a8b2886b30d9c1ad835913920d4c4e5435986ca0d644e7474795d21d1c5368737151929d61278f0a8e8f1cd43a38a7495d31d143a1873114e12b7e022943695b321544b5897109462582566c5e10ae12b2691f93b2958b3fd41dd80b695771ac419c4ab18b4201240f64aab88a61bac96b4907806a3f842084885826a02623cdc04d28890a8648382a1120517b62198fd088d711ac0ad82cf02f22e8c5b98049045e2eda235c2cf0c7618c457d82cf04a600c404d877d0ff64d540ad817908d6302416582d10a764cf4618446b859e094c018809b0ef63f2c22f81c5012e17ac0ad888504ee17b423583ef04e61e6a235c2cf0062094c04d877d0ff6117c3bd8fcb110a09dc0ad85ed205e013423545ed82b62f2c2f68aaa910b3fc49728aaa90e3018c2154669807e3fe41c642cf859e21c45d1438d8cba19b416582d10926038a17fc45f1fe10bd601c8fe2859f2ef417a888515760e3417f8b5f059e0b2c1208c9f18190bfe5de82f515760e3444282cb079e00445628bb100662ac43bf87e9081e11e40ad82ad02b60bfc3348bc495632ac404c46698c6a2f2a17fc66905fe177c143928123165292562c15b0cd20bfc5f78b7b1802410c23c82ad1e4a18d45fc85df050e4a04a52438d871a056a55dc15b177a0bd41c685730b2a2ef417a8885006610448f387ef0f0a026c6008b7b156304cc09f8b1f18ca2ec21c6c2cd05960fbc12f838c955b00d45974885a3be2b521e7c25b045e16540f542f5977a2ac417a88850c8218e41e78ffb15de2b1457a43cf95622aac4428641177a2ac417a8595155a41ac821877f08f221dc0228adf079e53aa556c09704822aec30486ed179522165de8ab1155a0bd416782cb15ee2f942ca93bf15b22b7c10988850482327a442c02f02b607cc821888517b611e423f804b17ae4074a4d42f586020bd411f8ac915d22bdc5f285df005e16c43128acd236e056c32e82f50e2a06ac5f487330a8e15cc20887e90ffa4d549ce8b0095ef00bc0ad845d0c6a4bcc5f48bd708a61bac2aa8af724fe2f6a57bc02f25e62f5c2978469188a13e2574cac905ea0c0411f86410c722ba410b8bc5005e056c334865d05fe0bd42ef91b70b62189456281ab0d561ccc2b984110fde1de453d939d16292ba65ca8ac517212b265568bf70c822b145644ae58356174256fc2cf059601140f74acd8bbe0c0417f866d060628ca558c03915612b2e2ef845325a52ac60ad82cb05a23f8a4a7cb47001922b66da80b090e32ef4434c0470ac7113c2b147c5859e0b4404993f68ac7164c218841a856b024c6c4415b82b60ad431f8bbc87271f1442d42b59596056c3208639056a46dc62442b5959646dc1c98c6502b618e415a894f169a2d14096809d0efa1fec456439390e2056c31c82b5169a0a5c18082f507261e047f48563186204ec5588c0903e2475c434823f11952ac609d80332a3d158e56591b680f3)) (q (ReplayFast.packedGroup 6 0x79e186830915ce2afc09b8adc802b0c9419183890ca2077434781e50702197c0678595002a22bc06c84f90df60fec1d681e683cb0c9419183890ca207740f2801505720ebc4f8432383ca048406c8325059608bc191823b1186367406a865509f202846fa8fc287130794165829307121744a0c9107236206f41fb4389a172079606c8325056607940d683e324ae148c1c484f9285a0a4c26a452387c60c948b388c32832195426ad1d306410e261929257024207941f181a707f63a74159801523620e2445d84d5026e2b9c29144d5864a135455f48bb95ba148e19084d5932617421c4c1e502420f8c0d38e9d020e090407c8389027e04d45948c7f064200ac81c902f1b190e260f2812107c6069c74e810704820c9407c838902662ce46418321005640e48178d8e871343746609039005640bc6ee41e58242079421f8389019e04a21c4c2b3002a22bc192838903fa459c328941916ae17421c4c1e5002a22bc06c832508aa114c1c484f9285e076c1f5cb87075b01dc0874389915e0c948398b8703b609ca0f2c0d903ca0eb47fb81fd09fa07941598015115e036419282cb09f213148398b87019e076c7fa8293283215741c485d0875b0364a458121064a0b2c0678ff71bea265c4b5832083cb0484192868b285e096c06781e5235a04a426a870083cb0c94a17916703b60e0412d81e50d160acc00a80d9059607f414984f70b221adc87786fb0ae20e264c983f6870300544578325004341cc5c34015915e048406c83250126008422184470702503c00a81ad02fa341427e942f0eaa1d640f2936f0aba17441d984210a4500561c084470886025404880d9064a13dc0fe83fb002a50bc12d8388802b025404884470886036427b81fd0702503c2248023002a006c1f182af064a0fac32883ac87d707949ff83ea8703111c22180950122024c457812101b20e0427e882903fa06b445d8d63002210c47ba4381864a03644578449088e110c04a8091285e43446ce875900fa0e02868c4f703fa0fec8b786fe91e323ac1af88f0a17f246c1af893ea12724841af894292d73a740d38c3b02f907a622081e8915f036419288af0d161a14347909312d542ce46688d306c22392856c9af13a60d844f5509389f206b42eb823b021d0dbe1b7894506be248a1b7c36f06c62442707ce0f1e3925ae457868f0d0a1954165896b07c63f0c2eb496b81aa22bc34786850caa048419282cb21260f944b5810ea1274dbc84982b30bad424e050909292d708dc7eb48af864a230c45783fb236225aa457c325115e043a4b5c22f0bae17540f290b88a1325d44b5850911ed22be19288af1186036419290b3045a42b42ea90b9a0320ae2859c1ab285a1d6c27c50ad845a308c16581e51fae175c1f281aaa13f1a6434d875c915f22bc84f50ab8b2a175a84fc12126de0c944619167212737d446b508d94061cc4503508b94061d0c4fa507f84aa3cb2457c325118622bc116810e915f0c94457869f0d3a4e5c08748af85960f947eb91ea915327944e88361135905f61d8817c905320a445488af06be2242839c0771b39413627e855ea0531a6c1d98320a0330ebc34e820d064105f6258817c9beb0ec41f18e9d03f936760d6810e96771a7c59d4b618e563c925abc4230ada2e1a258c4b1024527de4fd89d706c226ca4c9c20913250eb63038ff71be9048619283ad024240a446149f1864a0b2c8fd8b869327083c5c3461f89c613844b045a98cf217d430f85a88243406419283ad068e12944c99005024227b606a8e0a932f265c5688ae7027a2b724cbc99717e204e45b04997827604fc5ab4993875a36748949004932326444c989ed0a1227da4c9c5070a0a27c24c8c9931322140c4cb504980562f3281cc06104fe02f2814c657068d407680b88dd09ba236280bc8e512ce137c4b95015a02a3d743188f54a02b18fc3198f88a00f401c12482551edd401e6ad824b1af9400e4d889b909ba26ba7fac1e70ca1301619282cb0622080c0ff8b8781aa51b2508c2031421021e0438b8721e630125d0c145100e2e820c5c02b0315327e0158c9e9fcb179c2254fe38efa4b427f0c035292d20560a684bf08be150c3c48815295602ca7eccf1f1fa3525c7bfc0011cc13dee23f93e326213db62a1813b0f693d9626090d721a93bee29e86c921a9293e0a98a4e9b3b10fc77d4c3d88c630f254dc14d1535066e017819b20d52a86959813b2165286e0ef83228e3f238438f88d6942307fc013471f8842236a35dc6bb0e3d1ed623f8aa125e51b9626287b48c17024c7f2459188824b022bec57d23961b942c886088afb182c30685910b0a15f2035c02d00d517f62b481c2831b420c0c685fc866b00d419a46a39422187450d456f838619ac332856f27e9124e33586590925191e32386a28da71b4c6ce442581e61094013485d9066217277dd005068e031426a8de09deb0c1417b823e9dd349749064ee5826242ac0a28003033e1ea48f44ee189a244a4912817727de49aa76bd25d25892ade22f8ab69d3f15243be845d253139de227944a959b011c91f841a949f14bc9494a4b825a292a367c53700661b3a525c8070ef64dca524c149025a40849b94a0f8fa62aea506c5af1599228e26a84d3221d191e99286468daf1abc36886d5a6464122191c323285d192636a86490dad) (q (ReplayFast.packedGroup 6 0x14c40f18523134a0a7c4cc453193860a6c4d943619e16036419288df0ca2078c1b08523a1c216547904361937226bc4dd89a9136e266433d872b141e20eca1e41dd8042079409080d913ee42b40ee81ad07ce0eb48d884ad06c10776192865103ba04840108829064a043c5c3807711510d864ec8a0306c226da290c9bd138e0d844d245098cea19ec50142e78042005406c82e7080606b4282c8d923624d8a281c4ad11c50b9e010850323c2005406780d5014209b417388d68a070c9416581e5061222d408743ad93aa0eb44fa42e78082024403b802703b602820c7c52d0a523a3a010c1e50762048474e818f035a00842208ff7094100861928015031e06b420187590942079401081ed24ae140c17384ee8a07115c3034021831e06b425081ed002a140c1929257002a063c0d68403094202443ad81db03be00842eb45038bd609b2173c45523c64db20c7c1e5076204841738e9d031e128625084d589aa04bc0998d1c89ab342409c8e088943350c712812d1cf50fae221844709ed063e09081e507623a7406780d505ce087c81480d9064a02441f584f909aa128405d91eb00ba3fd40c78b8689df140c790813d026e384a211c52f1135063e27c8e9d08423fdc8f080a10846140c0ed84ef0af2063c4b745039e423ad40978e5a831f250447c818f12f113be7388e1d025e3b9a0c7c363031e1b4a26aca9d24ae2632252c1bf0cdd0fae00a82e708061d5c1f544a19e363ca409e81371c190fae192942f0122035405092571436076c1f585d68843187c80b43819906316c0998cc085cf048400a902903ca0c241d883e705ce46c474e80d9070250fc21184a10842129426a86b5203513564b384a7895a25f2252c4a506c624f42568942894b13847928e410e7604544a144a1a36224fc4b889750a3e133c80d897306c62d82211c43f0a3d0e0674e83811e3e0d6c8f086ff10aa24fc1b1897287030e047e2865b0cce1bf4211893f12c223dc4b9811509c60d8c72044238842141c4bf84ad12d1108647983e5895a23ea1c0c509070223fc28188f486b7344c78f42e7a362036419282cb1ff213e4345942f21020b9c0ed81bf21de51bc37d86671f8a0d6c28490bf1e3d0d6e1ad8f251e3e14d478e435b87ca23c2173c0d9210213e43458ff923620b9c1ad946f04e21bec4788667217e3f141f2c381200e129a1c0c5050a0e25b21adc32501b213e4a17868b0b2246c416584470d6e131c8778b870df6167c2b8842312aa254c256895a85cf3c9478f853101b213e41ad866705cd0d6e34580d90df651bc26382e79f8a14220f2c325002a0ff41908121034e3a740d692690d321a7c25283ff20520364173835b03ca3fe427c86eb15ba09c45fb84a683cb3c7c5948107155e198c26b81e517e22c142938f1d17f24a4a1adcb2124d204cc09b835b17661a7c7fc84f90dd62bb456d82710496282a1adcaeb1ff230a2173d2690d3e128210fd029002a048406c8325075e40641fe8321035a069c34f92691d3a0a34147821f094207960f2914923c200345f58c03026e2cb210fc5910c49081e0d383b1030107661d7820b0641005610f8443115e0c940ec8077021e0f8c00a8c050caa08bc4614015915e087c1f281d9064a01dc08783e31ffa03540678443002a0b9c1ad9257040e1a7c34d906709410d6e1ad829306410b9e16588c30caa47ea0ecc21f08860c945c382e7118607640ed82b9203210841c042e78d0a195410f8443170e0c940678ff505ce043c1f18c05064208242e842e785ce033c192821f115e1a142218b871fea01f42b685d0894326445dc417d834e05f2210c69f085d0f9619288af1b3a01ec1f243898712223a1d6c3611361087e19280d5115e087c1fd83e5021d0c8e03394fc843f035445784a1002a087ca0c8fed064622bc27784d5075a02a4a2183251186196c32a80d90ca242c406780d51fee4dbc19081ad0a4210847e2943f14221742290c9910a4236040088f9489df0c9410f88c30cae1954328941905960ecc81487211f86411226ac73921190eb619188af064a087c461865501b219448588fed283203547fb8015075a0c84250c3e326da0f9603e8ec0875b510c182903926de06b41d6873921150eb66f780111a050c8e10f9419002a238a10fc015043e46c41d6832311c50eb600a80d911b10e0606780d5055e0ebc1034323895a0c8c00a88dc8647087c8d88325002a22bc0d68d9d20e601f443183e5170d087e1928015038a033c06a88af052e0fec087806900fa01dc1918381075a1d641f280271106224418f8e15204a087a1f2c0d501b2076c0de8fad0d3e236a1d6c381064a036400a88af07f6043c03b80cf00fa0b2c1c48b871fea06f414983f68713222c256888c870322bc06a832507f6043c03e80770646036400a838107110c8e16586990b8e0fdc2e081bd0646079a1c4c2cb13d2223c4f98b87094206f44f7869f07ed0e06457832507f6043c03b807d07ca033c06a80150eb6223c5c38ff503b60a4c10341d983b22e1a1adc0cf13d90c8e1578210840f0c941908c05040e0ae20f6c0d50141079e0de81ec83cb079c0f2835b17e1079609f81331671005619188af02420c941c4868f0ca207742e385950b360794184865f0d360e0400a87010eba510c9b78e9d22ce079c1d6817909dd0eb65f5813f1805) (ReplayFast.packedGroup 6 0xb94a0283aa875b0444280820685cb005417083e1035a036403d868f070a0e1c19281e9021e3f3c172866121861692162c015019e03543a980d903960e141bc8387069e0c9443682c51242245c0ec84a30d3e24620e5c07b0b8e072a1d5cd491e22091476643a3a77a26342d2439b884235220ecc3af03b24bb21b1c24d1e210cee6b086c91ab901ee06c807a83cf00ec0f342299182091c69841a78aea3a1203dc07b002a069c0d6822903ca0c94165855f07c20cea0d3c229002a0e141cb8015070e0544114807b002a0e1c4aa895d034e17ec1fe8976834f07940d38f3e845301ec0e5c6850d32005419282cb03560fcc1f0810f064208a47eb407b83ca069c00a838506f20e1c1a7832500f61a140d5872907e21d6c3a885c101aa0b8405081cb04420e8c48e89231222249448f8679074a18641cd41cb814205446a44115801a3d6a03dc07b06c6079400a838507ca0e5a03dc3ab06c607940d38015070a0e1c1f383ad083e01f403d81150142129c6bd8d591aee0fbc2fd8d2705c2152c69b81cb145d129e0f281a7002a0b84210cecd04a63cfa20fc1e5034e00541c28325021e035417083ef01423b747b482531ab104561b183ab07ce0eb40f28f11002a069c1b183e700fa0fbc1ef80cf05c20de45a3817d09620e1c08a896f07fb12b44b143e783ca0f960d6855e875b00541c38150875707940d38015070a0e1c1d681ad01aa0b8405083aa8747400c1f283a314990f9627184e1147d0eae1cb815107550eb61b181e5034e00541c2838701aa0b8405083ad07ca0eae58f83aa87cb157c0a843ad8abe0e5a1b1c015064a0fcc087807d06c50eae6bb82471a6d0e8e26f8a44872f246c49084ad122d0d8e00a83e107e20d8a0cac1950756227a1b0c015070a0e1c34e836086c700541c283870ba20a4c1b0d0190642264c1adc89f03290cf622480268677175c10285ce83cb00541c380d90406079406782e1067601d403e80790ada10aa19dc1e501aa3b02173cacf1e5904564be890b12ee04542fd81cb1c3d0b961658c00858b0b1448783a112210b1648789231242249430e86730e5a0e6a111c24503e508865bd88c0843f0b2c19080590382009a101c443088e13f20f2c1e503ff06b48f541e78442079a0f2c015070e036427c41e185c2070c5c341db861a30ea0d3c015070a0e1c30441518842407208ac8e31286045447d4141888611243074121889e107a030c061016d00862218a10802b00541928021060a0ff40d6812101b207fc10180d5019e0504013887910fa12b443a414184465062090c325002a008418283fd034e06b41ff812101b205440a0942f0e9a06f406a80cf1d3a019c43c8027012250fc44083eb10ce141c1ad414182a20c9400a8021060a0ff40d381ad0242036427c814128321cbc74e81db03c2087c21081e4843f06f4182820b07562e1a0f2c1e506c6390408a88ed053e23a20f2c905053e249a0f0c325002a008418283fd037a06b406c84f9061a048478582e506c62e1c0ec820f0c5610844a389270c3a3daa0edc325002a008418283fd0242069c0d680d909f205444a281db202e07820edc021028250640de81db121907860f2811511f9076e06780d500420c3443f8027053e0764497414183b605040908943064a0054010830507fa06b409084ad127d05060ed8325002a008418283fd035a05441ff8729034e087c271867b06c60784429879d02810a661d1833a828306240a0811507ca23da10fc325002a008418283fd035a25cc25381da83cb3a7471b41db81b2259c192801500420c141fe81ad01b213e44b08151064a0054010830507fa069c09080d909c2076c5098a63022a0d8c74e8e4083b705442708325002a008418283ff0e520ff40d3812101b219cc0ed872909c219cca1e883d100a24f40f0c3630cfd076e5048a23074604541b186af0daa19fa0a8c151002a0084192830507fa06b406c81db11b90546192801500420c141ff81f5061a0484a0c872f0eae07140de81e103ca2e1c0ec81510b8e239446788e711be16a447041518ba6495c0a841e5860a006c1d5900a83c306f410781e082a3267445489bf135a0a647854021864a054434580210eae06aa0eec61d25d5008600a815103ca077401080d911ba12b446c41e5835a077e3ac840283bb008447141db8a0623620a8c1db2052054400a81dd020e1d7420141dd81b200840f28325021e0f9c28241db864a077401081e506120b2c342941903b606ac45a810f03be07864318b8683bf01dc46b415183ba00840f283b1043e40a400a8121035a100c394875b119e0c9406c839724ae0b9c0f089d7132a27f44f389f90a1205444cf81df1dea01f44f141518d5e0b1434981f9063e50f441d87d320b61dbc34a81510679078619280d9072e495c17380d911ce0e7c42d882503c21c7a173c9db140e271c4f589fb14061ac433e861d0e12216c813943d1342043c03e89e483bb0b9c010821f2052005409081dd0ae60d842908523075a06b420186090e5213744dc85f71e29137626e85fb17ee357226ec9bb0c3a0e7c2fa885d0c890eb606c90ad0ae613e41d6853109ba3c42298c9b91a8218245fb45238242087c01082e7002a07741b085210536008446643619e1615cc46690e10c123c820eec2e70042087c81480150242077478583612832)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2349cf42d191960aa446a42cd8e924b52165c68329050b1635d90330c190a6601b8dde844b11e4580421f88be1174680420587f62bba101c2050406065210ec5db08ca1fda101cba91732056c0bc820315a9081e0269274840b06645d1410f8396043a101c66903332e640cc8ba9059e018c8918631178907fe25f8529274907b67e6879a833306645cc41e18e2a42520ccc19903c105460a884bf182907962a8816b2101078e422906a83c3452456a41d984de243a0e5c2cb05a20bd20d6c3150ced06662358ba8832b0b3c5d4418f808253ba0bec66d085d054616682d1097a13049c38b30821f056c5d440d592720d444a240cf8a8e3c6203ec899002610c48aa84410bce106420d846d221d01e61d380e70edd01d62ce8ee88043013499f401580ea0c940878015070a07b400a83ef03ca00840e58385070e0364170807880eb041c00a82e100e901ee749818f1d2101de786824d1a8901d606c8021002a01d4998807707e2072c1c2838700f305441d5839680ef00541c2940480eb0054170832500f6033c06a80d900ea072c3478015070a0e1c165807907be01dc2ea8c23064201641048027067a110c20c860d0ac901de00a8379064a0e1c1c2807b0d1e072c010807501b203540678079168e05f403b843701420ae40ca833d00fa16943068443004d065627c802303b21a7c9348ad880fb0de41ef8b4709620e1c27c838505961984332821f16d21c842218389033218340ca8855114d01e620283af06b60174182820480eb01ec03e80750b7e10aa010c07b002a0e1c19281ad01b200840f081e301aa033c03c81ff00ea080c8268443040b17f40134203860a08942024079840601ec0f080cf01aa0c9417281e301b21a3c00a8447087e284420c85a50cc215a4190807907be3bd2101c015070e0e140d680d9004204442af41fb89a248920f0c021035a036403d868f002a0e141c3832505c207846ce807703f6157c2ae81e90406131497185a50ad22e1a0fdce07209a114c2af41e1802a0e141c3807b0d1e072c0d680d905c20784010855e83c307a44168fcf0ac906561cd864d205504460f48fce804306b406c81cb002a0e141bc872907e21d4c16282990042138c08881950d3a078450e8a47148628ec5208e15074a1864a14883a83c3138c1c28379070e0d3c2fc81fb17c6081470392251649065608882c5053200842718753002a0f841f88729035a03640e5838506f20d3c19081f503fe01a40f085f903f608140ca8a2314c6385418f8834832b081c3398a85032a4b7c53f87d5203221641cf8a54840f1abc36886d7109e0e948138a851c2a28b2102c131026a347c9de8e9483f70a9414d8a2d1446287c80c90230c3228a20f0ca1d148e290c51d8e15063e1ab433983a51076210c41e905b0f722014384821d0c661b42088c1ad064a043c192801507c20b2c10282c50532008427180d912ca00541c2832505ca0f8416582c5053200843a98729035a03641bc834f21825014271811112d2297c0cac3a50c324b7c3eb92da822304c409a8ad0804300541f083f101b201ec1c38325004222f40888a2b03c603540678a11064208fc330807503c1044600a834f070e06b406c8729053200841bc8a650ea62a1c1d687b303962a0c1c28a4507c20c94152831f021e01a410e81f503f60c8434e8a8080431d4c00a872903960e141bc8387064a008451e8a6914d604441038a24822300541c3837900420c941728a6080431d4c00a83e107e2072c1c38021152a0444190869f09462a2a088c30d002a0e1c462838514a20c9406a80cf132628440ec8a93146218ac52c861b054a3c5a010c299058a1d4c00a83e10e5206b403d8385069e0e94358811110760ce438488590faa4b7c098813506c20e84190819504020354067862b0042029469643a18d1e198456882e10745065600a8387070a1d4c1f083f1032a06b4192830d021e005417080cf01aa1d4c1f081ad00f61a3c1c28325043e0e8c0ec862b1a590d8600a83e107e20c94165820506c10ce60e58015070e187430c833907ca295c80c8a90867300541c3832512f60b2c80c8205144104463e9905b02210a661928015069e0e1c1bc838503960364394875307420a644db89b9137619cc35783a5067220ec82d8709073e18644d2901913690ce64db943d13320b944d6429986720c9400a834f070e0de41c281cb01b21ca43a983a107ce281c14c883b083e268417289e485331ac41d287d320b60a6438489c70c32406450043e78d5e17e436885090ce627a219cc325002a0d3c1c38379070a072c06c87290ea60e84427884910a2409c3e9883306720f9c20f86af1c2a0a644e2901907f9107e00a872901b2072c1c38a0307ca27aa1fec2a51c2a17e44ff8a050c3219121f3c9b71c2a26e219cc8490fa60c9400a834f070e0de41c281cb01b21ca43a983a106720c9417288d6874326a44ed89dd13a627642fc86ad0a121b4442790271c2a266c17289d086732aec4d1429987420ce2103c2a5063e0f9441d88430f761ee41038a532032299c0fd821d00d23672103c2a50c3a07e41d4827c822300541c3834f074a1ac414c92df283a1c240888501040e1a8c80c861914310f9633a943c875b1ac43e9905b05324b7ca0e83ad14290b9603e8d9c858b0b1400a83f1035a0e14192810f05c2) (ReplayFast.packedGroup 6 0x133c22548cf8c7219047cc48cb84ca528a462c86312950d969f78413087e0d92206c22f08192306017879e906b52345ce460f837a5232305cf8f0c723d5a2d6c4530bbe16b43058a89106a2eac30748bda0ee345a45dc4c520ca115404892d30baa164245ac5df231122be0068dc8915338e4891486390c63c641e88f0a8ad318042b4454d8a9a14dc7df418d84a21b3409e818c914f18fca4e48a3968e3502450d06f1dbd227e5a38f0c913736c45a38ed891230314a428f6e911f3cb44a78dc8911b36dc4a78eec911718c47a048839c3e41bc7804881818a39646f04879a642419243ac3cd2a0d19163088d4485e70bcc322481d903a3ec2431c3cd21b5217609e813118fd20760a1814520de3972047c08f25051b4e40e86d28c1f1bdc30340d9886e166c11a860f295e4f1c06c92068c1f10dc3db44a584ca1294307485984ca4ea2429c7e70e91213e4278e9090a3048475b41e7845a2d1c12d8595254a0ae40f38fd4906b114c3058bab1069213e0908d1e8d871b3429d86c2909311fc424440da2b610345c748498a7642dca3d4775900e1fe2361c77526a90d2e361834a908b11fc29d93008b7f1a749b245ad8bbe373454485ad0b7d210e27b8591265643ba420c52509fd20f69798d269077131495f483584d64b12416c02b06c120a631c8e78903704fc87c45bf8bbe024c22985bf2339205629d947b255e1fe43fe80ff01f63f2c43b80af016201bc1d3821528251d9e29d847f084244ea176c0c505d9188e31188a085931cf413542c7858e0b243b3438b871650ba27fc6eb09fe089a3fbc15308c604d48fb47d78bc246e424947d58d1a43323e9d3830122132c07647cd90e216bc28647bfa22e3f9a07acf59001a3752076c0c5007e48940928e59030a138c07680f523aa0ba406d44f189e20e523ddc453296a47c2107c4cb28dd0826104820f004d1af635e8dbf0d551ee63dc812d20a11ee65a98e088f430fcc3b245f9829a17e23cec45d08be378a1ffc71120750bf617e830907fd1e2e8758f1c8edf1acc340917e8eb32f246a74753801a3762121cf21166e090c9a3469b8d321a6c3af46d79e1e09e46e141cb8d4a19ba056c1cb01590c0e18186d68cef190433b446b8a9e11aa3a8cb47194d1d2601984108e7b16248d9473b8b364362144c03f1311051e14481468e5f019c9ff44a388e2128a395c02b10811c7e22b89ca8e13042462342ef898e0bba380c0331fdd1b862208ac88daf0bec9b346d5a71a4dc2344c4410d111b4e21b8c488da304c46d1400583120012358cc65153d151609e85448d5f054c70446a38f421efa1d7c3af1ea11a5628a87228d1f351483f8f1a80ef01dc79645cf9b82173c786468b859e2ff2342c77d263d19fe0158e8a8cfb525c6bd467b9f9a41aa33cc4cf1fc908de11b94d283ab01740ea46778c7618d47b94675812a132c59f467381be426406d4669827a0382330c4bf0cc1199625f852b101d198e26093a48cc314ac9d246558a7629da328cf2504923c62326c901053e243a325c43122a9187e62880c31941186e1e182a90541186635c8700887b3a4429d8e8e86534e6c21e42b185620ca2043c039010d18568fd842e8c1b485405e460381ce1f4200ac101002917fe312820d0c5117f6018824f013517ee2278acc8bf312fc22f808d0a86205498a86170c2a02cc40d850e8bcf177c31245d5890e54722c1c78714f515fe2bf864b0b05173e13c8f2e844308a41108d4c8453088411445bf9756182a264c4fd03d213222dcc24516bd16a637682e104ca4f422bad1252002444c4c141118dee04422b4c3a103d104467e783a10221137e0b581b2894b1b8437991850b42122425284de8acb15cc0fb453188be2f32291c555283d14262848b068a4325cc4b8873d1295145e22f845d1b2514265d5929c8a0f1df43fd934c8a0b3f2c2ed87cb00163f7a264cbab0c0d122e877921a884f1a7c34e8426882f4eb47e68fde803f113426384c9221e105c245844521de16bc2b8801f0855140e3fd824110ad13a62db951289c70bec17b818489c317fc301844a89bf099456f44dd842e00b41bc44b18d6a41ea253c0330dee3f3c30382412399128e28b93aa87630ec40c2446b898a507a223c45f015e4a44a2344218fd61fa47f487fd28ae139220fd0830f9a4b1c274441b88be525c98880012529101629484bf28a10ff61228d5286e701741b943e7807a020a1f2c07d20c10f8621f88a308350f7e026845f005e51221d6d19b02be44f2194c329040208fa0d3c1a71a390b8e02485a305c5050612681411d090e8e06383a2874b125c21743a3808a0b8424380e28283050412285951cd50506124824504820e8c7408e6b1cf605043768e891cfe18d474383a5089e4a8a1d2c1211cf9050673f8141164e2d3c5a681211cfa461495d91b88747504473d4081810206121d0c44523ea48aa1cfc04d179e1e2c99a439b812200dc2124397958a06021c4c02f229a29ea1c3c0670b7210aa1c2c6cd227611fc9864379809a29ec3c38fde86c314ec5e6435b886e2dc219ec3f10ebd0ce61309382864b177ca54432184a641aa090c12108fe44843f487fd28d23a0a18ad4971b350bd6019813509824c02090c47f22421fbc3c28033292e221417a8d9880eb113c02381211cae01d2182c6cd27490bd66908e0885cb)) (q (ReplayFast.packedGroup 6 0x17ac16785e70bbe40d4353801b085e12540118705236e09dc33a80e71a96116c246804d065d123622d8ced098614bc47d43ab81720eac24685eb059e177c8db8bbd0b62179c81a867b0d4e0a34100886b042e3c32353c5df1512114c22593c1175622d233dc02d08a6177c2538a7520d61dfc3f489a0891b02e42f582cf0b590eae19293e5002246dc5de8277158241ac3bd8fcb05fe3702073c5df151246dc2d882850bce0c0c217871b1f862da424b903b0ba22f5c35340b9a5ca02e464c80b91d9a02e40738d30873f00aca4b40e781ce02e45de8ec886fb2f343fc87fd04823f2c43b837c81cf02e4073802b165e0e7c767802b0b62179c38a949711d236ba1cfcc1b00c617ac16785b10bce10bc767871b092e40ec5af82410c121b1c3b340e7817200ac9f294971b5902e697280e7017232b20c9cc330021056622d819308d102e60ac80b90a5e19ea05cc0e701720e7c4258f28817302e4073815905820eac0f942c1a7ca00420acc0b901ce0b0402680a9091a056433d8bbd0b62179c38a88968cf74d543fc8fcb05fe09dc8db4159a36e09dc0ac448d977a3e3400891a71ecd0e7e5de8de68583039c1608f3d1e2216c432085e70e2a3d0a160d3e51b89039e073848d01724b94160839f0cf6205c2948bbd07fa32da40bcbbd0b62332465b85e70c8223ca33dc031292d0e7e6358bbd048a2d7c63742c181ce123405c92e500222ef465440e781721234073845b0a5246dc13b82c1073e4af47f843fd88b600c423e439f8062271c5e642c18a5212fc8db82770b62179c38280310bbe40d45de845b0a0200446e0804d1fe21fdc3c4878d1c4e1df440b85fd0136143c78d8241028644a41608e0681cf14ec073415985fe0e7c33d40e7891a056405c8613121206245de85b10bce0ff40738dd11bd21c543208dee87fb062430983fd16be271e1228dbc81cf117c018847d01cd0ff622f83fd01cd24260ac80b9091a2ef448489c71d1a071c6cf49c7993e03f40398dd09213207c09d812082b314ec24680b90c2624240c48bbd02b1271624b903a82b30a5c0088dc101cf00c422f804d255e4d543fd87f90ffa1df47e58877110a02bc0588a7b01ce0e9c10a8158921302e42468011177a370473e818b26a9123624684bf0a52116c03185b10bce10bc382849511f74b64234448d891a018c42385b10bce16e628c842e891b02e49f2884b1e2616e4795432fa66a3f2c24640b99a9202e425f852908b6271403194690ff21f3c2d888fa817314ec4e28769186602e49ce8d4a81732ef4423814300c602e410b8d5b1a3e35545aa880d1a1502e642380b900c60cbc48485590b6214542f3432fa5ca08fc19785b10bce10bc28c8d290ab22af247dc5e711f610ba4e2c769177a2714679802d292d27162ef8cf708be013483088ad84ee22b23b4d2e518a511f61228bcc838f117c988928914f9055e0a9852925250556204802d009a0234294946925261fec3fe815502ae1f9c43b93b7082229ec23e8219042a071c3b44397872e02da4e1c2450c9d124e24981c28f471e943d187971f964c724dfc0331ed926f622d9284937700e41ec49b98ada10ba3f1c039137117263f185c90ebd26e62b683d8936f093c5e6498d889e26349d949b58a8604c43da42a985520aaa4d9cf7f0f3d26c61e691c0935f4ca43fc47719e323d7c0e78f6082c3114c253415d8072041c9f08771294203148ea816102ba0b741b38bd9135b0c8c18849a994ea3b741248ee6934b525c6ac49a3840a340a4d0c4110ae651fa255c1350ee90d8612783608203011417081010955258614283e3057515de3fd908312c103060608453099615dc303499f8a72468a4cec1371a1d107e20f87a48d5f053435745778de21b7c2bb91ee933704d47b2499984ca25f40128ade932f22149588e08932b14f486a4993827636d22b7cf81198d135e1228eca88eb135c2b78475004d1d2e3a592d493232edc313498d812a490422549898d6a1bf20ccc0950331163e9ad8ce08333031414b81990092095c170897b28ba163c974438198fa04d41c04983842645da379c34d0c1919ce379867292fb0b8425946d38b361b4a4bbc1391e42095c4bb81bf27a925ee1a0885f082512968c284910912472c22785a1094925e609d81391ef925de603812d074639224b6c2491e4525ae1208d5292d3114ca5a4967a0ee4de48d643a38746104c1a094d892cb1ca42ae40c184ca03024b1ce4307f6474441d907d29ea059c3548b6905d616cc96648b588a622d24b0c52926bd20ae260882a92bb113c8c284892391236600b935c8bc7178c46c48f198c22d1c68046a391e232820acc27d0d4605624adccc5168e378a4a9c5730e91251e2948bcc928b18c431a8d8492872d1c6794941802e47ba02cd2f900b124fe12f9308927b36849584939910a3212493c2870b7e4682490c2810d520baa48ec47f1ba524669798d74921f4bcc6bc490da5e633ea485d2f30755241677f93931dcd23fe36c875e91f712545a242a984260aa49f3808491f304fc07048f7887e133488793b291eb1fec3fe877d10ee41ac152905e91e71c5466648f1968e36da476c00d1e19045608a8dd691d319046dd41e18cf207823a8c75118d91dd63ba946891c30a7c53d48bb8aa222ea46fc6eb213e1422448c8911c75236e5cd927091b3) (ReplayFast.packedGroup 6 0x77612d859500120214819814f0aae1d1a042c595010a449470c81dd1e32165404284530c0e11149d4800904ce090427e8479051a18e479d428d9b0e410c7cc41dd8012165404284530c0e11149d48e1904ce090427e847903ba190431b8d7120863e220eec1dd0c6a3d548218d5683bb3d748218d5e810b002470c82910b2a07142f58085081624cc2ab88550d7624b44b9896f12ea1ab42bf872d051a0772042d3a900123864133824110b202140eb82a10c8218dc78e8d711f3e3e240e78fa485433c2c2bb82a10c6a357c7b581cf1ee10a8614885cf1eae1b2c49741d79e323cec31c8d871c0a3ee47cc839f19d50436150861b03ad021621a805d03aa00ec11a808521560434a5d8fc48b5b155c1b7458d9bde3e547c887751c990dbe1b789750e6225c22b8cc1b27311536a8c85ac8703025c1c04511899e23da1d1cc650745141604b87b8899b0d3c3ac4191825a2e82088c191022112ce2a68b4a894b25e45f6449b8e8215c224cc2350da507c60f884a486031a7c3ea41db8602076a176c09505d9032e26680ca882b023428243e7808a0372114c5eb04510f5660d911a803f10c400f43a5882a0f9a10ec08d0439076e18581da86470254770430d8a761ed2166c4330dc108ce1868232851b1f7442d423386120a342df41eb8aae16da0ebc29f1251065628889488197032c24c414fa3623f6c11981ea828f06bc3aa81b481cf23642594009801217ac07381950b62179c35985df206a2a242ca858d028e0c0c38a90f70ba246c43409207074a19ba0a3c5df0b6240d42f38a890b2a46dc2c692d50e960b343a6873307aa08cc87b849b0c29039e2ef80090b2a4efc5de85eb10b2181c2298147059e1a2c57080e71821051e2ef80090b2a181c22185b10bce40d4544858d028e0c0c38a871b21ee17448d888d9240e10bc24b81d7146d051e2ef80090b2a181c22193a90b62179c70c9035151216340a7870f028e264419180f303af011470541478b62018c0a3842f01e6075c2e886a90d4a0c4424d866e829f16c481a86ab0cce195c0a785b1206a018c0a3842f146603cc17d81d715c918a62978f58875f0ebc1ae46039e32246c14d892c8b8f125461e45418b8e14ac2a08f6086d70dac32645c79ece14d47af407b80f614dca7445b792961cdc4ba436f8e861cd44bf436b854a0a6c481435f86de42ca1aac017282d0d4e1a9835506d60d7c49d435592220d54489435391a623341a988d4894f129c3a2873712fd15de2bb8d568b5b2274a1190048aef1dc47aa45718e5a1cfc538411f93ca047c4ef456f8ca23542012c0252789146647f918d0ebd144639b895e894f2534398895086d30baca1c85190bfd0d762ff828d0c5103561ae80d506ae0da449843d58eca1c3c8c643c986a23c721e0c3bf077618a2189c3c1062635ea1e0c13f0266397a1a8d463133a35aa192c781210a4702092cb4302490a16142816d07810c7e38a85530ec50c660b39118862704dc68c42d994e62602158c6af1b8509ae026846314f61e1c05842198aee51a2100c04d1cc105560ab8154838304dc42241938ab2108c4aa4009a3c200220a7c9910616127c191401b8b6e15c40e089908013002400d8eca81cf0a2c78e4073a276445c5f440098036351c2ef85b1206a179c5de91b70036184c10c80730012114c33a83250dee181c4c8830103ea0c8c1c382010d4e171c816886f10d621ec80884a710fa530434b88671bca391c18f8827029e1f42004c0730432006c972819301ce2ef42ef85b1206a179c8db82770bd60024146417d809610ba004c61300120c8a039c2190b62179c8db8277177a006c97285eb0c26018c619817d085e039c004c34f006215bc04d87830efe1f043d888770fd209ac10b8be900e622ac1558009009e014418c87af03a20b643e387c31066190c39483c907aa3fcc3c88b5b069e00c42b7809b0f061dfc3e087b110ee1fa482f8071001203e43d781d1062609ac15583c305b21f1c0d988330a22190c394855684d719247af42198bbe16c481a85e705620d4410c826b15564f020bec5b10126018c2d68acb02f90ac600d8f1d049e177c2d891b7177a4b9415883510bfa1dfc3f4867b0c06085c2b74603849e180a33dcf5f1972192689d8f548c0709ac4c8820112010d4600d8193977a064c79342b180363c741278bbd25ca30cc2b782b1042e3d7c5af8f54856316c42f391b7113a30cc1358bbd00363c74127803125ca17f43c1877f0f6221dc2b7905f00121ebc0e885730c121dbc39982b112220d4448943ab8b6e1892073c2451e1d02e636589948037039c69885eb059e02e400d85b10bce177c81a86a70b5a2ef48db80e708a613643098603051a21ec0fa85ab10462014135834f0dee129c43f83ab1db1006e2d885e70bbe40d4353801b085e2a242298aab22f24b5c36f89c525a9180e5de81931d91123670b93531b5d0cbe0a68139133d039e073876901ce02e422984d90bd60b3c97285df0c262ef42d685b10bce40d4353832f132221ec10c81f50b560d3c37b84a7104621fc65b880507571904324432f977a064c654421994ea09ac43640e7875602e42f582cf0bbe46dc2d685b10bce40d4353801b205a10bc80880e704ee00b42ef8613132221ec433886f03ea080434b85ab10d6209c10b82190c064ccc67a40e78b62))) (q (q (ReplayFast.packedGroup 6 0xc4e6b581391be2491480f832e85fb51846a342ef8c6e3c3a164d3bd04c2082c0708b491a8d09860708f26841702b473f80e18c8203820a3c3a10895038607081470a6a02b400486350416357c394815b00122f9c13084031d2e157439488c484c3024422986f704d20bbc19b8608841718d422991dd02ab00246a740e1815a1ca42ad81470a6a002431a80e1012605541058f6b1abe3a5c22b93bd1e16100c43186cb14de40cc3a386811311082e31a82c90a6a116c105872908d21fec84182fd08ae0984162836f22fa319c2db42fd9af219a46b242c981520b249de88f08593116c01793bd121d082e8ef8d2c82ab18d46b491df1eb9038631a820b02aa3dac6af8dd91d2e05349de80e11e15055631a872902aa102431a853505920c4c17e86111af234046b2814d01c304f407085448627116c29a84690ff61fe48418fcb28ca37e43348de285fb116c29a8cc518c2337463b83d1027a115c13084bf011a053420f81a085930bf416486111af23f4468042fd88b611a43fc8fcb28ca4ef468042c9a77a31820aacbc31a5a3adc5b58da90c222dbc0aa8ffb1ce9082e22d8ded1ad23e3c7538f5d029a184466590b50f1a42142a293bd1eed051e1058147015a18d417e82950c6a002474380330626116c29a800906a204e416443518152114c4ad800706632c647224313878a2e5a17ec6350416024c0a38453015a056c39480091d4e3d746058b471996001c7258b1908a61bdc5cb82ef066d082e0a38535015a1ca4004863504160c4c6ec8e97029a292c9498e3d197e10d402e87b71da60cc417e8f0a866315743ed43138022082a17ec32f203e17f2146c32f02723622105c635028e02b40048ea71bda3d740a6820b1eee0cbc09c87a50fc21df46658a5b297a3bba105c0091816044612f8110828f18d4056814700120a3410542c9914a4912146c0091d0e3d0401989bc8417116c7538f5d1f1e2d1c95a8cca828f02b4394855b0a6a051a070c80b01c1051e004814700223dac74b81cf827623720a3cea71bda3d747c7814d02761f84665823b127a0004014924301f20dca056c0ad1e6a02b4060c0090c6a3d1a056c0c10c6e082c06080ad039e051c17e91df1a8d051e0a38f1d04063c3c2308707185e4e9c42383f502862ebc7658e2909862bf43bd87cf02124b9c28741478012051c78741cf8592080c10580ad039e0a3417ed1e11aad0a366178bb504c2351a0e7c20b015a0a347878f1d175e0dd40e78f32859302b410582031e1e0a86617825f17690a36793820b8c6a03020dec009183a0442060c1bd0c82002479c80ad001214d422d80c1051a0a84105819514ea354a105c00923be353c056845b0a6a082a150c1c508b63d747bb8b4723be13346658d69005a2f32146c0c100123cbc146829580123c5a146c45b0a6a02b400491df051a2ebc69e428d815a082e0048d53175e2f220cad1e11abd03060048f170e52002412f83ef127e509c15f84a70b9a0652056c20b0c6e02b40608f0e841703040dec0091e7103068f080ad018200240de40c1801202b439485eb059e021406086351da60a343208f5d1abe082c53a81f284171bdc943816108f207a20dec6350c823dc2060c0ad0e5217ac1678085018218d400481bd04160a363208dd88417002401a864103db525c7b541bd8c823b8a060c009015a18d43208f5c815b477c0de8d47037a03046a580090c6a14d46808af303da02b463041eda526079e0a18153117902b611d8107015a434c89f81af041650ea0dec011037907760f6906a837b3c9c0088f2b00124f2406081470e520a5c10180850a6a06f431a8031136e3dda0dec6351ddd051e39486f72952097c1f78e510d7646c416c40c183ce351c0f381470e520a5c101808501823e147cd8ef306623c7442a86cb027e11fc5e040c183ce07740de8f1d1e6600cc06041dd83ce1ca414b8203010a3e0c77581bd03ba3c720f3c729052e080c042800903ce18d46b48d3d1a023f846bc41e78e520a5c1018085001206f40f386351f263ec4a4c8dfc83cf18d40f381eb1efa3bf412781f283d700cc59741e79f1e3bbc7bb81dd8bfa3fac47c41bd8662051e0a38d47002206f20ebc08b1f961f2c30b8ff0837b3c9c0a3c729052e080c0428009028e06f431a8bc303ad06f631a81bc83af00446808c6115e235e40aa8d7e837b004469e4147801218d479740c1827e1b2c33040859ff60214060803b046a10d41b99059215503060de80850012075c37b919101823c642b78f3b0c72051a060c1d7008a021437886f70dbe06f4060801505fa472c0a7c73d0cdd03060428595001240cc25380c1029d051e6c38fbf03e63e62060c009010a40cc0de84a70d3218042ca81d70dee0b240608fdb20aa051a0ebc1bd010a077413286050e7600240eb8009206616b436386810dfa1ae435b9225051a50b400490330c8215040f541dd837a002414880850b2a0024819855710aa053c1b78602802b1afc0638487002a038a0dec25b0b2a08bc1e78293037a29e49528045002a1afa0dec595045e0a4c042825b17ba2574042825b045e1654962800903ce06f415b81dd03924654792922506263cec14a8d7b1a06360463181571a310a56008858c837b08bc1f19107037a0a5415c428d9e3a0d446a382671e660dc49d2852b1e69099e0158033198d) (ReplayFast.packedGroup 6 0x5fc15888eb04ea1bbc47e85ef030a063c5259275009a31620c7cd0f03ba32020c2cc8d03ba3492078c247001a39fc0a682d309c6061418580f1047e09bc1b59435255906160c283b11dea063a169c26f11d5042e1778003002a042c13041b7846a0dca085cff90215063e1dd810c8217042c31992e51ae23abc5258e5482170034040c4cb086a00e48948e590101031e8948e5929be061200acf3b001a370c00181b7001a0bbc00a80c720820b4c655810b009a00bc23185550812269c1198365016209ac3c482130fce103c20884790ae64b8427c86e7031e43ba1b2c27720c238a42ec927485a711542aa84cb1721031ea8d8caa802b0bbc23180030aaa06dc169836518b22b8c570802f0c6635c44d3804503621f9c207847907d613e42c886e70db619bc00a80c721ea06d470583c122310d962318555049a00cc04d877d036232aa169c3fd048e118c2aa803301361df40d887de836f3cec1b7800321fa4b9416992e5000643f4123800d05de00cc04d877b0efe1fa40db8f1d0c6637cc77b938508f906de3bf87e9286211e492d86331ded000e0dd81b71e5a06dc79f800d036e0bbc1d9845b0806000c20a94690ff61f9c89d841b029a324a001c40305de0ecc22d800d036e06ec20e84711b4e4bcc23f8003006610148a58cff027a36441b28f2088e3100c17783b3036e3f44742441d87660bbc22d81b703761074a71888c883b100c17783b3036e2ab47e88e7288070bbc1d981b7080651a43fd87e7227632c220ad45b18e9100e1e7840305de0ecc0db81bb006e2ab44468aad0836050c0a9810727c2387a201c36f036e003417783b308b6100ca3c8cfe88072ab4a4c8d3a876706dc79b439b9c9620ac7bb437585924b946f641b78c7e06ec79381b71e6509860068dc2836f00346e182ef097e10240db8463195601341308f3922761f947e582e506ea02c2130c40904c2451a0dbc1b7079e0c9621a81d527be15b41cd42678eca0ecc3ae412988e211cc09441b78c7e099c0dd82ef083a3c9c97282d3001a102412393370ef61dfc3c087e91fd20c9425f81b70806118c20a847f099906de20484bf0806118c20a81b71dee11f672a94a724b510761e7826687fb34d49378c5884cf06ec1338d4686eb17641ba42679e4e099c9d6877f0fd23ccc89d8caa865f141c83541bba292440419781bb0a560bbc6a692e517ea116c31c8f051f6a00c41228946865f0cbc218819303750cbe218852b037618e41978c5f1aee360c425833919fe52440e38d3a865f14ac1978f2103761514177845b04920ff48248cda87fb3c8422d88a528050cbe0dd86390a561514177845b08fa0cbc62f8d7719fe360c19c9141038e166c69d432f837614ac177845b065e336c6fb804d11ea11a2197c639065e339c19c91410b360ff4650432f8c7210c422d802b065e10741f98bcd054e252220ec3fd1e0d0cbe21880490b36107419c832f1c0111f621893d31b06339c0b2802b08fa3c122a2c1bb0a5e0bba2a0cb0b20ed14e603e93ca8a5718fc0dd45238eca188c3b141bb83763cda1d7c2330cde429c38786b5075e1d82071c0f32a4e038a274c13f279a206a272c5550dde1e82212c0fd1e9d06ee8a481ba864b18cc7cf41d3897e149c36684e48377074c0dd42d38c6635c20e9c4310b361d3c19c810a82cb10c4213859b0e9e0ce40b2937083a312fc4c941bb85de06ec0e891011ad507465718ae1086212fc29386331ae245549e988990b6201f424a8cf900964184312846304ee1c1457d41bb89d210c40dd8633064a3ce20ddd0910f061ec401582470862024c9b88871109603cc3198ef7042e011c21281bb03a607442b982d32a4e1072274ccab051a036421b8247223d13367578af91f3d126e21b849b186a129c07781d4894f00f420e85bb1f65126e02e84370b8610aa201c08b1b6637cc2019400883f09346a344198e261d8a201c4612385091e123824d1a690bbe1778f1287c7429c27443d1828a4f3a194c80f0bde0ca21e7c43517dd0f16247848709150e962f286888037006c245439f904a16aa1bac27720c10dbe01d823506a3041c1b9401f889a4cbc29183f323a2007a146c45105190ce621885b1130a192a197c04d11ea51ea192c5b10c960e1c213866d062701f44c841658cda166c3a7846d093e0bec1838165249a1832177cf350c7e3d12164c037086a20ba162c4510862018c21585af0e76010c286428da7660e94a254065889a10c444c915500260194939841884c31e3c10e420b90d202b20dece751dfa04ec69e40e180c2172a060c601233902b60568f35018202b607080ad00120bbc79c40ad85920ce416480ad01c2082c130828d058a06f417ec45316310b160de8f1d07a214e470782c5048253946a38033064a027a162c1bd00123c7417e870707a2114c29c872912ca00241628a7126ee285c0a48e28851b038410582c904c202b40de8f1d1a8e0a346e142fd87a214e46b88139248a1e0484291c10286052491341bd8e52002429c81bd0e0e1574229872904be0b1437b8e07172e13d4547868d0e72126c6398a8c837b097c0de42c9841614e407080ad0e5200242ad82c91e3a0f4417e840306261b2c537903314e21c1c79c43139f3e18dc7af42fda3be098410580e105923c741e882fd1ad604e41898b47199e49143c09085211d)) (q (ReplayFast.packedGroup 6 0x59607c81b6829716bc0e5411382c606d2086d0a706b903a62aa88de81af117c08940c78ae64e4a05bc03303da3762040c2491ef9005600180151e29007e1778003002a3d8c22d8d5d003e3a5404080c7197a00ac0038e3b01ae4adc9e1804b1bae2c2c05b40d79ec614dc06b8114818f3d8c6ae8e950a6e116c86181151eb602a45258e3b010f132c7188479018d020600180151ec6357400f8e9505de116c7b48081256a32f2040c0150006357400f8e951ed20bbc2ac808108663a547b1853712a902067b18115112a3d6a00fc01500063c6417780811ec614bc2aa8d5d08b62f8c1018087197a00ac23487f9179a3f2c074801f0aea090a074cd5d197a00ac7b18115255e016c3cd40879aba021c8618f5a810f14bc22d8e3103e611e4a188bf6810300540018f6304060bbc7b480810a52357422d8be3230e32f401584690ff62f343be9127110a04fc71d8f21012a0314a449495044102067b18f691aba116ca3c8f5a802b00548a48003002a021c0b282ef0006005404080871e1e39e40068ff9030e026a059c02f23fd026e29b810c810f000c47682ef000602047878087013637440a686311eba4b949478cb681373f44318875325ca41c463540879d1a366c204808680ab118c29684bf2772015440485db181101560a684bf277204f440488111f961f3c60487ab23f2052c059850f0bba068402a92eb07520f2a040c01522920bbc0018f19002a3c3c040809b01d205967fc8f5681d33c3c04d8ca51e1e003422d8203147202443fd87f90fce3f2c7f393b708f203a4788855508aa4b842c884f9098e1cf43738631075e3c5a074cedd091a1554961409b9e1a0034838840918d6021e046847f28d208643fd85ef2629020600a80812a0a0c92040c435020e021ca02401b88f2074a00ac00305de03a422d801b002a347c29b94b118aa02046aa84690ff23f2ca32818f19e902060068077840233d200ac01b05de03a400a800300ee026c04040f18862255204dd1010862064a040c52f08b602040b280eb26ea1fec078877d001a018c60d92d1196e3b640038045013638ca078c7fb0ff21df47e592d101e251946de40f1996e326c9b980f118f9059674684691aa61fec2fb8852810314bc22d808102ca003465b92b51ead05960ee810d9ba632ec06bc14d2525020622d8e8d1d2200cc0ae8d5280ef0bbc00180e9003601dc29790c308662b5a03bc8ed08b601dc9728b79010205fc0b28149025a232203bc631021a4b94a3c8f5c8037000c6a0801b05de03a422d80150006080c78c81eb01ae003403b801f8aaa007a03bccb70c5201da06bc4e528621a0c37783f30aaa1d8434d80d7036a43d42008341235a1aa424392cb22f647ec7a9900e83d7006c07482ef002a000c0f5845b040e32ec015852f06c62f32103c5290116116c652802b08624d345e688730ff617c498a41eb83d632ec7ab802b03e64d343b682410ff62eec76e41eb88b614a40ee800d196e01de015807717990776294845b03d632dc6e8802b009a1fdc5e6938b1c66278458d415d8bee373a00dc2ef01d200540018f191a82006c8c3815c82cb18c471e415d82ba00347ab946904621fec7f18ed882bb05947ab8dd102ba12ac719415d8406057480a416583d6061a085c43102ca1f32074c0031e1d00560018f1905de00540858f0f01d207741038d41201a487421882751229081e22d8d55196e3a34806802b0a6e2f320eed0c303774b9480a418f9096229a074c10b1e1e3504806855504e203a20c2c69d0859042e6a08185031e4034785810b065e32ea0c7c1851e16042c0c3c631021906166ab900d1e163d7c25f852709d1005600182ef002a3c3a085d00d021504369728f6a821712fc29484e8802b350480681f2800706ec00180151e59035e2aa86ef07e606d487a8761077e061a068d4d7080d005631f801481370314a2e83a2803715541f9910a802b06ec7938003801a04346e481850006005408682ef196201347308e84800704347a580030136115404882ef002a04340c28c1708b6155431c801b196200bc1ef93b7082211e42b992c325c2164427c84c70e7a035c9ac82130526122a00dc01505de000c0868185013618e42aa84550122003460b845b01a200bc1ef93b7082211e42b992c325c2164427c84c726b2035c10982170526006c78240d7a69e09ac0a9827720c23992068c45b194200d429784690ff64e0c3f390a304d9026e1778003002a04340c2809b19d2361402688f52699026e006855501a2026c79086ef07e6427c3b081b9036a0efc35893408137116c06b802f01362bb4297929302a61ac468a40d798be09240f940d18aaa003460b818f28621bbc1f984e50216100484f90f503721aa48bd809523f60c44068842f01ae08220c7c24304ea03a6297891a81370134124809b21be1dec14f80e8830b0f3c1778003002a043487e863925ca3c141118d82821b18fc00a410b8aaa0fcc0da90f50372061c5958ef5021903c6265823f20ed005679b8261002a042c00182ef01e23ac466b94650f121df48488ff91ae503c60018ff905de0054085800d081203c41588185049a17c462c82071a1d06160c781851496351a078c41f05de000c00a810b001a132c078907703ba08fe72c94c5023507760068e7f1e3a433c85040f19ff20034204824701e2) (q (ReplayFast.packedGroup 6 0xd8479240fb9daa46ac7a540618c62018407d812510d233fa092cb8d10d234ec5e58d2a81f7018422e886901f64ad46d340fb80564f0c74240618c6221a46a688691b92080c43484310c6a018407d80ffa89e38b207dc86908623d140b1842702963d2a030c4bf0a5218d401583ef0312117402687f700c22d0459e947b255e1fe407d80ff1f96075c7f8827b1161018625f850108ba184ca3d87f9018a0d047e581d729121c9c7f8861d1171013e0b58a9900c20a0c3b5401b802e006c102804f024906660988d211a2d013e0cc804f1d0e10c49b8849525661e04842877f0fe221dc015813b0c761e142a180fd217a20dc02888870972067c18b839d09020f5a028c2550575013e0279149037d013e74392b30f0242143bf87f110ee04ec2a1802b08624dc424a80fd1a2242f441b84b9033e0144027839d062e21a43498745187e0bca102d3e5003504663d287a70f2e21dc936811883334f940378125a292353a037d39d274e01bc3be87fb28d23d1a037ca6d1c5d006e00b84d904064524037820508be01341718bc3024a17ac10a8af3048634f429d947b0ff61fe48418fcb015e050c00d8d7f2552345c4158d6507de0af42a981b480372bcc9a98d17033244a46b2801b2425090e10a8af1009a117c0168814842b049410a8b8d04860954791414b8aa610c426893072812147c24e84971f861c4488785d70296174a092c125037f21a46c14125809a117c101821504fa46142d0825b28f61fec3fc87fd0efa3f2c43b8a6d224e02bc82f813f0286084c9078ab122ee1a440df82e117f60494722427d988651ec3fd877d14da449c732813f061d0856015804d08be14eca3d8bcd27161fe43fe80fb01fe3f2c43b8ff1015e417c1d3821517264bea10ac21504fa1ef45e3879285730b4c15c430f83323c82171c20305c60ae6218842705710bbe6c093531a310b8e10182d38862192c2d88427093a125c03e8625206a1c6c7e1910f0ba5081600b806f2292081215ecf7904ae0b8438186b90df2196c32c849124f20b8a102c20504d6372a102cdcb040633cc10282bd0a7600ac7628bcd08b62c3431d884d1bfd0ae6218884d0a710816015853b0572130409a8a6d0c764e943c286c7110e081423c8b172282395c03e85b12a22443a15cc63b08622264213801d109a521c6ca42b18d8e1b244d1406fa292080c15882b905a601bc4348ebe8247084c7e0406f809a117c26c80091a5600ac29d947b27162f343fd87f90ffa011c07c82410efa3f2c43b9127132e3fc4057806f07b6031413b81430426036c5bb812285a70b4c584804d08be2bcc6c1844f256e2adc730802d1a2e35fc69e80951fba46142f192b885a72c24004804d156e4a3c7308d15028641bc6be42b984d621a470042b1a2920ac422f82b905a634b45b6802b0a7651ec5e687fb04aa094c3be8ea11cea06644cb42d39612353a15cc20322920ac415c8b090c7610c4213884d1d110af621882d285733474026845f04060ae431d92b7005a2b4c4268d3e8573013426c947b01fa4a3c3fc87fd1002050c7e588770f564cd403882770426398415c82bd04ae0f0c41b813d186207f2169c5b10b3608bc2e942b1840645241588d011b5204ec21888d68563136429d8431084e0ac44aa42bb89d210e45e642b1909a157a135c0091b9109766d380091b51092e2188fc70b0e2aa422880910c960ce433c8300817b13444404017802e02f48ef829e814f4f0c73e401799523cbc00b80a380123cb200bc0bd056209ac101824b1b82028c00b8e271e36130409b86c28147013422f83ef04ba22b415d4017805a005c0518f2b1e3614a43668219255e11e407c828881474f6405380131675005e0b184d120d2521497780a7002e227475980a2814f0fbc12e80a7057e258421f90a4856339f4125826b17963702135c0bd22ce3b2205ec0bd1a8908fe2d885b90c5502f6654826b047e02f422e8ac1105908fe654823f04d6117495a829f1cfa097c01583ef1b82273c3fc87fd1f9621dc18d82fe853f18c4796426b847e02f414f82e71b82090e38e906a847f092c11f8243049508fe4e787fb0efa29b473e93a71c4d02f611f82031a8a32a405e845d04d63c6a05ec0bd053e1a3c835877d0ff60ac4177813f05a50bbea3d8dea85a741ac3be87fb0f023fa4988846721f50ac6a3d8dda84c31c7489340bd84c2090c1308045053e4acc3c08fe9210a04ec26c84590a86018c05e80631eee3e5c9dc839b1f260f6459185e91fb90a7e0048f2e817b0a1c3e480bc84c3092c130845d1d3209ae09f944c84c308bc26c8c2f274e211c9ce83f502120b7c18783330d52155c42a863518f63c92125d3e51e5d08fe1018d45195208fc09d825725661e04842822f057e0f0c41b424790021eac3fd8797210604c49a893bb033e11e4843424388ba4ad211fce7d04ae0fbc381824309b208fa121cf7904ae0fbc38186b909b2509411781c917ba2d6437c423f808a025420980c502360cfc7058367209d088e366857924b6088c3f6843b24bd08c63948014844713ac92d417580ae05d459189bb0c1e1972104c43527be01743f142078492092c6b7420188ba376206bc45b01ad07b623f865483d73f345cf41dd84f2353a0e5c03906a1068622f845b19f9064e13c8f40831f0fcc78540b7816e3d720c3c45f23ed) (ReplayFast.packedGroup 6 0x129475e8ec30aca373a1aec33f00de34841a8c02f22d6265a127c169067e3d220b4cf3f02d23d020e4c9cd02f505a622e816906a2093c22e842308d21fec3be92450b2a096c9628e1903921f640fe424f881602b4211896b005e108c6a984690ff61ff43be87e710ee49142088573049e04e449a8904849f39c475c824f03ee3a6a1a8c45d1d024d843fd877d1a424dcc71541699e8230bc9ce845d08162ed405682411aa614940b48f42869b0d2c00b802f1a920d4419f8d2d069a00bc1abc19906190d4600b834b1a9200bc9ce834d95464bca1a5c01700220d2c00b802f043e243a1a5c0170022005c6a4833f88ba516a19bc14301f24ce2058c04d01624af4026802f266602c4197c4af21921e2218dc0170636030c01786311af20cbc21c8aa3273a34b40cc9264865f030ca2d8d788637005c0618313843e00bc318890e8147115404892d30bca2f6c2a890530d1212c424b883a802f028c7869101002d0c2e30984310c9616c439d859b134e125c4ac89570ac2169c41187f50b0219c4337871b1d65005e00b8f1101470c2c0518ca8861f0c3c5cb430b8146005c8808cac8037312c00d8c60853f0d2ca8c844a8147028c00b9149053d0b4e0a29201246d0a7e7fc8f2884a700fc050417b81fa152461b40a7873238b2051c17b27ca028c14f82d3014d028e1698dc1002e05ec14f82d31e52080c051845f0616094c795430b8aa2258c31d8f3085a70b8c0bd429f82f60b8c6a2417b802e080c0bd82d31e5e3514794829f0616306c73e811108ba00ac2a48bcd04822b042ca92c5005615249b08bcd0ff60904560877d0c1208bc8939177025a04e48f78e3e861f018c0498337092e53e49b8430b9a8a3ca414f845d00560c2c752854926c22f343fd82e70efa08bc4bb91268617001473e429f9e5e4e74176829f015a3cc2179c10b0ec10bb62aa816987f6018c9ce8c2f02d21aa48c142d382f6351416980a79b8200ac05342d38406005c0bd8f2f1e520a7c16980ad1e620bae2aa850907f64742169c4c5160e18d4798417b802e05ea162c30b29b90af622e906c8577131424b8513163a0ae637884f482f744040bd429d800a353a13ec6311a9d05ee445817a84f718c46bc4261a78634b2129c02b269a14bc1be41858d3e0612123c9451b0506fe70086351c0505ee4348f3e82170ee468686ed072103c614991150ba5014629785491d75010e2978d7c802f005c6528043002e3c32021c01700a2212c02140a5a8d2091a021c43110e216d42d7937100c6024c101886901e2114402190791f8e2aa418086b5058a133c225856d0d82009c06980a504da0e3c08580e50175042e101817b05d60fb433b8f1881e3042c4348431037e03c436a410b80c64a84023810a848704f409b8e08840b041421740f189b203c20e1d24d00c6306c049828f05f2083421780f30699058e31d801480a3005c02840f18a8610f2028d1490406014407880091a82058c6eb8b030c763c640c3c5b100fa189438a801e82c7061c22f8162830f117c95a800909b23a54218864b030e3a4c268843d12aa144c89441878012140410040f19a8201440928067a56a39e2028c067040a00241218d4100a2375c6ea863b1e3214ec2a980f080a300ac004804d04c2070c44c85b1003a014409a81870c76050c82e8f1880a3117c015853b271601445e680f91e16094c4be8e1684c30024123c2011edd090e28082430402375a121c243005601343fb8e22848714041008d5c840b019c43482051bae08563188dd8840b35040e18631289e38f20e1d44f1c75019e0e18203113210c42d88067084e0c4a100c63b003d075e7e587cf0162142c13b862c838721a40e192a91e25070e28081bf8cee007a0a5cd5f0c623572092c45f0401015631d805480c31a14a03401b98be00146274017802e006c1018061057232ca07fc7a3033d03ee3188cb0811317e467040618c6221a4658401b802e452400b801b00c2080c04480fb00c218c429d80630406306c93082dd108e050c690804701fe024c22e81250296058e0159317132d052e6958d15048e4c42092c4d904be3b5c09240fb8406018407f8063108e03ec1cb80f701a903fe9ce8c2f00c605a417c82fb00c6306c04980d5209e011c079849f004e19ac24481c305be4e02044c631011103ee0b78d2101f6035621893708113022406a80ff02963a1422e92b51a99052e04984d903fa306c22e8075024a11e425e853b0ffd037606e8bd51cda20e2092c44f0bc601d43eb885e81ff13640fe8423192d03ee02387ad0912127a06ac06305da306c218887126e215b4a48848916aa321c24f4089a74e011c04480d5027e04dc6844089808e30bc26c808901ab158c790408982124e9c0318169200a0fd417c939d011208ac16f8333241e035435486fe8113011c031809311a60d4c0dc88d504e6155c1ab844f11ca180436c8475089501868a4845d0112018407d84d901fe0a74a2640ff8c62018404480fb09b2098443483da81f718c407d40898c62022407dc8691a9902260308203011221a46e44089824a10c422e8089029610c4213863501fe03ea0a5cecf23563d12044c431011246aca488f2108f204fc2024125886211740e28089037e109c31a812501ff21a407f8163029506fe01583611e3d02262948869005602245e641258056))))) (q (q (q (ReplayFast.packedGroup 6 0x357a00fc00700de1ca400f406f802e001c006855300de0fcc08980ab036a0cdc0dc40ab9ba633d46c5891d026a2062037c0071e16005c017806f1ed23574053c13f061901be9548017000e01bc9a4840b001a3c2c31880a70e2a09c42a98459040621b414f85b110f20784606862b0c4a40dc24b90a717ba0d7a053c0b71abd01be0038501002e0034394827500de184c38a85b10a9a41743158221122240fc492891f283a07d41cf885a80df0c4c3b68686800f01bc7fc8006804311542659103128213ea003c02100de005c1018007014e014405580f70341069e22980091aa611a412087fb10ae1df437b924526e604e419841a19836102c0568009024e0624229855d26c21fec3be8795266e11145d591a481ef0024073845d08b63d1a055c051014e102c0568d5100122a8c01786eb0a9211a43fd87e7081e104423c857303d2462a053c051014e002420580ad01ee049c744802f185e2ed411c824120864cdc6a984790efe14943f491bd0155049e22e845b1f7d02ae60d8093152e18048ce85af0156174207bc00905da039c22e845b1d79039e37584ff0a4a11a42818d52814f014420580ad1aa200241768d1c80a3306c2298093098a112c2f085e30742395c8fa866e800f080c00b806f0042029c02880e71a9a3d149ad87fb0efa491409c8f210ffa21dc3f3845b0a6e354c460800718364f9420680f70c6a3d2207bc24101ee132c83b8e5902de3f0c49a8c0f1e0d03de49a8e1e81cf4f9400280c31a9d0146073805101ee3a12028c0e7024e068475d845b00a2069c6a941a1a7ca30bc08482bd07ea06e41da852505ba354c06f824109e1049e69593e505da091a07bc045045e018c617810907ea0b7c071833319464dc2073c0c327ca09f2053c06f00422cd407380f71a9a029c9f28f48814f117405340f7802e008407380c3000a05f46a740e78042005c9ce80a39d0a030c68e402180de3fe401040438aa2131483280a28043005c0088cf30042010c0268d4b1cc23472021c02100de005c1018043081602b41758d8100f2050c0a990771a31010e01081a100de039c03780170406010c07b81c10b6202c403c82770286418c2df90610c5611242228723024e079c29293550ff23f2c31d82ee83cf175427b41c18aaa0fec8e890e7016209dc8319061089211142ea884281ef35fc0f3807881cf18c4021cd7d00864a4c0a1815329b5008600b801119e6008400b80d3805e4f0c68e4021804201bc00b820301a613142a8906508be02c403c82770286147428f849701ce03dc1d2906081ef117c6c18d8728de432c9da40e78aa20fec83e871121ce360c81d91cb2315034e010806f04062a941758d4c80f3117c9499339065e42d2010c017018633cc101801700de030c318802100f200bc2d8863b01ce153c83e871510764b34069887901ee0a0417840e7a78634ba069d07d10764b3438b892080f300bc1304021802e030c0108cf2804b19bc85383aa804307040e28017005e117c026808d00de154431880c3098a1024101863b004a41942b985890b3210441c480210fca0c747e582c7216a4cd40a181f90a3a147c10d84970f6619bc03c871b15e100961178293008a034c6c38e430b62174418191b1004a07ba069c22f0526117c2a884c507f6502405882770e5e413c46d81b301ce034c18c41c1802e18c4037845f0186080c31d81c10af23f9c01087e501f23f2c85a824f02865082127c3fb1aa107062a88d3d12c634fa0b5cfb100123eba0accf3f01c300247a0406f82b24f940b5806f02b2005c10191df049e00bc07082bd25e5038612780e11712018c5aa802f23be13bc186416b82b24f940379167002e01bc0ac816b0382102c1018117983609ac03192dd022e09fc031803f018a2f5424983d884d7024401f8063108e0e5c07b89b922bd07060b5806f02b2005c4458b891a4218c47178631005e0c3409882431d4105ae0378b8900de459c101801700de0564070888b17a200bc0b58dcf0af24faa0b5cf1f02d618c4731416b805e13040e040e1a542004c54c828302d63fdc21f8709208e038211fca8906de189a0acc2b106d609ac1b5833f056201bc00b8203047e056401785b1084606bc5978da4847f05642d8823f06ca0abc31d8dab22d21c2a1b2cd97055f150c0d7d13b222e06ba11fcfe70fde1de46cc8543035f08fc1b294cc82b33fdc1298441151216c483190350c4a0a04157837d0e0a413c6e3853b035e12fc0a1815886fb110454485b120c60dbe3128281055e413c0dc8515035d0dae00b802f292e0cfe158806f002e0cfc6e2436580964fa21b0c45f005e41bc0a19339216a03e43c48c4105110cfe22f8ff720c609dc058431b88be00bc3f487e70ffa4d5c0d842b18562005c18d833f1b950d36017830c869700fca2c431b802e30ac158c2b100dd0b069e18e808563222c127d1df1e7d05a622f845d1bf101be00b806f058201bc9f28168847f00bca73417d850e018c11f80ba82d305a400b806f1a920024017824f005e16c46158cef121a150c23f80fd0872203c40185f5092a05f499f4169802e05a46a481a128b505a66a4806f002e00240178169049f525c67f4169805e14ec23f949722760ac4210406f86960c6c00b8203069a05a4037824e86bb2eec3fd406f867e01bc017840b06ba02b48b59245261e) (ReplayFast.packedGroup 6 0x1de121885d1915010e62e817919c1008e03b8ff9004601dc00f8007002e080c0218c52810b38643758084808705e40218cb080f304cc63e404388160bac0568cb4804701dc0038203004617ac03c8043215101e600b801f0046001c0bc8c52804701dc00382031962114c2a884c528de47d482986df090e114c2629065074219bc2c29065089619bc0118a0c80ef001c653807700f2007c00380cb022a32c47fb843f0882489444e8631116e32ca08accad196231f43188cb3022a4f946344115826e1dd465740cba552001c03c8203003e01dc658863104a63fdc65984410c7615345448285047e16cc65a904f07f6154c0dc40ab98b605e466d40a5816a314a03cc01f23be01de00b801f000e01bc1d68c530702207c656406f8022314a033c21f25e5016e6308033061a3372012c14d0a6e00cc9ba8d530f3e2a9c120857302725044785401f800e329200ac1e500de224a003c017000e019c00f80151e3200940b1840b022a3dbc026853526aa4a4c3fd87fd02a61f9c43b834b1c75009600b800700ce007c00a82010816029478c8d5d022a2f845ef8f6f0a6a4d546a987f90ffa3f2c43b8bcf25f5007e00f8ff9004a001c00a8f19002e019c31d840b1aba045474a845f03160c9a012c01700ce001c00f8551002a3c6431d802f081604542a3807900b64aba00ac01f1ff2001c0338729002a007c03b8025107613142a790650e2a080c2478112804b007c03b84c50a9e419438a883b092e080c27c86e70db6009203bc0ab000e005c033800d005e102c092814b019611e49db88190fd21ff42348077032e3a5c3188e94821b3c2c80681391d29032e00f84c50a9e005c003806720ca052c00680ab0816032c101859109f21bbc37386db00ee19bc39e810c8197131424b93a30196146c0c1851c821b09d459b8917123612bc7a740ab8e52001c00b8067003e02ac00a84550aaa003410184c517b611ac02194090122131422a844b20ca4e0c1e2856b0ace09b4148830321ee1cbca8640ab8e52001c0338015002e019c003800d003e080c0558479023a20ec23684c50aaa419438a907d1c86051c373810c828f11b489a871515de1d741fc8683214e0da208ed3b7001a102c18d80768157007c10180ed0155044e24b85b1218903b683e81670aaa21e438a8e43293611042ff904f0eed02ae003801f00ce08f40a586db0dce50c478584c50aaa080ca4d92a90882419ca0483490156395c0a740ab84ea2cdc1a98917123623343ab84ad212501de10a811480cf007c7fc80070012019c089801f002e102c055811d00ee039c07640779ab601dc68f411d881603b4004811308a6155437580e7297e356c6858a4f19e903de09c86f71e1502ae0038067003e005c05580f70012044c78c86351abe3a5c25981a681ef4b740318c1b0126019c004801f000e080c37580f5249a0e5a07ac4530996051ca4540ab800e019c00f80170816080c05580ed815a3c62055cc1b0a11019e0338ff9003d026e2b4938280cf019c0038017013600bc73c93c31b79026e003801f0012080c047c4c508a6024c22585e11836211c0318105074201ee15d842e80cf007c0038067002d01be26284530126112c2f085e300124b7424b83bd23961c84857828f1392083434183010ba1019ea688f0b098a114c004949b255211e45838f190c6a357c71e81331031007e04d801f000e005c017806f001a019c74893c31ba5019e006840b00ce01ec05284690ff6033c01787e70822102c052800d081202ac6cd808f1b15033e01f80911fee028421f80ec80cf00340178067019e150c07a83611bb216c40d740f5801a00bca2d845f136a362a047d0830a86130455b8131011e17cc08a40cf801a0c52033c61300cd02de69082430619026e0038f110136001c00b806f005e102c05292f28157388c0ab81631edd026e003801700de026a053c40b022a18c43a9409b805e019ca2d800d081610e422f8115123a14ec407863b0d8e1b3478c818f15dd019e006802f00cd01be8f0801e80cf0494979401f800e3504003801f00de01ec00b80671d223d9c22d809b11824d6c6a9800d0ae61fec12080ab0efa491409c93931e15019e03d802f0816019c00480a5256a354c74a815d1d25019e089806680df001c00f8017005e029c6ac806f001a269467a406f800e005c017800900dd029e0538e91016e00240068f691ba60d8c08e40b79ed61174748802f27864adc9b08dd300961fec5aa877d0a0a4912053c02f1eda213a052c45f08b603d200fc0a7000e007c78c8017005e102c0528d591ab611fc33280ad067502960538007002e00bc0528f67269a07cc3fd87e7082202dc2fb8f68816f005c0538007003e02ae78c840b015902960538007002e02ac4c380a48157001c00b802f014e002408992f2814f001c00f8f19002e029c6ac913b0fd21ff4a3d863519ea357c004800c814f001c00f80cf1e32005c05380ab0c763da2055c007003e3c6400486351ed5029e017840b28b610e422f80ab0012003408a891d0d92203a00fc01f000e005c05b8009022600bc07b80a728b63d9c9a681f30ff609043f380c70821044e22e845b1ee1029e785802f014e3c4205bc01f0012001c00b802f016e03de0378d58816f001c788801f0012001c00b802f25e602ae22e92a9103e04d471e406faa56)) (q (ReplayFast.packedGroup 6 0x44ec10b8aa30fde154c3bc93db09bd010e004805b1e82010c02d802f0012516c22d805f1d7a3c7c09e830c80bf0024017805f1a420c3412181311c89017e05b8ea08087016c00a805f005e010a02fc015001247846bc4043a3c200246b292f3061a2a8c09b92a91a2d006e040807e802b001c004801b002a18e40528639005e00242f5906b0ef61dfc3be8fcb10ee1fec02f804304ba4d6c6fe882100f5010e017906b0ef63f2c3bf887700be410c23c863908a60024021407b8c823812021c1f3293637f200ac0070086016c00d8297001200540a0807b1e8e116c29b81a680f717ac1678009011d0056003804300b6306c00d82970bd60b3c00a8241052e00243208f4708b64d3407387fb16ce1942021c00700b6006c021884725ba41ac3be87fb208611e40318c1b0126114c14b85eb059e0024320934d015625a40b0924d020a178403d83968157211c0a1800901563c7c75e813902f502ae4108f4c8087001c8218479033615cc02d8c1b00360a5c2f582cf002a002432082ad03e63efa00dc007008618e400d40a59b960206017845f00ef0a6c15285831fe1017e47082fe803717ac0ac800900be006ca3081408037002402f8245003600bc3208009292e36e42d48e048037017c1248de307be006a02fcb5f00fe37e2021c05b00ee010c00385eb00be02040a084230ab2073c0ac408180be0914120802f001217ac040816b1dfa0d749a640818c820024979845b024e16a4781405f8bd641ac02f904280ef018c003800900ee211c5aa81430c720d440e48eb680ef016c00380430bd605640048b5f048a11fc29d864105ea4aa473485a91c41016e31c8006808701dc04b800700b6211c0a1806300122d540fe912710321dfc3c087e9210a18e40038043003611fca818eb680b7016c03bc0070c72001c01780090bd601dc22d81f325e6020203bcf1f051605aa02fc77d0ff64d3423f816a80b7001c95480090c72304c40c847f1e81010e89d8e5c803744ec7be40018086008c00f8007002e000400d8c53016a314c37b825f00be016a037c57d08da25a202fc00910ae1fec9ad8ce308ba18d4234884119c9016e37b825f1922116c42b87fb1471006e0038c53002e001c00f80230086000400d80cb023a26fc00b40518f9e03ea00dc5590036316c23f8c5d0012318412f86350432318c36383f105e5006e01980090036016c66e863500a1016e01992850276117402d405199b2337c2b2879e8037323ca958c948003010c011801f000e005c101805f00de006c0088c4f18be312c22f94b70ff61fe43f38fcb1fce187c45f8001015e4a340a180aa803701bc9f280510152006c0618c9300ee1fec3be9373166a31f2037c0a500dd02ae83b8c4c814b306c187405f800e010c00b801f0406008c02f811d014a02ac0088c4f18961b4420d8c27189902ae0be801e814b047405584d11a4244a40a180a48157014405488470036050c0618c93101a321202fc05f09a234848948143195a0296008841b1895017e004805f191e316c6418cdd1d3e4dca02fc05f18fa130405281310af6313a052c0111092312a02fc25f1836018c02f8ac522220fa4a35407984be042c37685c903ed015629d847f081200d42bc83288087008c00f8b89003e001c00b804318a64e9c00840438406005c003801f0046010c03793e505420bb49f2805502f218c4630405599ce18d46744043803e001c00b80a50046007c00380170406015402880931836018c6178ac50086187c12b822b05b60d54a4a4043a73a010c03c80aa81bb042416e93031716037a03cc03528d2373c3fd85790efa24e462f40558046007c003801704060a84037405180223184008863118bd008e02a8ff901ba00240288023003e001c00b807918a60044031828716ea04546298009027249143be87fb0186163a06ec007194e005c003801f0046015402880dd1912045c03780a9003604bc0618ce6825f04e4922877d0ff600142c7411785fa01ba06ec051003e001c00b8d2100dd014602a8ff900a1022604d844a80a3005c003801f00de007c0038017014a014203cc5c518ad01460118007002e04bc02a8023003e001c10180791916331400280511e4101e602a8023003e001c00b82030152014400d8079248a1df43fd80c300ef339ca3b8c9280ab001c656813300ee008c00f8007002e01549f28089191203747ec875081bb0024634845f027a053c0a68cae8113005c003801f00ee01549f2906f0286106c6344055826601dc011801f000e005c10181171912052c06e808919ce33145638ac319c6015463b4089881218c404440dd8406005c011807702661344837922502ee0d1c83780c5007e102c32f898b01b9053e2a1928b0ff6200484187e70f56067c07c828908f22c442078c750002111a0a5c133028f477c00f41178816018c5aa9167022d04ce0038cad0046001c00b81331916315c0198653061904ce01180071912314c00b813d103d03ee25f936b246102260448c7480ef001c656800718fa001c00f802300ee03ec6448ab718d103ee8ef93e501f632ca097cc8918fa314c65986cf195d047662d80c319b501de00b8007003e008c03b80a58012029208ac009189e032e0618c9280ef01dc6568c890a8632cc22e84690ff61df49228c52811318c4044407780ee3304647812f1905) (q (ReplayFast.packedGroup 6 0x29c00081d5092a00dc05281b701f201fca2340a580024b94844805b8c62016a047c0170c7e000484492e516f1020e31f800100164b943188f5c8047005c01140558016370200bc0010532005a01ec00b1d91005e02a803d002e006c6a48007000200ec5a392e503aa06dc10f849501f23dea03fc7fd0fe2018623f84b480ab00f400b801b000e01540008b4725ca087c23487fb0fce3f9c6788d1b0da2010e1048d06802f00f4000801b2096000411d801700020154972804280ab0004972827a802f002c000801706ce51f2021c001168e087c034863111e2359469e808d0d9a094402a843b0669005e0878039002d006e00d804280b7003474b8ee3024a514a02cc00b1cf9014e0058f0c80873fe413e403d80163512013d0891d09008e31f94b10001005e1f78b73020e05b400b915c803f05141bb400b8016006e9728000802f007402c400b8002430c005401580f2155a005c01f002a005c7a4801f002a002c00b86391e29002e0058017a3ae0002005c00b003e005479f400b802e007c00a800b00363a1c0008b47004639dc23c8dcb16263d1a011c13b00ba10cc7008fbb0b8e10a200dc00123ae006c00f80151d09006e00091d7001604ec2a18001168e005c00f801500ba10cc0348bf50476415c07c801b1bf61a8c01892b103fe1e040df86c7210a3fa40d29175078611e425385590ec9006e00080170866017411d9057004603e45fa85430016007c00a815b030a00f440981030ab2126c7d985b50c6a006c0138fbd0322399a013c3110b0e0fdc133852308320adc1c5885f174e443a00dc00117ea10cc02e8813030a08ec82b81031f6616d41888023012a16ec000803d00a615b41fb802708320334887400b80022d1c00b80d7051a007c00a815b086601740c28069001635fc4788d2d1b0639dc2278479223a162c42f934d15ea101468b813d06823592005c001051a007c68e801700020a3400f801523ae00045a38d7d19fe17e400593dd092a075200bc01f002a006c0ac801b003e3a1c00f80150036010c000843300ba10a424b815b030a04ec00b844f0bf622242f14017803e005400d804300022d1c700805b002e0904030405b80022d1c00f80150036380422f8043177e3c12021c001051a2d1c0ad843300ba0614034821f11e234b46c182cd131a51ec57a8d16803700042f68001086601747d980430852125c00f815b030a164c2cb910f0b7600047d985b508660174214849d051a2d1c00f801502b6061400d80538c6a3d2a00dc3f70e22006c3af86dd0c323c84139942f06b1010e0008fb30ada10cc02e911d278e110c11d89ab20ad007e8c38000802b007c2f581631116005400f863100862fd4000404380863a1c000843300ba08ec82b80f90a8604eca3a94070f0242140cf8f47029a372a021c001051a353a011c05d08662fca00fc0010c7e18c400f8f6b0bda18c400f8eb70002152400a8df902b60a346bc863f1ed610cc02e8429092e127424a8fb30bd6061477e92d10efe1e0431d87f1210a3ee42da823b07ee415c07c80230bae165c88787110ec61d7c28986dd0c321294977819f028a397200fc01f01b2000200fc01f0c620004219805d1f660a342f5803d28ea15b4021826f22c6020c43689ab278d010e63c8000804710cc35084a708f212da00fc63100020a3400a863f1abe001c00f8001051a18c431f85ed1abd007e0008d2d1a02087c219805d1f6600f42b6823b20ae03e41ec8d17028a130409880fe803708ec7d985af0b6a10cc02e8429092e12740c282f700a61aa411b85d704e6443c81e87110679005e000843300ba08b48fe859b08662c3c9e34015856a0002003c53b0a92349a000c001002e18fc0038cb110d20004654400780463fe400a802308a21cec00a80230036007c0008017059e092c31c80068047000400b801b002a008c218842729220714167950906160ce2011c01b0002005c14b8015044209bc2188914803f018c00a88990002005c00a82970862218200dc869002b000479680090002005c31c8f2e800f380478281c71f690006003863f0001001e003805a8003007c0118b890001001e003807f002a010c7fc801b01a5010e03f8015005e30ac1604015800e005400180070c7e0054021800700fe0f7c9db8479011e2f6c052864107be4edc23c8bdb182e03b400d8d84814b006c6c1408f802a010c017800700fe02042d88c17005e0f7c208857308be190404787150aa6417460688790286044c9a786a516c9023ea4b8fb68103525c7da407f800e18fc03f4003852e1904001407f802a01fc00340438c72008c0218b89003d01fe14b88ae80cf4dcc0a281ea80b732c400ac009002a016c659405faa162e5a02dc639028e002400a8cb3008718e40004015802a3fe40214015802a016c0aa40438086016c120801519860552021c04300fe016c0708015000e017c134802f00121904a4b8e0500ce4e4a03fc043000e002402d807f1bf205a40048193016101fe00a800900fe478469684771a0101fe004945b0f3a035c1a681372552145a033c02f001215cc2ca841107be241c6dc405f805e00240334043802a002402d804300be4ef46bc405f80be010c02d8015005e0024a2d93bd1a5a0d5c551405f8086016c00a800700124ef46bc93bd005e00243208d8707e61bb442c8d3d25e6) (ReplayFast.packedGroup 6 0x14a00bc055002e016402d8003000200dc51a8007086a18e40c48dd51e161f4c6c5817f131d016e02c801b800e18e467a40178006114c2f582cf0002131402e8435030a006c00b4059800e000c000861119e50156003800121123662029c007000242246cd4043800600248f08d3c807b000484480030012478469640319ff2357a013c47f19f5009601980030a92193c23482410ff61df442b80f70131008e0038054801f00440074017800e33ca007c001000618444a1800780020f3c00b8027004a005c013845f0062003c4e1800f004e005c22f80070062190401e8023149614dc28081890152000c00480011dfa021c710403d800600244e18f088047003c22f8027000e005c01889c30006002477e88211e05003e0138007002e00c4054800f000600240058eef0c16233ca0085490ef63f2c01e8f93029a008a01ec0030012002c2a782910b9e24b2018c00f000e0a540014017807a005c0138fd1007a00c400b8007000600247f08f02807b00f40188043064a0002021c00f011d00f6000805d086a06140058003006202b400b800f000e009c2f582cf00123b8c6af8f711ed63c6401a879f0ae6026c8c540318062005c22f94e3004e001c000800300122adc1048e20806314040078007004e117c0018009006202aca5b8193103a26ba018c00100ba2cec0078007004e000c2f582cf08a6022426280a6804b04ec40f8027000e117c001800900162efc777400f801e020400bc0030012002c0038f2e801f0004001861102aa001e01280070c72009c00b8409001e17e47f08ede801f003c00386391e2100962808639000e003c22f8017004a00d4a904025800e003c31c802708be3b74988841b15ea01fa00bc63900a6001e05480070022009c0078007007a002c000845f00623ca4958877b1f963f241ee8058800f003c00080030c2218d4013818908be001c00b8409004a15640218035123219f411d84351366289c2b981cd03ee175ca0c8a5c8087003c0138d370bf234e2012c001004e06240018611001e005c02e86350bd60b3c59d8025006a08ec21a81d50856127424b85af0cfa16d41fb808305ee1c6428c85bb0d4a07dc07891cb11861b6426786c5068607f4a4b811f1ac50096013800f0002117c69b931115ea010a007c05f00b6003c31c802708be000c03780251e2501be31c805300bf016c040805b001e000c2298635004e17ac167800b0002152401e80311e562e947988b5100ba389c058825f00de017a058c45f00162b045e6405b801e000419286391a82003c00b80010006184401381891a964d6c4d987f90ae62e5c0648d431a121354403400f8c6a18e4001800f10423c62007c00f0152004431a80030bd60b3c005800100ba2cec02d8f30801f000c22986350c72000400786111e32153c372400f8c6a18e40138001001e3c642a78549086a2552007c00f0c6a009c22f80030a92005c01a84690ff61f9c207847913923542007c4c50c6a18e40018001001e184478c854f0e3d003e00185eb059e00046998ad3001e34fa055c0030012002c7b58ee329c63d72053c01b011f000c00480a9052200040ee843512550226262800308a617ac167800901d6357c5f3808880ff385c0a188a080b30824713400f886a003a00bc00b002e0002013c003001201fc0138059011e20a474b81410c823b0c42880a5800600240f988211d79023e001800900163a9c31c8e8c80b302a403f801100b1020e000823b086a017400185eb059e0754215849d092e16bc1fb83110d52175c1ff851880b3009c02c40818152004203fc00100060204005807f015a009c02e8435030a17ac167800901063a9c73a8ebd1d8614bc01a949726aa3adc3fd809b185a462a041c001000602043088027105102060138d1c80ff009c00180091d0e009c000800308be01fc308882880ff000402e8435085616d42d781d5092e127459d80030bd60b3c004800b1a36348c69680350c7218d468f8d2f18e220f2007c05d001d009e84480008037024404440178c8a000e00080170102000c1e780008007117c013808f0036000c5bd864e8007005c000801b129e3724013807f0106541404780030002005c79082cf0076023c2a494b710021eac1e880a48077017459d8091007641bc06284d11cb205c406840a5802e38b203fc07f0002005c040c00b111d01fe04780030002005c00d92e500fe00d405380810002009c00b808f014a52dc3fc82091f96396c0a28b9e814f006c000843525ca02ac03f803527be16bc0ea849700ba2cec0538027002e0b3c22a84c50dc652dc62284fc8157005c04786391b05029e00b8f21004e000400b808f0a9252dc40087ab07a218e497282091cc9009e0008017004d023e00b808f1e29029600d8017156e525c20d803502860534441408f9fa60002041c0171a9901fe00b8ed080b710d4007c42b001e10a200dc00b1e5a005e31f8001079e005c02d801b01861db403f405b8c7e0004005889f00aa006e31f8001079e000400d908901064b9402d40838002006c00581ba8037005c0548011002e006c041800b0a9214c40188ec88107000411d81cb00b1006e00b809700160b9a00bc0170036058a03fc00b0002226c4a78dae8047173c993401b80020a64318800125ca353a00bc63f011e005c00d808300021524788802325ca)))) (q (q (ReplayFast.packedGroup 6 0x75e23181d683c3094411141dd801208c20edc5bf07c90756280820a835306a42a041cd85f2076a0e5c4d3274107260e480248093000c0578465009242240e5800b005607342d081911fe219fc3c480f90efa266404c813f02d50736844800b08ca020c13c815b83c609340994049800602bc024856308ca072c0e6804d00562e340b5813f013247dc3bf8781028621dc7f481330e76056c21f81cfa252029a0e6c5ed0015072e90e8006837b1024232808d0bb606f20e4c62118a5071e2ce849128a902be00b803b000602bc844808328021dec7e591470015070602c81598c66051a057c0030376000c0ac803b10d2011c14b820308ca070402680b102660c84218877b0f0a3f2c0578143038e029c1f09128838f130409a8865043907068c3800a82b3056400341bda81a496a0adc6cd133601b20acc01709b2006c0de81bf02b213740414159837e00ac029815902b61cac1bc82a520d506fe844800a837b440426c801b0377004404041b9815a01ea0dbc14702f203c20d7c13302f202020d3c1910cfd027e12a809e834b00b40268217236906860268b15228d066e3df94cc8333020c26e803a80030004103419780020f220cac00106e1064e00084d68323000436b418f80021e2a0a8c00102a1062e0008646830b0004a15418380023aa20bfc001156505f60008fa882f7000455a417780022cca0bac001183105ae0008f1c82d300046b84165800235ba0b1c0011d5d05860008c2082bb00045d4415b80022dfa0acc0011705055e0008c5882ab000469241538002343a0a7c0011849052e0008b5c828f0004669413380023cda097c0011f45049e0008faa824b0004756412180023d8a08fc0011ea904760008f5e822f00045e94115800235aa087c0011f39041e0008fa0820b00047cd4103800235b207fc0011f4d03ee0008eaa81ef000466840f18002331a077c0011f0d03b60008f8281d700047c240e780023e2a072c0011d4503860008bfc81af00045ff40d380023e22068c0011f4903360008cd4819700047cf40c780023d8205bc0011d1d02d60008eb0816300045d640ab8002391a053c0011c5102960008e528137000472a408f8002386a045c0011c9d02260008c80810f000471a408380023c3a040c0011e4d01fe0008f3480f7000479d406f8002370a030c0011e71017e0008cce80bb000466b405b8002323202cc0011971015e0008eea80ab0004779405380023b6a028c0011df1010e0008c9c807b0004737403b80023b2a01bc0011de100d60008d348063000477b402980022e02013c001170900960008d6680470004571401b8002003c7994017800239fa007cff90005002e0008caa800f000479940039a8e00060038001005200cc7b680030012005c0078f40800300048448007002e003c001800900163adc0908ea6800f008c0c48017001e000c0048001000e009421a82c926e235e423f8039003615645518d7f03da4bcc20280ef006a06dc0de401b8002000c004800f000e0b24011801b004a005c2a480391af211fc5a3819906ae221c01a87ab0086165411a81b702ea232c07c8d1710ea359200dc001000e2d1c007800300120652003c017001e008c2a480070006002400580011bda340400d8df9006e11fc9de8de3027a0f341868887006a1eac60f81650349008e007803c802f009c0018031000210d401c88710b5e143401180170012003c11a8595119625b401481f31e8d00c60008435004e21c42d793710006306c04985eb059e131424b91f5163900a600580030012003c7974027802e008c00380030012003c00083cf1b72091421a800b1bda009c2a4864f12aa035c2a7807a804f005c01180012112003c00180090016050475380a50c823b0a011c00f0006002400080230592353a012c00f000e000c004800b00020dd46b44023801e001c00180091ff2340200bc0170006003c00480231e2e11bc0004023801e000c004800100362d1c018401b801e001c0018009000234043088dd8802f003c00380030012002c0008ded168e3d72007c639002e008c00d800f000210d49b8849510e216d42d78057030a00945a3845d000617ac16780090a9200a428086cf0c6a03cc78c881300a238dc01d857121e2009c41a40518812022c98780510ef500ee000800f168e005c01186351e3200942a4801b00661174001864f25e64cec12080c7135100a6000800f168e10d443885b50b5e4dc402b8185000617ac16780090052127424b8813180248a49c480bb01ca523431a8f190a321a9433791cb0db2133c3624029802e006c01980250002003c5a3845d0de9009631c8024804f000411a80030d4a42aa012c023003600040078b47002e117401240238002003c5a390891051006e007800100162d1c31c8f0c801f008c02a801b001e00041e780170066025c22e890b0c9d006e02a800f0046005c22e86390049003e0078022802f000400b82c9002e18e44518000802f117401180170036009c31c80071b79009e00380030002184467e8cfb004e243410c80350d8e3864678401b802e014c01180290036117431c80070a9211a43fd9083000617ac16780011ba624749799351006a362c01d8dae8053001c00b80530a92008c22e80030002184411d8cfb251624343fe802906e61fc40ea80f9092a0182029c0590c72) (ReplayFast.packedGroup 6 0x114429f8ee5014a2df40b5813d240602f4097402d803600b41718080805b003c06980cd02d2032c29f80fd001e00b406880311dca026a018c451001e019c1918030805b03f42289205153604f40168b7d0e163b1a033cb7d01ee05aa00fc12d01fa00ac26d801e809303e405f847907cd00ce810809c8037006c05481e88037006c007803325ca05f2019c01b0066036404040338036003c41f801b001e012401980f9007208ec1b94049a5ca034a019d0c3006608ec21b82031846430c3c09085000e14fc09d801f033e050c0a6807f0a22073a019d2d1006e0614a03401b801602040158c9f000e06a48f48773014e1df49fc401180c2003e0248011001e3fe4003400f801e006c23f853f0066020c04280a68067041c008800f0066184c0548ff905220644003853f1ff24ef422b816b027a270407285588023006c081800300ce029c00d8103015204140018107002200cc08682c3012a001c05886f701e9043613c816b079a04e412492450f061dec3e08fcb05562e7c109814320ee404c02f4105820a000a083c1330c66040a082d461003503969de80bc816704ec1e68249280e1e0c3c087c1210a0aa200dc01b010200448eb800a810b05149a8923b173d006e04091490206020400780110382036400780a904f2184c00d4057826204ec0a9401b852208840ec40118066004400d81048023004402694cd0ee61f9c3be802f08ca03f49558145028602cc23b81a100ae003c04280e5000502167a792450e92090409c85731e1650447b3906f1c6d015e02b810700370044019846504f21884042801a820f00cc02b8105801e39e202bc011009a53343b987e70efa00bc23280fd255605140a180b30342003c019805701cb003c00881a108ee3fe408e4057805e000c922906b0482043444883b704510046008800f0066015c0aa80b701ca10c48f286330249015e007801101fa0414012811f034a015c7fd8198820b45240014103801e020a008c011005601340078033020602dc0728417237e0492081c00f08ca02a407e81a68023003c0198465002202dc13c80858282078a008c00f08ca03f464f867f04f20472007c011010a012407e800f0056119495581450206029a042c0850091040e0158465172902160078c9f000d01de07e853f154101b62a5853f020d0046008800b001e012403b853f010a475c09984370b361d3c23c84990482095ca03816b00da1e02046d461010101de03b8085801e02a40dd407786b6001a008c0110016003c05480770266475c0dd4077801e01242ed80070f32082405340118016003c054801121860202007c00f007b4784001400f80ee00f4019800f024a03bc23b8120801f01dc01e8085001e11dc040400f807a021407e80770006003c12c938301da00bc059847b020a050c0a2906f0115003e026800f006e066c07640858bb601dc01e803308ca023400d80e5081244ec3f28fcb0f9612f42608e09249644a203bc003007a00cc2328103024a03f45be816b024214fc09e8077010a4814052814320de04ba090c00f021d040e0018451007a119402480fd16fa05ac00d853f027a01dc0429205028603dc385808f20de015207bc6cd027a14fc01691e90ee6420c0c6822509d902be012847702a9021690090b480ef04c4169403d807a459c00140498066005a01ec0490066000c03b847f007a002c23f8611171205ac09e803b03c204ca01ec03d00b618440928b890bb605ac36681b680ef000c14c800f00bd01b67f48b108093002c040828d000500ce03b815b08fe040c0428033009206240548097015e13640ac8465211203dc036813f02d6002c89d87e70b52155c090406da2e6454a024c085037e00ac02681890152025c0578045009201dc26c810302b644ec40f87ef027e1de40b5806d1ef20b8407c867282b7056c042c1bf00ee040c00180850c4207aa042c10317ca020203bc085003642240d8800b00ee020a042c0070152062400d8103012e02bc14b820302b202120d8c01b02b70624054809703c9048601581b08207040c04b801b02b642240de81c9028e188409041c9812e006c0ac80f7081202342ed92310fca44ec00541bd8206459c0de40f7818e188407b41bda112040c0ad8133012e006c23f840902b202342ed807f097e48c40de87e52276010a0dbc57924b60944151415b820645240404103831202a402481032112056c0e4801a833318cc07741038332020c8448409031202a40248159036e0044081801b02ca12fc89d85db05ca1f920dbc1b702ad06660c480a90092047c0d7802482b307bc14b815903ce06fc7fd819883df05640f381eba3be020a0acc1e7012e006c0f5908903de18840ac41ef8266079c04b801b03d61024232808d0bb607bc89d87e50f9613040f9803f25524f6404341f383ce025c00d81eb08ca023420485db03de44ec3f287cb098205ac36692a9010e459c129808f04820cd20f7c1e7211201640f78b8902d507be0f38097003611fc84492a922ce0224021813703c107b6319813283d702048a481e680ef00cc13c846500ee078a091c0f90245079e0c480a9009242240f3808103d6188400541eba112000c0f3815b03d609240b594d1000d07ae13c846503c6002a0adc279052e11940ad81c083cf079c054800303d3004404141e7831202a40f2c0490101)) (q (ReplayFast.packedGroup 6 0x6bc001401d88fe00bc98088b30a4e1b34097401b875a065c0408b47001644ec3f58fe928e64e7403f4013800e020c009806103da020c00e93bd0006006c00e8017004e00a429f802d1ced009e9de808d0005006e00e93bd0006007400b80270a7e006c014802c8037011c049806318361f1496e8075003500b60c994070f023fa409d81c7012611e424481d126364d4403f84bd02a234848dc81772395009e29f93bd004e055c01280fd08fe00bc89d87ef10061de424a94cd00960812013c53f02765184078802381fa4acc3c09085187100760418027003a00b48a48022805b05943198168804f00f400ec08302d6060c124809d0f02421400e80270072005c0318249013a1e04842853f1362050c05d8277086a02ca013c05b0a7e211c0a189b0803b00ac04c8781210a007405b853f1061007601580990f0242149f880168027001c009801c8047003404040138026008c9de80028047004c0118027005302c40f84027808a42241c6800b05c204042d4804504ca024c01380b1014e057c08d80c50212522437940278056130409a8885103e1e040738fe90a7a435427386c708f20e5406f8ffd108d008e0419089001621a40c9906b0efe1fa489d80808027004c00ec06103da020a009c0130079006e56281c2802705ac003813f103e21a404040118dc613e2000c011001204cc0099149004e05ac00080130036008c00e80292552001c0198080804f020400e8041004601a40008013003600a401b803f071a4aa4017847f24de44ec013808f0fd61fbc2608fe90ef200b4896805101f2154c38a83f315de0c7c0d986e90d52059c0b68113135900a622a905300624e0c45d86c70bb20904070833500510106009803f00024f6400d92a90046080c020811f022e021c003802f08fe103c26087eb1fd200b478c85530e2a0fcc57786e9022616c46064041a616020a00ec0230036004c0008041255200748818007010205ac019c6cd014e130409b88b2803b004c011801d010100c6048845525a5006e0099149003500760178263076e1fbc3bc912d024629ea00dc013004600c40ee803302d6007400d40338102004c0118031003a0774a82803300aa49bc0634033805e01340348033006e01cc01d4033823a3c6423f86c90cc900c65c4816b1ff2020400fc00708fe44ec3f58fe903a601fa00ecff90025006e2ab88550dfe384400340138066007c000801b02ca01240879089028e00ac95480a5110a1e047f48c1702ea10c444c85b100fa0e1c92a8127017205ac81a80128037000c00f8033006200040548043004600ac21885b1070e4aa400d8007003a42443c08fe9014e3bec03d401d810e014c78c401b8e2a006c82e40138026007497b91fa80a704d4364853d0cc50126019801f00872bdc00040338266000c018801f0862192c213866d0066031c31e818701fd00ce19c864b0cda10c4213807d2922226402584950b620194000908908c60124126803303c609dc0ed403380be010c25f852700665002024c059023a014c25f8527064200ce0eb877a8063007c14b82e2805b1b2484e401f8102008c001801f02661db401d802b009a0114041824d275a43b48218f4f0efe15cc23c80f910ee1fa4a0a905f213609c44c14023837e000200fc003035e000600b80010021003e265809508960e843dd40018012003c0008060803740fc31540018062452400d800100624524972809b003600b429f8023017a006c04d803125ca00b4011803300ae14fc14b8049028a019c31e801f00ba05fc0bd818680cf055c01a804d01fa085c0cf87a900d501260a9824d00cd00ce011801b01364b9401680570a7e4b9400d807700ce05142608003009200ca033c089084a054a011c01b013600c4972802d0a7e02a400780230036026c972802d052e019c13782211199008e1618341069e0714170841309221224036813b0046168c1f1897a80db2374036855880930db4024899280ef0934001406d8a02234446e855f0e521c54473806d11aa0f4c1e382d507261c32036c7290eb606b4471400180da14fc099816b00020f3414b86cd00ee0a5c13840779226246c0ef892280db026c00340678276000a018c09b00364b94033806d006205ac0c783cd00ee022c0778477028d028623f838503c2010a045c53f02d602160408385001501de076808b00be051407e937f0f520672018c01b2a0a00dc0188080806f03b4087805f24de00da036c01b005a14fc057806d08fe0bd423b808880db03c400f80aa80cf006c14b80a925ca026c062808502d60f3403b80cf1fee1104033806d15d101de00d83cd005a02bc03b814701e21b345d84085818a006c14b80a901360d3c05f803f019e41bc7fb80a103f611041c1837f06f6019c86380db00da157c1658937010a06b44b840bf81520b0c062801b052e4b9404d802d0a7e02bc09d88dd0ab21344a4281fb046639640b880bf119a0a9c1268077028d02fe14b837b04de43dc168402d822a043c016805e815f02bc0ab406789a21c5484b85ff00cd02f60b280a5003e051a04dc01b25ca3fe4099800b005a000a042c2d90d2a1482033d03f286a04aa016c24d0849006e0168ff9003500b6016806725ca0042033c007006311dc005402d810600b463c80808037006c001402d805a043c016801b02ca03bc0a380fd009a) (q (ReplayFast.packedGroup 6 0x114c00480b1001e001400182c509460034289849707420ae48e5400b8026020400a800680030004004800b0021000600091010022440401880ad002e4784004800108a600640b08ab90aaa00b200cc009000202c4284807a802f21a401880ad0012038407380e90001004e005801c8023001c04040038006009c00f400d806e4b4a005c84b003d001e00f8003001900160019211003d000e00380a70006007c00293e5002202c40008453004a0a5c101803b0742395c0094003803e00149f28003000200440188097000e00640b584a115fa1e048428821003e00440188b470016005c07e807b0a962bfa00cc01f000a4f9400880b100020a5c101801f08a600941d088ee8023007c00293e50002004437580210371004600f800527ca000422982970406004400c85930c12006c14983090d32053c1598032803724cc22992970991006600881b90009004600f8011000a4f940008297040603a2008c01f000a4f940008453052e080c0588011088a2eac00c8606802300dc00f800527ca0004229844b003e00149f280b100020a5c10180190742004200cc01f000a01fc9f280010dd6075403d4011803e00142ec93e5016201fc0008453000613d429291bf022202040b584090e020064008918f02c5006600f8b470016000c0038e0901fa00ba002c019000a00c403f4005802e006c00f81330006025c00280608037007c00181330186212c0404019803e0a5c1018003026600649f28179185e000401080d30c5e006c0734021803e4f9400ed1010001006600e80170032007a00ec007014d006e2aa93028033000c0968b47001600ac26190bb02920462008c01f00062d1c00580fd1491000e001803f0051001e00f82970406001c4938001003e41d4003c01f00c600d40588019000e0a5c1018b47001600e42ae802100824dc421784310b7a16bc2da85c10102008c3928011003a010c00d80c3298e049c09282d926fa03f419588c6808700dc07a401d806e02c414b820309e60f12008c039000e1c942ae802101620a5c10184a903960044064816b26de007402287470a6602d2020c01f007203cc003855d0162006414b820300820a0c0258049008e127c7e1820f0252010ca7682be808f011c00f404b803e03cc8bd804782de4022020c01f007203cc0588019052e080c02080bb093e45ec0b98fc3008e16d42b8804d00960122026c7bb0031012e333865b000e1bec0219394808f00dc00f80b1052e080c02080bb02e63f0c335865b0032132c4388431008e012427083d50b49012600380390aba13e2023c65b0032001c01c855d01620a5c10185d103560cb415b84f9006e19ac06080438cb60d149564035803e001c14380630b6202eca808ff30c55008e00f829704060bdc14185708033006400f4007803e001c00cd3e50001001e00380430a4a008c0d48081006a00640b58045803e41dc0a180451ff2006a022c01f168e002c061812501fa04e40224019803e00d400381a90102008c2658039052e080c1f8930b0dde006c83b91ad1cb20d04061816f259605d419e801f006e018c7e186a50d520c4413f85b5056e10bc10882e90032038a01ac0b1052e080c007c453001d00be00f813929ca0112011c1a9003e2d1c01c804311520a5c10182870b7e010400380810046011c00580fd009200240b2802f0c2614943948063017654040a184951006120c1ea80351fce1fac3f790850fe61de40d184b900e20c5c0c54049803e45ec16b4023803e001c4548081008e0a5c10182870b7e01040218525099600e45a3800b01fa41dc72c806302865404022917b027205ac8318022808f00240514043803e010c14b8203050e16fc020803900c6540424f917b0cce4cc44b34043803e00dc01084cb000e00e414b82032986006c021814b024a018c0618081089a4b8c27d84f70dde1b6c37384850cde15ac25d91ee8087007c01c80070042132ca61801d00362d1c00580fd0a6606a483b91ad0102050c1dc80450272010c0b540459b12067a021c3f10dde1d8200ec01f003a04ba003c01f02be0fec7ff80070aaa06d2010d30b0041010600f82fb060e05bc306403fa7ca007a01ec847003d00e6690801e806f024c00f403385b240c435e402d8dd600b2018d39d003d00b61138241266e13ec3bf84450fd2254c30340299ff20002013c0630409009604992d28027096c04984530bc6167c53c40018002004a011c6ef29162d8c0c0401f800201ba00ec0fb000a034200ac0010012004e0378007800e004c00a81cd108e306c031829704062e2401f816b003a452406290f107b22f548b38492803b0074423814323be2d1c8a4813d0a7e0214077880d0149007600b8b8902d6018c8ef829704062d1c5e89149254230bc8b393030a4a002c00e8137014a007c055401d832a00740508080803b0074077401b82aa0a740b240158026000c00d80150a7e04ec0114015802a005a00dcb470015005600a801b004a0a5c1018c2f108e037406a4025875a065c9ce800302d62d1c005802b032a211c0a1807f00c211842938025060a0292012c1330bb6441404f401b90d20056013801b07de00940af92a9002a06d2012c01b07de0a5c101802901ae00940558135009e034c12f80790216155c075885525fe039a014c3ef08fe000c05382f50a4a149c94f807e804f) (ReplayFast.packedGroup 0 0xae8001007a004c04080070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33723 : (runProg 6 (evenMask 217) (s33723,get4 s33723 0) p33723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h74 h78 h85 h99 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s33723 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R Z5185 u78 78),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,Z6546,Z1655,Z1655⟩,⟨Z2788,Z7170,Z2788,Z2788⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4046 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1181,Z5809,Z1181,Z1181⟩,⟨(R u44 Z2129 44),(R Z6771 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2973 121),(R (R Z7417 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4784 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1384 91),Z6122,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z6899,Z2382,Z2382⟩,⟨Z3209,Z7558,Z3209,Z3209⟩⟩,⟨⟨Z773,(R (R Z4903 u8 8) u72 72),Z773,Z773⟩,⟨Z1533,(R Z6370 u104 104),Z1533,Z1533⟩,⟨(R Z2565 u52 52),Z7030,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3376,Z7730,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5338,Z1018,Z1018⟩,⟨(R u99 Z1799 99),(R Z6626 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2845,Z7318,Z2845,Z2845⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4258,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u56 Z1210 56),Z5954,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2224 44),Z6803,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3052,Z7442,Z3052,Z3052⟩⟩,⟨⟨Z656,(R (R Z4810 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1421 91),(R (R Z6244 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2433 u103 103),Z6935,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3259,(R (R Z7585 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨(R Z801 u8 8),(R Z5086 u78 78),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),(R (R Z6407 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,(R Z7074 u104 104),Z2586,Z2586⟩,⟨Z3465,(R Z7807 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5476,Z1095,Z1095⟩,⟨(R u101 Z1892 101),Z6702,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2879 56),Z7347,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z429 u10 10),Z4722,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1254,Z6020,Z1254,Z1254⟩,⟨(R u37 Z2285 37),Z6833,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3149 121),Z7487,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4843 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1483,Z6283,Z1483,Z1483⟩,⟨Z2449,(R (R Z6959 u21 21) u85 85),Z2449,Z2449⟩,⟨(R u56 Z3279 56),(R (R Z7621 u21 21) u85 85),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u65 Z872 65),(R Z5108 u78 78),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1603,(R (R Z6440 u21 21) u85 85),Z1603,Z1603⟩,⟨(R u116 Z2681 116),(R (R Z7097 u21 21) u85 85),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3550,Z7852,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3974 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,(R Z5670 u36 36),Z1137,Z1137⟩,⟨(R u37 Z1972 37),Z6729,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2936 121),Z7389,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z509 74),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u74 Z1350 74),(R Z6070 u104 104),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2345,Z6875,Z2345,Z2345⟩,⟨Z3193,Z7509,Z3193,Z3193⟩⟩,⟨⟨Z753,(R (R Z4869 u8 8) u72 72),Z753,Z753⟩,⟨Z1509,Z6328,Z1509,Z1509⟩,⟨(R u57 Z2490 57),Z6981,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3314 u120 120),(R Z7662 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z921,(R (R Z5150 u36 36) u78 78),Z921,Z921⟩,⟨Z1636,Z6483,Z1636,Z1636⟩,⟨(R u101 Z2732 101),Z7125,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3742,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),Z5199,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6562,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2801 u120 120),(R (R Z7294 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4150 u36 36) u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1193,Z5820,Z1193,Z1193⟩,⟨(R u74 Z2152 74),(R (R Z6780 u21 21) u85 85),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2978 121),(R (R Z7422 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4792 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1389 91),Z6146,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,(R (R Z6919 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3233,Z7566,Z3233,Z3233⟩⟩,⟨⟨Z777,Z5029,Z777,Z777⟩,⟨Z1541,Z6379,Z1541,Z1541⟩,⟨(R u116 Z2571 116),(R (R Z7055 u21 21) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3384,(R Z7746 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨(R u116 Z1025 116),Z5385,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6656,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R (R Z7324 u21 21) u85 85) u104 104),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4362,Z300,Z300⟩,⟨(R u56 Z1219 56),(R (R Z5977 u21 21) u85 85),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2230 44),(R (R Z6808 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u116 Z3096 116),(R Z7462 u104 104),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4815 u8 8) u72 72),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1425 91),Z6252,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2437,Z6941,Z2437,Z2437⟩,⟨Z3264,(R (R Z7591 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z810,(R Z5090 u78 78),Z810,Z810⟩,⟨(R u27 Z1571 27),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2616 u52 52),Z7080,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3472,(R Z7815 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1109,Z5481,Z1109,Z1109⟩,⟨(R u101 Z1903 101),Z6710,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2915 57),Z7359,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6026,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2310 101),Z6843,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,(R (R Z7491 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z728,(R (R (R Z4849 u8 8) u36 36) u72 72),Z728,Z728⟩,⟨Z1496,Z6294,Z1496,Z1496⟩,⟨(R u44 Z2453 44),(R (R Z6965 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3291,(R (R Z7630 u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨Z890,(R Z5115 u78 78),Z890,Z890⟩,⟨Z1615,(R (R Z6445 u21 21) u85 85),Z1615,Z1615⟩,⟨(R u116 Z2688 116),(R (R Z7104 u21 21) u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3572⟩⟩,⟨⟨⟨Z141,(R (R Z3983 u8 8) u72 72),Z141,Z141⟩,⟨Z1141,Z5705,Z1141,Z1141⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6735 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2941 121),Z7397,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4768 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1355,Z6082,Z1355,Z1355⟩,⟨(R Z2353 u38 38),Z6882,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3197,Z7519,Z3197,Z3197⟩⟩,⟨⟨Z758,(R (R Z4875 u8 8) u72 72),Z758,Z758⟩,⟨Z1513,Z6340,Z1513,Z1513⟩,⟨(R u121 Z2523 121),Z6999,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3319,Z7675,Z3319,Z3319⟩⟩,⟨⟨Z930,(R Z5162 u78 78),Z930,Z930⟩,⟨Z1643,Z6490,Z1643,Z1643⟩,⟨(R Z2748 u85 85),Z7132,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z5233,Z985,Z985⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6606 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2805 u120 120),Z7301,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4182 u78 78),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1197 u85 85),Z5866,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u74 Z2163 74),Z6788,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2982 121),Z7428,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z618,(R (R Z4801 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1393 91),Z6160,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2414,Z6926,Z2414,Z2414⟩,⟨Z3240,(R (R Z7572 u21 21) u85 85),Z3240,Z3240⟩⟩,⟨⟨Z784,(R Z5065 u78 78),Z784,Z784⟩,⟨(R Z1550 u78 78),Z6394,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u116 Z2578 116),Z7065,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3401,Z7758,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,Z5417,Z1029,Z1029⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6666,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u56 Z2862 56),Z7332,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4515 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1232,Z5990,Z1232,Z1232⟩,⟨(R u44 Z2239 44),(R (R Z6815 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3118 57),(R Z7467 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z675,(R (R Z4826 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1430 91),(R Z6262 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2441 44),(R (R Z6946 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u56 Z3269 56),(R (R Z7596 u21 21) u85 85),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z5095 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u91 Z1585 91),(R (R Z6426 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 (R u99 Z2626 99) 116),Z7085,(R u116 (R u99 Z2626 99) 116),(R u116 (R u99 Z2626 99) 116)⟩,⟨Z3495,Z7835,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,Z5508,Z1113,Z1113⟩,⟨(R u101 Z1938 101),Z6717,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2927 57),(R Z7372 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u74 Z489 74),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6044,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6858 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3180,(R (R Z7498 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z737,(R (R Z4858 u8 8) u72 72),Z737,Z737⟩,⟨Z1501,Z6301,Z1501,Z1501⟩,⟨Z2465,(R (R Z6970 u21 21) u85 85),Z2465,Z2465⟩,⟨Z3297,Z7638,Z3297,Z3297⟩⟩,⟨⟨Z904,(R (R Z5128 u36 36) u78 78),Z904,Z904⟩,⟨Z1622,(R Z6462 u104 104),Z1622,Z1622⟩,⟨(R (R u116 Z2695 116) u120 120),Z7108,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4006 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),Z5737,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2102 121),Z6742,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,Z7405,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4772 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1369 27),Z6095,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2367,Z6887,Z2367,Z2367⟩,⟨Z3201,(R Z7540 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z763,(R (R Z4886 u8 8) u72 72),Z763,Z763⟩,⟨Z1521,(R (R Z6349 u21 21) u85 85),Z1521,Z1521⟩,⟨(R Z2537 u97 97),(R Z7014 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3351,Z7680,Z3351,Z3351⟩⟩,⟨⟨Z934,(R Z5171 u78 78),Z934,Z934⟩,⟨Z1647,Z6512,Z1647,Z1647⟩,⟨(R u56 Z2757 56),(R Z7146 u104 104),(R u56 Z2757 56),(R u56 Z2757 56)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z5305,Z1003,Z1003⟩,⟨(R Z1760 u97 97),(R Z6620 u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u56 Z2811 56),Z7309,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4242,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1202,Z5894,Z1202,Z1202⟩,⟨Z2209,(R (R Z6793 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7434,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z640,(R (R Z4805 u8 8) u72 72),Z640,Z640⟩,⟨(R u27 Z1400 27),Z6233,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,Z6931,Z2427,Z2427⟩,⟨Z3247,(R (R Z7577 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨Z793,(R Z5073 u78 78),Z793,Z793⟩,⟨(R u27 Z1554 27),(R (R Z6402 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2582 116),(R (R Z7069 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3446,Z7768,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3854,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 Z1033 116),Z5443,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1879 37),Z6680,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2869 56),Z7338,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4587 u36 36),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6010,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6821 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3138 121),Z7478,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z685,(R (R Z4836 u8 8) u72 72),Z685,Z685⟩,⟨(R Z1469 u21 21),Z6272,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2445,Z6954,Z2445,Z2445⟩,⟨(R u56 Z3275 56),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5100 u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u91 Z1592 91),(R (R Z6432 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u99 Z2639 99),Z7093,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3512,Z7842,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1133,Z5586,Z1133,Z1133⟩,⟨(R Z1957 u104 104),(R Z6723 u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2932 121),Z7383,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z501 74),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1330 u10 10),Z6054,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2329,Z6869,Z2329,Z2329⟩,⟨Z3186,Z7502,Z3186,Z3186⟩⟩,⟨⟨Z747,(R (R (R Z4863 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨Z1505,(R Z6317 u104 104),Z1505,Z1505⟩,⟨(R (R Z2483 u104 104) u108 108),Z6976,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3306,Z7647,Z3306,Z3306⟩⟩,⟨⟨Z911,(R Z5135 u78 78),Z911,Z911⟩,⟨Z1630,Z6473,Z1630,Z1630⟩,⟨Z2700,Z7116,Z2700,Z2700⟩,Z3602⟩⟩,⟨⟨⟨Z181,(R (R Z4022 u8 8) u72 72),Z181,Z181⟩,⟨Z1158,Z5789,Z1158,Z1158⟩,⟨Z2117,Z6764,Z2117,Z2117⟩,⟨(R u57 Z2951 57),(R (R Z7411 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z565,(R (R Z4778 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1380 91),(R (R Z6117 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2378 u78 78),(R Z6893 u104 104),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3205,(R Z7545 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z768,(R (R Z4892 u8 8) u72 72),Z768,Z768⟩,⟨Z1527,Z6354,Z1527,Z1527⟩,⟨Z2560,Z7025,Z2560,Z2560⟩,⟨Z3359,Z7718,Z3359,Z3359⟩⟩,⟨⟨(R u27 Z941 27),(R Z5180 u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,Z6526,Z1651,Z1651⟩,⟨(R u56 Z2768 56),Z7161,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z970 91),(R Z5190 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1656,Z6548,Z1656,Z1656⟩,⟨Z2796,Z7171,Z2796,Z2796⟩⟩,⟨⟨(R Z190 u72 72),(R Z4126 u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1182,Z5814,Z1182,Z1182⟩,⟨(R u44 Z2131 44),Z6773,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2975 121),(R (R Z7418 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4785 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1385 91),Z6124,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,Z6900,Z2388,Z2388⟩,⟨Z3210,Z7559,Z3210,Z3210⟩⟩,⟨⟨Z774,Z5021,Z774,Z774⟩,⟨Z1535,(R Z6371 u104 104),Z1535,Z1535⟩,⟨(R Z2567 u52 52),Z7034,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3378,(R Z7742 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1019 116),Z5354,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u99 Z1801 99),(R Z6627 u104 104),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2850,(R (R Z7320 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4314,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1212,Z5958,Z1212,Z1212⟩,⟨(R u44 Z2226 44),Z6805,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z3074 u52 52),(R Z7445 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4811 u8 8) u72 72),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1422 91),Z6245,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2434 u103 103),Z6936,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3260,(R (R Z7586 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R Z802 u8 8),(R Z5087 u78 78),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1565 27),(R (R Z6410 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2587,Z7076,Z2587,Z2587⟩,⟨Z3469,(R Z7809 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,Z5478,Z1106,Z1106⟩,⟨(R u101 Z1893 101),Z6704,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 (R Z2880 u52 52) 56),Z7350,(R u56 (R Z2880 u52 52) 56),(R u56 (R Z2880 u52 52) 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4726,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6021,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2291 37),Z6836,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3150 121),Z7488,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,(R (R Z4846 u8 8) u72 72),Z724,Z724⟩,⟨Z1489,Z6285,Z1489,Z1489⟩,⟨Z2450,(R (R Z6960 u21 21) u85 85),Z2450,Z2450⟩,⟨(R u56 Z3281 56),(R (R Z7622 u21 21) u85 85),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z878 u85 85),(R Z5109 u78 78),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,(R (R Z6441 u21 21) u85 85),Z1606,Z1606⟩,⟨(R u116 Z2682 116),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1138,Z5677,Z1138,Z1138⟩,⟨(R u37 Z1973 37),Z6730,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2937 121),Z7390,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R (R Z4765 u8 8) u72 72) u78 78),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1351,(R Z6072 u104 104),Z1351,Z1351⟩,⟨Z2348,Z6876,Z2348,Z2348⟩,⟨Z3194,Z7510,Z3194,Z3194⟩⟩,⟨⟨Z754,(R (R Z4870 u8 8) u72 72),Z754,Z754⟩,⟨Z1510,Z6337,Z1510,Z1510⟩,⟨(R u57 Z2497 57),Z6986,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R Z3315 u120 120),(R Z7664 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z924,(R (R Z5151 u36 36) u78 78),Z924,Z924⟩,⟨Z1640,Z6484,Z1640,Z1640⟩,⟨(R u101 Z2734 101),Z7126,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3743,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),Z5214,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,Z6564,Z1712,Z1712⟩,⟨(R Z2802 u120 120),Z7296,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4154 u78 78),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1194,Z5837,Z1194,Z1194⟩,⟨Z2160,Z6782,Z2160,Z2160⟩,⟨(R u121 Z2979 121),Z7423,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4796 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1390 91),Z6150,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,Z6920,Z2403,Z2403⟩,⟨Z3234,(R (R Z7567 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z778,Z5033,Z778,Z778⟩,⟨Z1544,Z6382,Z1544,Z1544⟩,⟨Z2573,Z7056,Z2573,Z2573⟩,⟨Z3385,(R Z7747 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,Z5388,Z1026,Z1026⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6662,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7326 u21 21) u85 85),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z318,Z4470,Z318,Z318⟩,⟨(R Z1222 u8 8),(R (R Z5978 u21 21) u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2233 44),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3101 u108 108),(R Z7463 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z670,(R (R (R Z4816 u8 8) u36 36) u72 72),Z670,Z670⟩,⟨(R u91 Z1426 91),Z6254,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,Z6943,Z2438,Z2438⟩,⟨Z3265,(R (R Z7592 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨Z813,(R Z5091 u78 78),Z813,Z813⟩,⟨(R u27 Z1572 27),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2619 u35 35) u52 52),Z7081,(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,⟨Z3475,(R Z7816 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z1110,Z5487,Z1110,Z1110⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z6713,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R u57 Z2916 57),Z7360,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6030,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),Z6846,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3174,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3174,Z3174⟩⟩,⟨⟨Z729,(R (R Z4852 u8 8) u72 72),Z729,Z729⟩,⟨(R Z1498 u85 85),(R (R Z6297 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2454 44),(R (R Z6966 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3293,(R (R Z7631 u21 21) u85 85),Z3293,Z3293⟩⟩,⟨⟨Z896,(R Z5116 u78 78),Z896,Z896⟩,⟨Z1618,(R (R Z6446 u21 21) u85 85),Z1618,Z1618⟩,⟨(R u116 Z2689 116),(R (R Z7105 u21 21) u85 85),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3574⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3986 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1142 u85 85),Z5707,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u57 Z2074 57),Z6736,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2942 121),(R (R Z7398 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4769 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1362 27),Z6084,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2354 u38 38),Z6883,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3198,(R Z7523 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z759,(R (R Z4876 u8 8) u72 72),Z759,Z759⟩,⟨Z1514,Z6343,Z1514,Z1514⟩,⟨(R u121 Z2525 121),(R Z7010 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3321,Z7676,Z3321,Z3321⟩⟩,⟨⟨Z931,(R Z5163 u78 78),Z931,Z931⟩,⟨Z1644,Z6496,Z1644,Z1644⟩,⟨Z2753,Z7134,Z2753,Z2753⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5282,Z989,Z989⟩,⟨(R Z1737 u38 38),(R Z6609 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2806,Z7304,Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4198,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1198 u85 85),Z5868,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2164 u108 108),Z6790,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7429,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z619,(R (R Z4802 u8 8) u72 72),Z619,Z619⟩,⟨(R u27 Z1397 27),Z6162,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2415,Z6927,Z2415,Z2415⟩,⟨Z3241,(R (R Z7573 u21 21) u85 85),Z3241,Z3241⟩⟩,⟨⟨Z787,(R Z5066 u78 78),Z787,Z787⟩,⟨(R Z1551 u78 78),Z6395,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u116 Z2579 116),Z7066,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3403,Z7761,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1030 116),Z5431,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u99 Z1848 99),Z6669,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2863 56),Z7333,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z324 u8 8),Z4542,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1238,(R Z5998 u104 104),Z1238,Z1238⟩,⟨(R u44 Z2242 44),(R (R Z6816 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3132 121),Z7474,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z679,(R (R Z4827 u8 8) u72 72),Z679,Z679⟩,⟨Z1446,(R Z6264 u104 104),Z1446,Z1446⟩,⟨(R u44 Z2442 44),Z6947,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3271,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3271,Z3271⟩⟩,⟨⟨(R Z826 u78 78),(R Z5096 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1586 91),(R (R Z6428 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2627 116),(R Z7087 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3508,Z7836,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5530,Z1114,Z1114⟩,⟨(R u101 Z1939 101),(R (R Z6718 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2929 57),(R Z7374 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z495 74),(R (R (R Z4756 u8 8) u72 72) u78 78),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1307,Z6048,Z1307,Z1307⟩,⟨(R u101 Z2320 101),(R Z6860 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3181,(R (R Z7499 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z739,(R (R (R Z4859 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨Z1502,Z6304,Z1502,Z1502⟩,⟨Z2471,Z6971,Z2471,Z2471⟩,⟨Z3300,Z7640,Z3300,Z3300⟩⟩,⟨⟨Z906,(R Z5129 u78 78),Z906,Z906⟩,⟨Z1623,(R Z6464 u104 104),Z1623,Z1623⟩,⟨(R (R u116 Z2696 116) u120 120),Z7112,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4011 u8 8) u36 36) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1146 u85 85),Z5750,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2106 121),Z6743,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),Z7408,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4775 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z6096,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2372,(R (R Z6888 u21 21) u85 85),Z2372,Z2372⟩,⟨Z3202,(R Z7541 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z764,(R (R Z4887 u8 8) u72 72),Z764,Z764⟩,⟨Z1522,(R (R Z6350 u21 21) u85 85),Z1522,Z1522⟩,⟨Z2541,(R Z7015 u104 104),Z2541,Z2541⟩,⟨Z3352,Z7685,Z3352,Z3352⟩⟩,⟨⟨Z935,(R Z5175 u78 78),Z935,Z935⟩,⟨Z1648,Z6521,Z1648,Z1648⟩,⟨Z2758,(R Z7150 u104 104),Z2758,Z2758⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3757,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1011 u52 52),Z5312,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1761 u97 97),(R Z6621 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u56 Z2813 56),(R Z7312 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4246,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u56 Z1205 56),(R (R Z5902 u21 21) u85 85),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u99 Z2211 99),Z6794,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7438,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z642,(R (R Z4806 u8 8) u72 72),Z642,Z642⟩,⟨(R u27 Z1401 27),Z6238,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2429 u103 103),Z6932,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3251,(R (R Z7578 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z796,(R Z5076 u78 78),Z796,Z796⟩,⟨(R u27 Z1558 27),(R (R Z6404 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2583 116),Z7070,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3451,(R Z7803 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1034 116),Z5445,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1885 37),Z6681,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2873 56),Z7340,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4594,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6017,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6823,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3142 121),Z7480,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z686,(R (R Z4838 u8 8) u72 72),Z686,Z686⟩,⟨Z1470,Z6273,Z1470,Z1470⟩,⟨(R u44 Z2446 44),Z6956,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3276,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3276,Z3276⟩⟩,⟨⟨Z830,(R Z5101 u78 78),Z830,Z830⟩,⟨(R u91 Z1596 91),(R (R Z6437 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2675 116),Z7094,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3536,Z7846,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,Z5587,Z1134,Z1134⟩,⟨(R u37 Z1960 37),Z6725,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2933 121),Z7385,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R (R (R Z4760 u8 8) u72 72) u78 78),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨Z1344,Z6056,Z1344,Z1344⟩,⟨Z2330,Z6871,Z2330,Z2330⟩,⟨Z3187,(R Z7504 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z749,(R (R (R Z4865 u8 8) u36 36) u72 72),Z749,Z749⟩,⟨Z1506,(R Z6319 u104 104),Z1506,Z1506⟩,⟨(R Z2485 u104 104),Z6977,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3309,Z7649,Z3309,Z3309⟩⟩,⟨⟨Z914,(R Z5136 u78 78),Z914,Z914⟩,⟨Z1631,Z6474,Z1631,Z1631⟩,⟨(R u37 Z2703 37),Z7118,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3603⟩⟩,⟨⟨⟨Z182,(R (R Z4030 u8 8) u72 72),Z182,Z182⟩,⟨Z1167,Z5793,Z1167,Z1167⟩,⟨(R u44 Z2119 44),Z6765,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2952 57),(R (R Z7412 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4781 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1381 91),(R (R Z6118 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2379 u78 78),Z6895,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3206,Z7554,Z3206,Z3206⟩⟩,⟨⟨Z770,(R (R Z4896 u8 8) u72 72),Z770,Z770⟩,⟨Z1528,Z6358,Z1528,Z1528⟩,⟨Z2561,Z7026,Z2561,Z2561⟩,⟨Z3372,Z7720,Z3372,Z3372⟩⟩,⟨⟨(R u27 Z945 27),(R Z5181 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,Z6528,Z1652,Z1652⟩,⟨Z2771,Z7164,Z2771,Z2771⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3727,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),(R Z5191 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1657,Z6550,Z1657,Z1657⟩,⟨Z2799,Z7172,Z2799,Z2799⟩⟩,⟨⟨Z191,(R Z4130 u78 78),Z191,Z191⟩,⟨Z1183,Z5815,Z1183,Z1183⟩,⟨Z2148,Z6776,Z2148,Z2148⟩,⟨(R u121 Z2976 121),(R (R Z7420 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z596,(R (R Z4787 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1387 91),Z6128,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,Z6917,Z2389,Z2389⟩,⟨Z3211,Z7564,Z3211,Z3211⟩⟩,⟨⟨Z775,Z5022,Z775,Z775⟩,⟨Z1537,(R Z6372 u104 104),Z1537,Z1537⟩,⟨(R u116 Z2568 116),Z7035,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3380,(R Z7743 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,Z5361,Z1021,Z1021⟩,⟨(R u99 Z1811 99),(R Z6628 u104 104),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7321 u21 21) u85 85),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4322,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u56 Z1214 56),Z5960,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2227 44),(R (R Z6806 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u116 Z3089 116),Z7450,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R Z666 u78 78),(R (R Z4812 u8 8) u72 72),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1423 91),Z6248,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,(R Z6938 u104 104),Z2435,Z2435⟩,⟨Z3262,(R (R Z7587 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R Z803 u8 8),(R Z5088 u78 78),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1566 27),(R (R Z6412 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2592,Z7077,Z2592,Z2592⟩,⟨Z3470,(R Z7810 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3866,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1107,Z5479,Z1107,Z1107⟩,⟨(R u101 Z1901 101),Z6706,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 (R Z2881 u52 52) 56),Z7351,(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4730,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6022,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),Z6837,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,(R (R Z7489 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z726,(R (R Z4847 u8 8) u72 72),Z726,Z726⟩,⟨(R Z1494 u85 85),Z6286,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2451,(R (R Z6961 u21 21) u85 85),Z2451,Z2451⟩,⟨(R u56 Z3282 56),(R (R Z7624 u21 21) u85 85),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z883,(R Z5112 u78 78),Z883,Z883⟩,⟨Z1609,(R (R Z6442 u21 21) u85 85),Z1609,Z1609⟩,⟨(R u116 Z2683 116),(R (R Z7101 u21 21) u85 85),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R (R Z3979 u8 8) u72 72) u78 78),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1139,Z5678,Z1139,Z1139⟩,⟨(R u37 Z1974 37),Z6733,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2939 121),Z7395,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R (R (R Z4766 u8 8) u72 72) u78 78),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R u74 Z1352 74),Z6078,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2350 u38 38),Z6877,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3195,Z7511,Z3195,Z3195⟩⟩,⟨⟨Z755,(R (R Z4871 u8 8) u72 72),Z755,Z755⟩,⟨Z1511,Z6338,Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z6990,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3316 u120 120),(R Z7665 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z927,(R (R Z5155 u36 36) u78 78),Z927,Z927⟩,⟨Z1641,Z6486,Z1641,Z1641⟩,⟨(R u101 Z2738 101),(R Z7129 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z5215,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6566,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2803 u120 120),Z7297,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4162 u78 78),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1195 u85 85),Z5851,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u74 Z2161 74),(R Z6785 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2980 121),Z7424,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z608,(R (R Z4797 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1391 91),Z6152,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,Z6921,Z2404,Z2404⟩,⟨Z3236,(R (R Z7568 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z780,Z5039,Z780,Z780⟩,⟨(R Z1547 u78 78),Z6389,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2574,Z7057,Z2574,Z2574⟩,⟨Z3386,Z7754,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z5389,Z1027,Z1027⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6664,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2858 u103 103),(R (R Z7329 u21 21) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z321 u8 8),Z4502,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1228,Z5982,Z1228,Z1228⟩,⟨(R u44 Z2235 44),(R (R Z6812 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z3106 57),(R Z7465 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z673,(R (R Z4819 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1427 91),Z6256,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2439,Z6944,Z2439,Z2439⟩,⟨(R u56 Z3266 56),(R (R Z7594 u21 21) u85 85),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z822,(R (R Z5092 u36 36) u78 78),Z822,Z822⟩,⟨(R u91 Z1580 91),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2621 116),(R (R Z7082 u21 21) u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3489,(R Z7817 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,Z5492,Z1111,Z1111⟩,⟨(R u101 Z1936 101),Z6715,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2918 57),Z7361,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6038,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),Z6847,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,(R (R Z7495 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z733,(R (R Z4856 u8 8) u72 72),Z733,Z733⟩,⟨(R Z1499 u85 85),(R (R Z6298 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2455,(R (R Z6968 u21 21) u85 85),Z2455,Z2455⟩,⟨Z3294,(R (R Z7632 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨Z898,(R (R Z5117 u36 36) u78 78),Z898,Z898⟩,⟨Z1620,Z6452,Z1620,Z1620⟩,⟨(R u116 Z2693 116),(R (R Z7106 u21 21) u85 85),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z3990 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),Z5735,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2093 121),Z6737,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),Z7399,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4770 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1367 27),Z6092,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2355 u38 38),Z6885,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3199,Z7528,Z3199,Z3199⟩⟩,⟨⟨Z760,(R (R Z4882 u8 8) u72 72),Z760,Z760⟩,⟨Z1517,Z6344,Z1517,Z1517⟩,⟨(R u121 Z2529 121),(R Z7011 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3322,Z7677,Z3322,Z3322⟩⟩,⟨⟨Z932,(R Z5165 u78 78),Z932,Z932⟩,⟨Z1645,Z6509,Z1645,Z1645⟩,⟨(R u56 Z2754 56),Z7135,(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z5283,Z992,Z992⟩,⟨Z1752,(R Z6610 u104 104),Z1752,Z1752⟩,⟨(R u56 Z2808 56),(R (R Z7307 u21 21) u85 85),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4206,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1200 u85 85),Z5872,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2170,Z6791,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7431,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,(R (R (R Z4803 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨(R u27 Z1398 27),Z6166,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,Z6929,Z2418,Z2418⟩,⟨Z3245,(R (R Z7575 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z789,(R Z5067 u78 78),Z789,Z789⟩,⟨(R Z1552 u78 78),Z6398,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u116 Z2580 116),Z7067,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3441,Z7762,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1031 116),Z5432,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6670,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u56 Z2867 56),(R Z7335 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z343,Z4546,Z343,Z343⟩,⟨(R Z1248 u72 72),(R Z6000 u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6817 u21 21) u85 85),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3136 121),Z7476,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z680,(R (R (R Z4828 u8 8) u36 36) u72 72),Z680,Z680⟩,⟨Z1447,Z6269,Z1447,Z1447⟩,⟨Z2443,(R Z6951 u104 104),Z2443,Z2443⟩,⟨(R u56 Z3272 56),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5097 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u91 Z1590 91),(R (R Z6429 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 (R u99 Z2630 99) 116),Z7090,(R u116 (R u99 Z2630 99) 116),(R u116 (R u99 Z2630 99) 116)⟩,⟨Z3509,Z7840,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,Z5556,Z1115,Z1115⟩,⟨(R u101 Z1940 101),Z6719,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2930 121),(R Z7375 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z499 74),(R (R (R Z4757 u8 8) u72 72) u78 78),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1328 u10 10),(R (R Z6050 u21 21) u85 85),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u101 Z2322 101),(R Z6861 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3182,(R (R Z7500 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z742,(R (R (R Z4861 u8 8) u36 36) u72 72),Z742,Z742⟩,⟨Z1503,Z6305,Z1503,Z1503⟩,⟨Z2477,Z6972,Z2477,Z2477⟩,⟨Z3302,(R Z7644 u104 104),Z3302,Z3302⟩⟩,⟨⟨Z908,(R Z5131 u78 78),Z908,Z908⟩,⟨Z1626,Z6469,Z1626,Z1626⟩,⟨(R (R u116 Z2698 116) u120 120),Z7113,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩,Z3591⟩⟩,⟨⟨⟨Z175,(R (R Z4014 u8 8) u72 72),Z175,Z175⟩,⟨Z1147,Z5751,Z1147,Z1147⟩,⟨(R u121 Z2109 121),Z6745,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z7409,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4776 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z6098,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,Z6889,Z2376,Z2376⟩,⟨Z3203,(R Z7543 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z765,(R (R Z4888 u8 8) u72 72),Z765,Z765⟩,⟨Z1525,(R (R Z6351 u21 21) u85 85),Z1525,Z1525⟩,⟨Z2547,Z7022,Z2547,Z2547⟩,⟨Z3353,Z7691,Z3353,Z3353⟩⟩,⟨⟨Z936,(R Z5176 u78 78),Z936,Z936⟩,⟨Z1649,Z6522,Z1649,Z1649⟩,⟨(R u56 Z2764 56),(R Z7151 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1014 u52 52),Z5318,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1762 u97 97),(R Z6624 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u56 Z2815 56),Z7314,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4250,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1206,(R Z5922 u104 104),Z1206,Z1206⟩,⟨(R u99 Z2214 99),(R Z6798 u104 104),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7439,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z643,(R (R Z4807 u8 8) u72 72),Z643,Z643⟩,⟨(R u27 Z1402 27),(R (R Z6241 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2430 u103 103),(R (R Z6933 u21 21) u85 85),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3257,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z5078 u36 36) u78 78),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1559 27),(R (R Z6405 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,Z7071,Z2584,Z2584⟩,⟨Z3458,(R Z7805 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1035 116),Z5452,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6682,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2874 56),Z7341,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4614,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6018,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2276,Z6826,Z2276,Z2276⟩,⟨(R u121 Z3143 121),Z7481,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z687,(R (R Z4840 u8 8) u72 72),Z687,Z687⟩,⟨(R Z1473 u21 21),Z6281,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u44 Z2447 44),Z6957,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3277,(R (R Z7618 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨(R u65 Z859 65),(R Z5103 u78 78),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),(R (R Z6438 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2676 116),(R (R Z7095 u21 21) u85 85),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3539,Z7847,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3884,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1135,(R Z5610 u36 36),Z1135,Z1135⟩,⟨(R u37 Z1961 37),Z6726,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),Z7386,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R (R (R Z4761 u8 8) u72 72) u78 78),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨(R u74 Z1345 74),Z6060,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2341,Z6872,Z2341,Z2341⟩,⟨Z3188,Z7506,Z3188,Z3188⟩⟩,⟨⟨Z751,(R (R (R Z4866 u8 8) u36 36) u72 72),Z751,Z751⟩,⟨Z1507,(R Z6320 u104 104),Z1507,Z1507⟩,⟨(R (R Z2486 u104 104) u108 108),Z6979,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R Z3311 u120 120),Z7650,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z918,(R Z5137 u78 78),Z918,Z918⟩,⟨Z1632,Z6476,Z1632,Z1632⟩,⟨(R u37 Z2708 37),Z7122,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3613⟩⟩,⟨⟨⟨Z187,(R (R Z4038 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1170 u21 21),Z5799,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2122,(R (R Z6766 u21 21) u85 85),Z2122,Z2122⟩,⟨(R u57 Z2954 57),(R (R Z7413 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4782 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),(R (R Z6119 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2380 u78 78),Z6896,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3207,Z7555,Z3207,Z3207⟩⟩,⟨⟨Z771,(R (R Z4901 u8 8) u72 72),Z771,Z771⟩,⟨Z1530,Z6359,Z1530,Z1530⟩,⟨(R Z2563 u52 52),Z7028,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3373,Z7721,Z3373,Z3373⟩⟩,⟨⟨(R u27 Z954 27),(R Z5182 u78 78),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,(R Z6538 u104 104),Z1653,Z1653⟩,⟨(R Z2778 u38 38),Z7165,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),(R Z5192 u78 78),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1658,Z6560,Z1658,Z1658⟩,⟨(R Z2800 u120 120),Z7293,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4142 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1184,Z5816,Z1184,Z1184⟩,⟨(R u74 Z2150 74),Z6779,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2977 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4788 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1388 91),Z6130,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,Z6918,Z2392,Z2392⟩,⟨Z3219,Z7565,Z3219,Z3219⟩⟩,⟨⟨Z776,Z5026,Z776,Z776⟩,⟨Z1539,Z6378,Z1539,Z1539⟩,⟨(R u116 Z2570 116),Z7036,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3382,(R Z7745 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3792,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u116 Z1022 116),(R Z5375 u36 36),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6654,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7322 u21 21) u85 85),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4342,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u56 Z1216 56),Z5966,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2229 44),(R (R Z6807 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u116 Z3093 116),Z7451,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z668 u78 78),(R (R Z4814 u8 8) u72 72),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1424 91),Z6249,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2436 44),Z6940,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3263,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z809,(R Z5089 u78 78),Z809,Z809⟩,⟨(R u27 Z1570 27),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2615 u35 35) u52 52),Z7079,(R (R Z2615 u35 35) u52 52),(R (R Z2615 u35 35) u52 52)⟩,⟨Z3471,(R Z7811 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3868,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1108,Z5480,Z1108,Z1108⟩,⟨(R u101 Z1902 101),Z6708,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 (R Z2884 u52 52) 56),(R Z7354 u104 104),(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4744 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6023,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2307 101),(R Z6840 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,(R (R Z7490 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z727,(R (R Z4848 u8 8) u72 72),Z727,Z727⟩,⟨(R Z1495 u85 85),Z6289,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2452 44),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u56 Z3284 56),(R (R Z7625 u21 21) u85 85),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z887,(R Z5113 u78 78),Z887,Z887⟩,⟨Z1614,(R (R Z6443 u21 21) u85 85),Z1614,Z1614⟩,⟨(R u116 Z2687 116),(R (R Z7102 u21 21) u85 85),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z3982 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1140,Z5700,Z1140,Z1140⟩,⟨(R u56 Z2019 56),Z6734,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2940 121),Z7396,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u74 Z1353 74),Z6080,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2351 u38 38),Z6881,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3196,Z7516,Z3196,Z3196⟩⟩,⟨⟨Z757,(R (R Z4874 u8 8) u72 72),Z757,Z757⟩,⟨Z1512,Z6339,Z1512,Z1512⟩,⟨(R u121 Z2519 121),(R Z6993 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3317,Z7673,Z3317,Z3317⟩⟩,⟨⟨Z929,(R Z5159 u78 78),Z929,Z929⟩,⟨Z1642,Z6488,Z1642,Z1642⟩,⟨(R u101 Z2740 101),Z7131,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3746,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z5221,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6605 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2804,(R Z7299 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4178 u78 78),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1196 u85 85),Z5852,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u74 Z2162 74),Z6787,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2981 121),(R Z7426 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4799 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1392 91),Z6158,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,(R Z6924 u104 104),Z2406,Z2406⟩,⟨Z3239,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3239,Z3239⟩⟩,⟨⟨Z781,(R (R Z5063 u36 36) u78 78),Z781,Z781⟩,⟨(R Z1549 u78 78),Z6391,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2577,Z7062,Z2577,Z2577⟩,⟨Z3390,Z7757,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1028 116),Z5401,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6665,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u56 Z2861 56),(R (R Z7330 u21 21) u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z322 u8 8),Z4506,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1229,Z5988,Z1229,Z1229⟩,⟨(R u44 Z2236 44),(R (R Z6813 u21 21) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3112 57),(R Z7466 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z674,(R (R Z4824 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1428 91),(R Z6261 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2440 44),Z6945,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3268,(R (R Z7595 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5093 u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u91 Z1584 91),(R (R Z6425 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 (R u99 Z2623 99) 116),Z7083,(R u116 (R u99 Z2623 99) 116),(R u116 (R u99 Z2623 99) 116)⟩,⟨Z3491,Z7834,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1112,Z5493,Z1112,Z1112⟩,⟨(R u101 Z1937 101),Z6716,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2925 57),(R Z7371 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z488 74),(R (R (R Z4754 u8 8) u72 72) u78 78),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6040,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6857 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3179,(R (R Z7496 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z735,(R (R Z4857 u8 8) u72 72),Z735,Z735⟩,⟨Z1500,(R (R Z6300 u21 21) u85 85),Z1500,Z1500⟩,⟨Z2464,(R (R Z6969 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3296,Z7637,Z3296,Z3296⟩⟩,⟨⟨Z901,(R Z5127 u78 78),Z901,Z901⟩,⟨Z1621,(R Z6461 u104 104),Z1621,Z1621⟩,⟨(R (R u116 Z2694 116) u120 120),Z7107,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4002 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1144 u85 85),Z5736,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2096 121),Z6738,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2945 121),(R Z7403 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4771 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1368 27),Z6094,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2358,Z6886,Z2358,Z2358⟩,⟨Z3200,Z7529,Z3200,Z3200⟩⟩,⟨⟨Z761,(R (R Z4883 u8 8) u72 72),Z761,Z761⟩,⟨Z1520,Z6345,Z1520,Z1520⟩,⟨(R u121 Z2532 121),(R Z7013 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3341,Z7679,Z3341,Z3341⟩⟩,⟨⟨Z933,(R Z5169 u78 78),Z933,Z933⟩,⟨Z1646,Z6510,Z1646,Z1646⟩,⟨(R u56 Z2755 56),Z7136,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z5297,Z1001,Z1001⟩,⟨(R Z1759 u97 97),(R Z6618 u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u56 Z2810 56),Z7308,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z247,Z4210,Z247,Z247⟩,⟨Z1201,Z5890,Z1201,Z1201⟩,⟨(R u99 Z2207 99),Z6792,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7432,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z639,(R (R Z4804 u8 8) u72 72),Z639,Z639⟩,⟨(R u27 Z1399 27),Z6168,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,Z6930,Z2421,Z2421⟩,⟨Z3246,(R (R Z7576 u21 21) u85 85),Z3246,Z3246⟩⟩,⟨⟨Z790,(R Z5072 u78 78),Z790,Z790⟩,⟨Z1553,(R (R Z6401 u21 21) u85 85),Z1553,Z1553⟩,⟨(R u116 Z2581 116),Z7068,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3443,Z7766,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5436,Z1032,Z1032⟩,⟨(R u116 Z1860 116),Z6678,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u56 Z2868 56),Z7337,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4550,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1249 u120 120),Z6006,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2246 44),Z6819,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z3137 121),Z7477,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z681,(R (R Z4831 u8 8) u72 72),Z681,Z681⟩,⟨Z1457,Z6270,Z1457,Z1457⟩,⟨Z2444,Z6953,Z2444,Z2444⟩,⟨(R u56 Z3273 56),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R Z828 u72 72),(R Z5099 u78 78),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),(R (R Z6430 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u99 Z2632 99),Z7092,(R u99 Z2632 99),(R u99 Z2632 99)⟩,⟨Z3510,Z7841,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1132,Z5584,Z1132,Z1132⟩,⟨(R u101 Z1941 101),Z6720,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2931 121),(R Z7376 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z500 74),(R (R (R (R Z4758 u8 8) u36 36) u72 72) u78 78),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1329,(R (R Z6052 u21 21) u85 85),Z1329,Z1329⟩,⟨Z2325,(R Z6862 u104 104),Z2325,Z2325⟩,⟨Z3184,Z7501,Z3184,Z3184⟩⟩,⟨⟨Z744,(R (R (R Z4862 u8 8) u36 36) u72 72),Z744,Z744⟩,⟨Z1504,Z6308,Z1504,Z1504⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6974 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3303,Z7646,Z3303,Z3303⟩⟩,⟨⟨Z910,(R Z5132 u78 78),Z910,Z910⟩,⟨Z1628,Z6470,Z1628,Z1628⟩,⟨(R (R u116 Z2699 116) u120 120),Z7115,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩,Z3596⟩⟩,⟨⟨⟨Z176,(R (R Z4018 u8 8) u72 72),Z176,Z176⟩,⟨Z1148,(R Z5754 u36 36),Z1148,Z1148⟩,⟨(R Z2112 u97 97),Z6746,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2950 57),Z7410,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4777 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z6106,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2377 u78 78),Z6891,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3204,(R Z7544 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z766,(R (R Z4891 u8 8) u72 72),Z766,Z766⟩,⟨Z1526,Z6353,Z1526,Z1526⟩,⟨Z2558,Z7024,Z2558,Z2558⟩,⟨Z3355,Z7695,Z3355,Z3355⟩⟩,⟨⟨(R u27 Z938 27),(R Z5177 u78 78),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1650,Z6523,Z1650,Z1650⟩,⟨(R u56 Z2766 56),Z7160,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1015 u52 52),Z5331,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1763 u97 97),(R Z6625 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2824,Z7317,Z2824,Z2824⟩⟩,⟨⟨(R Z272 u38 38),Z4254,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u56 Z1208 56),Z5930,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2219 u108 108),Z6800,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7441,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z644,(R (R Z4808 u8 8) u72 72),Z644,Z644⟩,⟨(R u27 Z1403 27),(R (R Z6242 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2432 u103 103),Z6934,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3258,(R (R Z7583 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R Z799 u8 8),(R Z5082 u78 78),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),(R (R Z6406 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,Z7072,Z2585,Z2585⟩,⟨Z3460,(R Z7806 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3860,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1036,Z5474,Z1036,Z1036⟩,⟨(R u101 Z1891 101),Z6701,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2875 56),Z7343,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z406,Z4666,Z406,Z406⟩,⟨(R (R Z1253 u72 72) u120 120),Z6019,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2278 37),Z6827,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3144 121),Z7486,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z691,(R (R Z4842 u8 8) u72 72),Z691,Z691⟩,⟨Z1476,Z6282,Z1476,Z1476⟩,⟨(R u44 Z2448 44),Z6958,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u56 Z3278 56),(R (R Z7620 u21 21) u85 85),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z5105 u36 36) u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),(R (R Z6439 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2677 116),(R (R Z7096 u21 21) u85 85),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3542,Z7848,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1136,(R Z5663 u36 36),Z1136,Z1136⟩,⟨(R u37 Z1962 37),Z6728,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2935 121),Z7387,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R (R (R Z4762 u8 8) u72 72) u78 78),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨(R u74 Z1347 74),Z6062,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2342,Z6873,Z2342,Z2342⟩,⟨Z3192,Z7507,Z3192,Z3192⟩⟩,⟨⟨Z752,(R (R (R Z4867 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨Z1508,Z6325,Z1508,Z1508⟩,⟨(R (R Z2487 u104 104) u108 108),Z6980,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R Z3312 u120 120),(R Z7661 u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z920,(R (R Z5138 u36 36) u78 78),Z920,Z920⟩,⟨Z1634,Z6481,Z1634,Z1634⟩,⟨(R u101 Z2729 101),Z7123,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3614⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4042 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1180,Z5808,Z1180,Z1180⟩,⟨(R u44 Z2128 44),Z6768,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2955 57),(R (R (R Z7415 u21 21) u85 85) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4783 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1383 91),(R (R Z6120 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2381 u78 78),Z6898,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3208,Z7556,Z3208,Z3208⟩⟩,⟨⟨Z772,(R (R Z4902 u8 8) u72 72),Z772,Z772⟩,⟨Z1531,(R Z6369 u104 104),Z1531,Z1531⟩,⟨(R Z2564 u52 52),Z7029,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3375,Z7724,Z3375,Z3375⟩⟩,⟨⟨(R u91 Z964 91),(R Z5184 u78 78),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1654,(R Z6540 u104 104),Z1654,Z1654⟩,⟨Z2784,Z7166,Z2784,Z2784⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33723 ok33723)
