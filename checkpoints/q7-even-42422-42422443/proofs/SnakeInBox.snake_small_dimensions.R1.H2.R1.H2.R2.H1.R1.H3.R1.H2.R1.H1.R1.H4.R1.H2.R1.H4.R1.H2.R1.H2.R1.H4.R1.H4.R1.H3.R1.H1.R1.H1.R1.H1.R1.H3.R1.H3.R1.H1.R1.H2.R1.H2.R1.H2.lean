import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s29962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 123159329751240) (lf 1153029268759904324) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129722695761) (lf 8781695104366632828964) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11678236806) (lf 1026927928699289640) (lf 11678236806) (lf 11678236806)) (node (lf 2023575) (lf 1135032461966671972) (lf 2023575) (lf 2023575)) (node (lf 16980222109) (lf 96766150443016) (lf 16980222109) (lf 16980222109)) (node (lf 141303956185273) (lf 8707863098672456384560) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1279055281669775386) (lf 1144050657881211000) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 9298023808193998979228) (lf 1117018059967430756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162274341) (lf 7231916395095520575514) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841393) (lf 9445795937305731367006) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 125906229502117) (lf 15302459492) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1153019921635999776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425608) (lf 7674728328156437577760) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211569))) (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1369155862660497448) (lf 9372080982320913285148) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 2007253) (lf 999913474472263760) (lf 2007253) (lf 2007253)) (node (lf 2023669) (lf 127555966140476) (lf 2023669) (lf 2023669))) (node (node (lf 10537345157) (lf 107214061568046) (lf 10537345157) (lf 10537345157)) (node (lf 12953526425) (lf 1008916280579457088) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 7231970428395444469768) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816731) (lf 999906875724578884) (lf 17114816731) (lf 17114816731))) (node (node (lf 10805829783) (lf 95667980976156) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 12013600776) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 8707745992987516633114) (lf 128108474179749) (lf 128108474179749)) (lf 70926621089857)) (node (node (lf 11745419427) (lf 15435956326) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249731208) (lf 12013928496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930661) (lf 9445669802431304302624) (lf 68727060930661) (lf 68727060930661)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (node (lf 1482931) (lf 8486466136592473571368) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 1112519965414375528) (lf 6510256153) (lf 6510256153)) (node (lf 8389599349) (lf 122059750096976) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 1144021520621748288) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 9298276011418640646208) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 8781587002582412951560) (lf 53332689952801) (lf 53332689952801)) (node (lf 16980599021) (lf 8781713136357328388164) (lf 16980599021) (lf 16980599021))) (node (node (lf 88521357631641) (lf 136350717116456) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691421857) (lf 1071955126732570632) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777123) (lf 90170691190816) (lf 131407277777123) (lf 131407277777123)) (lf 1157564758855778496)) (node (node (lf 89464347826477860678565896) (lf 9371810764144247308312) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053962173398220994) (lf 16577822828) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999)) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 1035935126880305176) (lf 92919001325701) (lf 92919001325701)) (node (lf 466983) (lf 105564659908672) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 6051252706886319079432) (lf 16846151899) (lf 16846151899)) (node (lf 16980549813) (lf 8191237171017337569328) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349897) (lf 1117015865977405536) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399599773) (lf 1035944470044786772) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564843680) (lf 8560009910810986151962) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 115457138711704186634747966) (lf 1153051255569743942) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235080355) (lf 117659421818926) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595480224) (lf 1112479278651703328) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500738601) (lf 129753110380576) (lf 66527500738601) (lf 66527500738601)) (lf 3326221)) (node (node (lf 128105521160329) (lf 7084306414808068325404) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712335) (lf 882808893070671932) (lf 1712335) (lf 1712335)) (node (lf 1144045712696983726) (lf 8781532974780047196196) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 12819243183) (lf 8412670146501176623132) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 122057803939910) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 107763951239216) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113261375897734) (lf 1135014319756378152) (lf 113261375897734) (lf 113261375897734)) (node (lf 3825639465) (lf 139649520484464) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266031079580) (lf 114358336749576) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 1121531563521933496) (lf 9445777897618454413360) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684861595) (lf 11543969816) (lf 12684861595) (lf 12684861595)) (node (lf 4362592287) (lf 9298276032309361573990) (lf 4362592287) (lf 4362592287)) (node (lf 107598678058756990325784612) (lf 8560081968405024210970) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023808609) (lf 9445804952201567518828) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8412490009117514285188) (lf 16913072252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664488512300269574) (lf 882803944261713956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020815994978472) (lf 8781532972581023940640) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 106114751783085) (lf 1116987276863143976) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376054855) (lf 1071971072536854608) (lf 6376054855) (lf 6376054855)) (node (lf 2007219) (lf 114362363281476) (lf 2007219) (lf 2007219))) (node (node (lf 14295670937) (lf 1135014320561684532) (lf 14295670937) (lf 14295670937)) (node (lf 16711622809) (lf 8486466149786613104704) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 882780298453483528) (lf 140202833862815) (lf 140202833862815)) (node (lf 9372081034554964132026) (lf 1153029265336877124) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671579287) (lf 123155772080156) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 1112496869227397128) (lf 17114325151) (lf 17114325151)) (node (lf 134705543946405) (lf 1062934181703106586) (lf 134705543946405) (lf 134705543946405)) (lf 141304359002337)) (node (node (lf 15503515783) (lf 17046683760) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 573491) (lf 876635) (lf 876635)) (node (lf 1639378441600868452) (lf 8707908125872637149216) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 1026913081534218280) (lf 1482805) (lf 1482805)) (node (lf 1549291054145634328) (lf 1112519965682810988) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566565) (lf 140751448047696) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429708439) (lf 13423370352) (lf 14429708439) (lf 14429708439)) (node (lf 35738221977629) (lf 1117010368754810966) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838113) (lf 8781650052977196253192) (lf 8657838113) (lf 8657838113)) (node (lf 17249050869) (lf 1044949469739221062) (lf 17249050869) (lf 17249050869))) (node (node (lf 123708011454623) (lf 12081004596) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 806234503587856410) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108013067185963174) (lf 7674584212968361459744) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3547567)) (node (node (lf 97318121824393) (lf 7896161310237346398232) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679557) (lf 16577839214) (lf 1679557) (lf 1679557)) (node (lf 62129856897071) (lf 792723699068698660) (lf 62129856897071) (lf 62129856897071)) (lf 3244369))) (node (node (node (lf 900803497552822404) (lf 954870333855924252) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1564857) (lf 125357748748388) (lf 1564857) (lf 1564857)) (node (lf 15101288661) (lf 8707583853505326350344) (lf 15101288661) (lf 15101288661)) (node (lf 991351) (lf 9445615768031868780592) (lf 991351) (lf 991351))) (node (node (lf 10404368998033204142098) (lf 125357412712548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472885) (lf 1026938370301657174) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 7674584209669826576410) (lf 15369789603) (lf 15369789603)) (node (lf 141304358985919) (lf 8781650092559614853200) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10773348921001831055364) (lf 105565599039546) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 581699) (lf 1112485875721568288) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 7674638256163890004000) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490077)) (node (node (lf 8560118005452542083208) (lf 9150341751067296202780) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1712209) (lf 1071960077420576828) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 1044925280483328036) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 9150611967044938924060) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 129754385449030) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 127555160834096) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1728659) (lf 107215270019136) (lf 1728659) (lf 1728659)) (node (lf 8120705081) (lf 7896071253637961613364) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034775) (lf 130851011411976) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389615707) (lf 1044938474622861372) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319069) (lf 13423018008) (lf 1319069) (lf 1319069)) (node (lf 8523341883) (lf 9372081032898448162936) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425509) (lf 8191201130125690634266) (lf 128108474425509) (lf 128108474425509)) (lf 70927023611969)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 936847139790258212) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1044923081460072480) (lf 16040960235) (lf 16040960235)) (lf 3359031))) (node (node (node (lf 1122437) (lf 3441023) (lf 1122437) (lf 1122437)) (node (lf 864788446912544936) (lf 7896071247040891846696) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 135254830145686) (lf 1112516666208354398) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056419) (lf 130855037943876) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519273106) (lf 1116999922454822970) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 138001394393243) (lf 9371909865326282195008) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918371161129118) (lf 8781532959386884407304) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492541) (lf 8781587035567761784900) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14966841503) (lf 11544018974) (lf 14966841503) (lf 14966841503)) (node (lf 70922862567473) (lf 936847137911209992) (lf 70922862567473) (lf 70922862567473)) (node (lf 9003056068993060733092) (lf 8781587012478017601562) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 141304358772929)) (node (node (lf 26940786647049) (lf 954857689203769368) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794253) (lf 13959299123) (lf 1794253) (lf 1794253)) (node (lf 139104127590605) (lf 9445795903220870905888) (lf 139104127590605) (lf 139104127590605)) (lf 3342661))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (node (lf 11363716797751741530148) (lf 1116985074618597416) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8255168603) (lf 6936669400828223897608) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 129757942218856) (lf 7852564533) (lf 7852564533))) (node (node (lf 31338296188937) (lf 1135023667417153620) (lf 31338296188937) (lf 31338296188937)) (node (lf 11658630518499585720348) (lf 126457259884646) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101321377) (lf 9445777875628221857800) (lf 15101321377) (lf 15101321377)) (node (lf 17249050813) (lf 1044957166320730182) (lf 17249050813) (lf 17249050813))) (node (node (lf 123708011454617) (lf 14228488276) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197728417) (lf 882803943590625306) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129454243941) (lf 9445471644047699640352) (lf 62129454243941) (lf 62129454243941)) (lf 3227913)) (node (node (lf 97318121808009) (lf 963853890657894424) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465223) (lf 1112496871911751728) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567834702) (lf 8781442902787499622436) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3211609))) (node (node (node (lf 900812294652502148) (lf 1116999920441557020) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1564851) (lf 1008922876307046484) (lf 1564851) (lf 1564851)) (node (lf 14698586269) (lf 6493992579054663139336) (lf 14698586269) (lf 14698586269)) (node (lf 2040055) (lf 1062946276331012144) (lf 2040055) (lf 2040055))) (node (node (lf 981871590655615122) (lf 126456924340326) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996946589) (lf 1144031961552912470) (lf 103915996946589) (lf 103915996946589)) (node (lf 8634112179769926238370) (lf 103364428267546) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140204578824383) (lf 9445777915210640457808) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99517413499043) (lf 123158187999296) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 135800424022048) (lf 1613893) (lf 1613893)) (node (lf 128108608659625) (lf 8781442900588476366880) (lf 128108608659625) (lf 128108608659625)) (lf 3277089)) (node (node (lf 130304007577765) (lf 864785696924631068) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756686) (lf 936856486645727300) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946225) (lf 8191291207615796346916) (lf 62129856946225) (lf 62129856946225)) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 62125695688745) (lf 9150620974244193681436) (lf 62125695688745) (lf 62125695688745)) (node (lf 1745107) (lf 140749501890630) (lf 1745107) (lf 1745107)) (node (lf 1007733) (lf 107764756545596) (lf 1007733) (lf 1007733))) (node (node (lf 12147957907) (lf 13087637616) (lf 12147957907) (lf 12147957907)) (node (lf 12416622761) (lf 7896071256936496496698) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 8191147077034557440008) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980599019) (lf 8707863105269526151228) (lf 16980599019) (lf 16980599019))) (node (node (lf 52229017165851) (lf 136349643374616) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 806232303356608520) (lf 12953575599) (lf 12953575599)) (node (lf 134706081112293) (lf 882790194058133530) (lf 134706081112293) (lf 134706081112293)) (lf 70926889525345)) (node (node (lf 11342766243) (lf 139653010145376) (lf 11342766243) (lf 11342766243)) (node (lf 114362699776136) (lf 1112518861339328548) (lf 114362699776136) (lf 114362699776136)) (node (lf 16846282987) (lf 8191291205416773091360) (lf 16846282987) (lf 16846282987)) (lf 3309885))) (node (node (node (lf 1613957) (lf 13087522846) (lf 1613957) (lf 1613957)) (node (lf 105564995944616) (lf 1035937876733116456) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120967255) (lf 1112519964743286878) (lf 8120967255) (lf 8120967255)) (node (lf 1859763) (lf 15570108486) (lf 1859763) (lf 1859763))) (node (node (lf 2080579607) (lf 1008913531800387648) (lf 2080579607) (lf 2080579607)) (node (lf 1126003273486450842) (lf 9150620994035402981440) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338129) (lf 1071931485487415304) (lf 6510338129) (lf 6510338129)) (node (lf 14020102025498824900668) (lf 8781650085962545086532) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10625612834976808796184) (lf 13423149096) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96716463925156082222497824) (lf 1044933528968298504) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 61029942616135) (lf 8707908122574102265882) (lf 61029942616135) (lf 61029942616135)) (lf 141303956119745)) (node (node (lf 89464347826477860678582308) (lf 1116987275789402136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925327) (lf 14899634270) (lf 1925327) (lf 1925327)) (node (lf 1067481769849749676) (lf 11006427172) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3260743))) (node (node (node (lf 1188972293469052934) (lf 17047249022) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 134702859460773) (lf 1135006073687605300) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794259) (lf 8559982879317617229832) (lf 1794259) (lf 1794259)) (node (lf 16712114389) (lf 140753461313646) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 1117010368419266646) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115557187741) (lf 8265105231896812109908) (lf 106115557187741) (lf 106115557187741)) (node (lf 17248821457) (lf 6051252716781923729434) (lf 17248821457) (lf 17248821457)) (node (lf 16980484285) (lf 1062977062656868422) (lf 16980484285) (lf 16980484285))) (node (node (lf 1008911880453062808) (lf 16644407416) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197630113) (lf 1112516661644951578) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129454243881) (lf 10737991712) (lf 62129454243881) (lf 62129454243881)) (lf 3195149)) (node (node (lf 128104447385737) (lf 1026904285441196056) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731143) (lf 999897535378866224) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 882795691616272420) (lf 140203773452495) (lf 140203773452495)) (lf 3244383))) (node (node (node (lf 17985404932) (lf 107213927809064) (lf 17985404932) (lf 17985404932)) (node (lf 1564823) (lf 1117010366875762774) (lf 1564823) (lf 1564823)) (node (lf 15101239453) (lf 7674584199774221926408) (lf 15101239453) (lf 15101239453)) (node (lf 8658034793) (lf 8560226095687728234544) (lf 8658034793) (lf 8658034793))) (node (node (lf 2214830107) (lf 136352529055856) (lf 2214830107) (lf 2214830107)) (node (lf 7084401006900703232156) (lf 9372063005305799114848) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930430971973) (lf 122056126218266) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881518900173848766) (lf 8707908159957497610334) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 95119098552453) (lf 136352327729216) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377215173) (lf 1044933530578911264) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899593) (lf 8560136014899087638560) (lf 136904835899593) (lf 136904835899593)) (lf 3375401)) (node (node (lf 129754184655012) (lf 9297942725255005323292) (lf 129754184655012) (lf 129754184655012)) (node (lf 1008921229322191048) (lf 1112516664463523908) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084202577) (lf 9445669804630327558180) (lf 70926084202577) (lf 70926084202577)) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 61027123601455) (lf 864776897878818844) (lf 61027123601455) (lf 61027123601455)) (node (lf 123159329734856) (lf 1153057307447263300) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695729) (lf 8781713118765142343716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13825720454) (lf 1035935127954047016) (lf 13825720454) (lf 13825720454)) (node (lf 9076653869361316282518) (lf 1144039661221429348) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266031145164) (lf 103363220307976) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 1153058410315284712) (lf 8781650074967428808752) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805813403) (lf 1144052856904466556) (lf 10805813403) (lf 10805813403)) (node (lf 1564735) (lf 1144039658134306916) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 792718201510559770) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841377) (lf 9445804944504986124382) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125906229436549) (lf 15436677222) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 1153057305031344160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425576) (lf 8191237162221244547104) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309873))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 1369155863667154990) (lf 954857690277511208) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16443416773) (lf 1044949474772582480) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 129754989428796) (lf 2056437) (lf 2056437))) (node (node (lf 12147990681) (lf 1008913530995081268) (lf 12147990681) (lf 12147990681)) (node (lf 16711688377) (lf 109964048597056) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 8191201120230085984264) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816699) (lf 1044942872669372484) (lf 17114816699) (lf 17114816699))) (node (node (lf 12819112095) (lf 13423050780) (lf 12819112095) (lf 12819112095)) (node (lf 17114325179) (lf 16577003528) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 936833390257684506) (lf 134706081079493) (lf 134706081079493)) (lf 70926620958785)) (node (node (lf 15503515811) (lf 136354877866086) (lf 15503515811) (lf 15503515811)) (node (lf 647235) (lf 12617932860) (lf 647235) (lf 647235)) (node (lf 1639371844329750628) (lf 8560289137286418513952) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 13087752250) (lf 4764803079) (lf 4764803079)) (node (lf 1532083) (lf 963862686750916648) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 1153049059969204328) (lf 8120868889) (lf 8120868889)) (node (lf 8121131109) (lf 127557308317776) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 123158725681248) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311931) (lf 1008923977697722454) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 9445669789237164769288) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180221) (lf 9445795923012080205892) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123705863954589) (lf 138549740404776) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744829) (lf 1112519958971924488) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407277777063) (lf 6493992592248802672672) (lf 131407277777063) (lf 131407277777063)) (lf 1157563659344150720)) (node (node (lf 97318121824421) (lf 963880281621315608) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432133) (lf 15972810803) (lf 14027432133) (lf 14027432133)) (node (lf 62129856929895) (lf 130852890460196) (lf 62129856929895) (lf 62129856929895)) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 107212585173016) (lf 110511187370117) (lf 110511187370117)) (node (lf 516135) (lf 1135012670757371968) (lf 516135) (lf 516135)) (node (lf 14967070875) (lf 87970057289736) (lf 14967070875) (lf 14967070875)) (node (lf 16443547861) (lf 8560172052492199690288) (lf 16443547861) (lf 16443547861))) (node (node (lf 828750302635278472) (lf 1135030264486920288) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139100906021037) (lf 1117009263874408532) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 8707583863400931000346) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634616894) (lf 1153052355081388102) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1017911383462019235) (lf 11677859886) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9445602264933327044768) (lf 12013797408) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66528037642281) (lf 130852622024736) (lf 66528037642281) (lf 66528037642281)) (lf 3162395)) (node (node (lf 6789194545579406164104) (lf 8412471988117571960860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16040845519) (lf 1112496872717058108) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 9445615761434799013924) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 131404458762415) (lf 9298113862040845713436) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 135804584968262) (lf 14698586323) (lf 14698586323)) (node (lf 70926084153425) (lf 11811733552) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1204243) (lf 1144021519011135528) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 1144050656337707128) (lf 3825639449) (lf 3825639449)) (node (lf 1135026967093543068) (lf 122054918258696) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 1153058410315186360) (lf 882808885755805756) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286299) (lf 98966247473176) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 1135043453861691504) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304034852) (lf 8781442897289941483546) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 70927023808577)) (node (node (lf 8412526037914533249156) (lf 17047289982) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736546106338197510) (lf 1112496871106445348) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 9445615759235775758368) (lf 1925227) (lf 1925227)) (lf 3473717))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 106114751783081) (lf 900815594260381736) (lf 106114751783081) (lf 106114751783081)) (node (lf 135254830145746) (lf 1112519963803762768) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056439) (lf 122058944790596) (lf 2056439) (lf 2056439))) (node (node (lf 14295670941) (lf 1144021519816441908) (lf 14295670941) (lf 14295670941)) (node (lf 11585104751533025091634) (lf 963875880890449984) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918371161194702) (lf 8191237149027105013768) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2072701) (lf 8191291225207982391364) (lf 2072701) (lf 2072701))) (node (node (lf 12819095707) (lf 10469900316) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 98415418064904) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229124) (lf 8191291202118238208026) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141304359002305)) (node (node (lf 8486285992611741450374) (lf 138555109113976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1486246157188972610) (lf 1466438) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127639781) (lf 8781695102167609573408) (lf 139104127639781) (lf 139104127639781)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (node (lf 11363464596172608782372) (lf 9150611973642008690728) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1549304248956272664) (lf 1153057310131617900) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389566549) (lf 127558247841886) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642887) (lf 138551888470140) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 1117015866312949856) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 9445732839631948070920) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224719037) (lf 1062963868517138502) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 106113677893785) (lf 12483657786) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171377) (lf 12013748250) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365787996326) (lf 8191093047033168429088) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3383707)) (node (node (lf 128104984289447) (lf 8265096191712208519192) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906480325) (lf 17181335680) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574767) (lf 7674638258362913259556) (lf 69826572574767) (lf 69826572574767)) (lf 3260753))) (node (node (node (lf 900812293645844612) (lf 963877533110681628) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1515687) (lf 13423181936) (lf 1515687) (lf 1515687)) (node (lf 16980386011) (lf 8781370829800298774536) (lf 16980386011) (lf 16980386011)) (node (lf 1040503) (lf 936845484885590064) (lf 1040503) (lf 1040503))) (node (node (lf 102815008792731) (lf 1117018065000661092) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557073053) (lf 1035945569556414550) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 8781388854094412939290) (lf 15772475619) (lf 15772475619)) (node (lf 141304358887647) (lf 9445732879214366670928) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773348927598900822020) (lf 12483166266) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 882803943993278496) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044840) (lf 8191147090228696973344) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3178785)) (node (node (lf 8560118009301034123400) (lf 9297915703657241051164) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1513271053890756686) (lf 1112519962461585468) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 1062939679261245476) (lf 62129856946281) (lf 62129856946281)) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 1071961176731410598) (lf 9298185919634883772444) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5704933445) (lf 135805524607046) (lf 5704933445) (lf 5704933445)) (node (lf 111225898279995991999184944) (lf 129754184122416) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10403111059) (lf 123158389948512) (lf 10403111059) (lf 10403111059)) (node (lf 3825541145) (lf 864790092018352180) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 140746616209416) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 1062952873400778812) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684894365) (lf 123155503644696) (lf 12684894365) (lf 12684894365)) (node (lf 4228243487) (lf 140749501890679) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681093) (lf 8560136011600552755226) (lf 130307497681093) (lf 130307497681093)) (lf 70926889590897)) (node (node (lf 3154452519) (lf 15033303136) (lf 3154452519) (lf 3154452519)) (node (lf 128106595131529) (lf 1112503468176310308) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726115) (lf 1062937480237989920) (lf 15906726115) (lf 15906726115)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3473791) (lf 11074084997) (lf 11074084997)) (node (lf 97318457409704) (lf 9150449844055423057960) (lf 97318457409704) (lf 97318457409704)) (node (lf 6510272597) (lf 1062971569863491678) (lf 6510272597) (lf 6510272597)) (node (lf 2056403) (lf 140750642741316) (lf 2056403) (lf 2056403))) (node (node (lf 954862087250788484) (lf 1144021520219095098) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 855787295844221082) (lf 1008911877164236864) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918370892693662) (lf 9445615746041636225032) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 14020102025499227619436) (lf 9445669822222513602628) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8191210140627843104918) (lf 11544100904) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862567457) (lf 936823497270362120) (lf 70922862567457) (lf 70922862567457)) (node (lf 9003074083391570215076) (lf 9445669799132769419290) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304224751841)) (node (node (lf 57727649128485) (lf 963864888458526744) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925325) (lf 13960110160) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 9445804910420125663264) (lf 139104127590573) (lf 139104127590573)) (lf 3162439))) (node (node (node (lf 1188963496369373188) (lf 1597552) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916265447589) (lf 1144006672785473576) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087579) (lf 693629114103578632) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 130857453863016) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797321) (lf 1008923977362178134) (lf 2214797321) (lf 2214797321)) (node (lf 11658900736126696718364) (lf 1117019164847833190) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 141302345490641) (lf 8781713103371979554824) (lf 141302345490641) (lf 141302345490641)) (node (lf 16980549869) (lf 1062971565098647622) (lf 16980549869) (lf 16980549869))) (node (node (lf 864779649745649816) (lf 14362706006) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 882790197346467866) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500755045) (lf 96767761055776) (lf 66527500755045) (lf 66527500755045)) (lf 3260681)) (node (node (lf 128104984289445) (lf 9150548914451132366872) (lf 128104984289445) (lf 128104984289445)) (node (lf 6376005711) (lf 98418102419504) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 9445525689442251440164) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3277145))) (node (node (node (lf 17985404932) (lf 1135014318951071772) (lf 17985404932) (lf 17985404932)) (node (lf 1466535) (lf 116559776186452) (lf 1466535) (lf 1466535)) (node (lf 16980336797) (lf 6936714436824497684488) (lf 16980336797) (lf 16980336797)) (node (lf 2089207) (lf 1071953475719970864) (lf 2089207) (lf 2089207))) (node (node (lf 981886983818403986) (lf 1117019164512288870) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100905971885) (lf 1117015860944175200) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 107762474844186) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 8781713142954398154832) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905692565667) (lf 125357211287616) (lf 125905692565667) (lf 125905692565667)) (node (lf 1459212463387459588) (lf 936847139521822752) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136904835915977) (lf 9445525687243228184608) (lf 136904835915977) (lf 136904835915977)) (lf 3326241)) (node (node (lf 130304812916909) (lf 1008900885000749084) (lf 130304812916909) (lf 130304812916909)) (node (lf 1513271053890756686) (lf 1112503470323793988) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202601) (lf 8560226089090658467876) (lf 70926084202601) (lf 70926084202601)) (lf 3195245)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 1116978477548830748) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916741) (lf 140754065293382) (lf 14295916741) (lf 14295916741)) (node (lf 958563) (lf 12617039932) (lf 958563) (lf 958563))) (node (node (lf 14295441555) (lf 136352529481848) (lf 14295441555) (lf 14295441555)) (node (lf 12416622745) (lf 864793390553235514) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 8560081958509419560968) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599003) (lf 8781695117560772362300) (lf 16980599003) (lf 16980599003))) (node (node (lf 52228882915351) (lf 138548666662936) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575583) (lf 1112477078017802248) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132933) (lf 7674728324857902694426) (lf 130307766132933) (lf 130307766132933)) (lf 70926889525313)) (node (node (lf 11745435815) (lf 126459138850916) (lf 11745435815) (lf 11745435815)) (node (lf 1044949476249731208) (lf 1071955128611618852) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1126030764565946594) (lf 8560226086891635212320) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 109962437984296) (lf 1466419) (lf 1466419)) (node (lf 6510272537) (lf 1153043562411065438) (lf 6510272537) (lf 6510272537)) (node (lf 1728691) (lf 15838576710) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 107215269527616) (lf 5838725143) (lf 5838725143)) (node (lf 1126004372998078618) (lf 1116998268758130752) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838175) (lf 1152996279988043784) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768237) (lf 8707908145663846449220) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756950164884652056) (lf 125355600674856) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241712) (lf 1112516660436992008) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 61029808365639) (lf 9445777885523826507802) (lf 61029808365639) (lf 61029808365639)) (lf 1157564759124410592)) (node (node (lf 89464347790445215167578120) (lf 7896071238244798824472) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1794243) (lf 15570722920) (lf 1794243) (lf 1794243)) (node (lf 1135037413930401964) (lf 114360215797796) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3293511))) (node (node (node (lf 1188972293469052932) (lf 878307490654584856) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16443220149) (lf 864793394579767354) (lf 16443220149) (lf 16443220149)) (node (lf 2056411) (lf 8707556831907562078216) (lf 2056411) (lf 2056411)) (node (lf 16712114357) (lf 7231970450385677025328) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780617) (lf 1144031966183538774) (lf 10805780617) (lf 10805780617)) (node (lf 139101174472891) (lf 963886876006727764) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101206689) (lf 87971265249306) (lf 15101206689) (lf 15101206689)) (node (lf 9445872513900345131196) (lf 1071984262045827142) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1335331) (lf 16912842876) (lf 1335331) (lf 1335331)) (node (lf 7121298999747529801888) (lf 1112518860668239898) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500754985) (lf 114359947362336) (lf 66527500754985) (lf 66527500754985)) (lf 3244301)) (node (node (lf 101716705222793) (lf 1116976278525575192) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449862223) (lf 1044933531652653104) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 7674728330355460833316) (lf 140203773452463) (lf 140203773452463)) (lf 3277151))) (node (node (node (lf 11745353863) (lf 878297596123529256) (lf 11745353863) (lf 11745353863)) (node (lf 2023615) (lf 123156845953120) (lf 2023615) (lf 2023615)) (node (lf 16980385997) (lf 8191093033839028895752) (lf 16980385997) (lf 16980385997)) (node (lf 113643749955258445950943288) (lf 8707800048277673082928) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537319477275) (lf 138551552344176) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808194401697964) (lf 9372081019704308629600) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930430971941) (lf 127553684439066) (lf 59930430971941) (lf 59930430971941)) (node (lf 9408965512754617893054) (lf 8781695136252470034526) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907571875973) (lf 1112516662047604768) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899561) (lf 8707709967489032486944) (lf 136904835899561) (lf 136904835899561)) (lf 3408169)) (node (node (lf 129754989985965) (lf 8412553052910864777244) (lf 129754989985965) (lf 129754989985965)) (node (lf 1008921229322191048) (lf 1062957276212330564) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084202545) (lf 8560289139485441769508) (lf 70926084202545) (lf 70926084202545)) (lf 3162479))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 11879702695) (lf 1026930676673052700) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 114361222430790) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186193) (lf 9445804912619148918820) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13825851526) (lf 107213658914856) (lf 13825851526) (lf 13825851526)) (node (lf 1515577) (lf 136350985551984) (lf 1515577) (lf 1515577)) (node (lf 1008926177527169180) (lf 107761266884616) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 9445854497302812360888) (lf 8707908134668730171440) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638235) (lf 85772107743256) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592315) (lf 1117019159479058534) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280612) (lf 7674638252865355120666) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841345) (lf 8781713156148537688168) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6641602578041397330052) (lf 1638512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 806241101328810020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1049465172316979368) (lf 8560172043696106668064) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375413))) (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (node (lf 1369155863667154984) (lf 1008900885806055464) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1761367) (lf 1112516665268830288) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 140750105870396) (lf 2007267) (lf 2007267))) (node (node (lf 12147957893) (lf 107214464221236) (lf 12147957893) (lf 12147957893)) (node (lf 12416524441) (lf 7896161332227578953792) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 8560136001704948105224) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846250171) (lf 1062957271447289924) (lf 16846250171) (lf 16846250171))) (node (node (lf 14966595743) (lf 116558702215196) (lf 14966595743) (lf 14966595743)) (node (lf 12819226783) (lf 806241099449761800) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 999883785980395546) (lf 134706081079461) (lf 134706081079461)) (lf 70926084087873)) (node (node (lf 11745419399) (lf 16643981424) (lf 11745419399) (lf 11745419399)) (node (lf 745551) (lf 13154803780) (lf 745551) (lf 745551)) (node (lf 1639378441600868458) (lf 8707863089876363362336) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (node (lf 1466531) (lf 9150548923247225389096) (lf 1466531) (lf 1466531)) (node (lf 8120967193) (lf 1153057309863182440) (lf 8120967193) (lf 8120967193)) (node (lf 8121131093) (lf 129756331606096) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642899) (lf 125357748936804) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 1035945575461994582) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838161) (lf 8560289124092278980616) (lf 8657838161) (lf 8657838161)) (node (lf 16980598973) (lf 9445804930211334963268) (lf 16980598973) (lf 16980598973))) (node (node (lf 106113677910169) (lf 139649252048936) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 1153019920025387016) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365787996386) (lf 7231862355198526914592) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3252619)) (node (node (lf 92919941079177) (lf 1008916277895102488) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712333) (lf 15973376110) (lf 1712333) (lf 1712333)) (node (lf 69826572574827) (lf 140748495257636) (lf 69826572574827) (lf 69826572574827)) (lf 3178833))) (node (node (node (lf 110512261243017) (lf 1116999920173121560) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123072213014) (lf 116561655726164) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 6493974564656153624584) (lf 14698569883) (lf 14698569883)) (node (lf 16443547829) (lf 8707746005082144538672) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 1144037463741677664) (lf 1269787) (lf 1269787)) (node (lf 106115557138605) (lf 9150593984532266614870) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504023779) (lf 8781370839695903424538) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985967) (lf 8560289163674697580624) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (node (lf 9445602263833815416992) (lf 16577200160) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13282196226605860044900) (lf 140748226822176) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195163)) (node (node (lf 8560118009301034123428) (lf 8486258964412544385052) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1827023) (lf 103366106071100) (lf 1827023) (lf 1827023)) (node (lf 1144045712696787118) (lf 936838887815823396) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3457381)))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (node (lf 16040468655) (lf 963856089681149980) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 127555362160710) (lf 14430134419) (lf 14430134419)) (node (lf 70926084153393) (lf 114361021104176) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1237139) (lf 107214062059566) (lf 1237139) (lf 1237139)) (node (lf 8120639541) (lf 900825490267832366) (lf 8120639541) (lf 8120639541)) (node (lf 1135030265628426396) (lf 127552476479496) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 2056315) (lf 8560172059089269456956) (lf 2056315) (lf 2056315))) (node (node (lf 12684861595) (lf 102264782405656) (lf 12684861595) (lf 12684861595)) (node (lf 4228341807) (lf 1144050653250650224) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132963) (lf 7231970438291049119770) (lf 130307766132963) (lf 130307766132963)) (lf 70927023743073)) (node (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 98417297113124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 936836688792567840) (lf 7449976939) (lf 7449976939)) (lf 3506485))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 106114751766697) (lf 900825489865179176) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553951382) (lf 1153035865829670992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023651) (lf 127556503011396) (lf 2023651) (lf 2023651))) (node (node (lf 810733705035399300) (lf 1008913531397734458) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 94905178124558541550665754) (lf 9150548936441364922432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 8560172030501967134728) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889607277) (lf 8560226106682844512324) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14966579355) (lf 136349911810076) (lf 14966579355) (lf 14966579355)) (node (lf 35738356260897) (lf 135798813409288) (lf 35738356260897) (lf 35738356260897)) (node (lf 9003074085041039229092) (lf 8560226083593100328986) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304358969569)) (node (node (lf 1384489) (lf 139654620758136) (lf 1384489) (lf 1384489)) (node (lf 1695949) (lf 974918) (lf 1695949) (lf 1695949)) (node (lf 130307900350637) (lf 9445777888822361391136) (lf 130307900350637) (lf 130307900350637)) (lf 3260741))) (node (node (node (lf 1237127) (lf 15033983072) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593337380) (lf 1035920280788975656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956256280) (lf 1153052358504087662) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389566517) (lf 130856782774366) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 139651400097918) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311901) (lf 125357748256868) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321425) (lf 8707908112678497615880) (lf 15101321425) (lf 15101321425)) (node (lf 17249050861) (lf 1071971067906097222) (lf 17249050861) (lf 17249050861))) (node (node (lf 123705863938201) (lf 12886310976) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557105825) (lf 16577151002) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846502) (lf 8707601881097975398432) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178761)) (node (node (lf 128104447402121) (lf 9150539907251877609496) (lf 128104447402121) (lf 128104447402121)) (node (lf 1941709) (lf 17181892736) (lf 1941709) (lf 1941709)) (node (lf 69826438324327) (lf 8191147092427720228900) (lf 69826438324327) (lf 69826438324327)) (lf 3293521))) (node (node (node (lf 7379454317793297612932) (lf 1008913529384468508) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515671) (lf 136352865026168) (lf 1515671) (lf 1515671)) (node (lf 15101288605) (lf 9445453616455050592264) (lf 15101288605) (lf 15101288605)) (node (lf 974951) (lf 999895880608301104) (lf 974951) (lf 974951))) (node (node (lf 120409073901723) (lf 1135032463510175844) (lf 120409073901723) (lf 120409073901723)) (node (lf 139101174472877) (lf 9150621006130030886998) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 9445471640749164757018) (lf 15504007331) (lf 15504007331)) (node (lf 141304358756543) (lf 8707908152260916215888) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 95119098552483) (lf 116561118134336) (lf 95119098552483) (lf 95119098552483)) (node (lf 1728707) (lf 1112496870838009888) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 8560081971703559094304) (lf 136904835916005) (lf 136904835916005)) (lf 3211553)) (node (node (lf 8560118009301034107016) (lf 810742501396086812) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 184724396580942) (lf 107764152582212) (lf 184724396580942) (lf 184724396580942)) (node (lf 70926084202605) (lf 1071946878650204196) (lf 70926084202605) (lf 70926084202605)) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 9371972895929856196636) (lf 1450033) (lf 1450033)) (node (lf 7852433477) (lf 130853897093190) (lf 7852433477) (lf 7852433477)) (node (lf 111225898279995991730552880) (lf 130853695766576) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 125357413204068) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 109963243290676) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 7231916385199915925512) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 1071960072789737532) (lf 8523833403) (lf 8523833403))) (node (node (lf 1548445) (lf 125354526933016) (lf 1548445) (lf 1548445)) (node (lf 8523341871) (lf 806229004821676040) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 8707709964190497603610) (lf 130307497681061) (lf 130307497681061)) (lf 70926889590881)) (node (node (lf 6912548903) (lf 136354475212896) (lf 6912548903) (lf 6912548903)) (node (lf 128107132035209) (lf 999897534573559844) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 1071944679626948640) (lf 16846266603) (lf 16846266603)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (node (lf 105564995961004) (lf 963880282695057448) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120885333) (lf 1112518865231642718) (lf 8120885333) (lf 8120885333)) (node (lf 2056371) (lf 13959299142) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519223940) (lf 954870336271843392) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1126004373065261234) (lf 9371954901322555981888) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371950412022486253726) (lf 936823494653034504) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658419772) (lf 8560289157077627813956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1318945) (lf 95668786282536) (lf 1318945) (lf 1318945)) (node (lf 35737953509409) (lf 999897532694511624) (lf 35737953509409) (lf 35737953509409)) (node (lf 9003074085041038983332) (lf 8560289133987883630618) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304224751809)) (node (node (lf 57727112224777) (lf 1008900884732313624) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695939) (lf 13959618640) (lf 1695939) (lf 1695939)) (node (lf 1135037413930598604) (lf 96768029491236) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3211591))) (node (node (node (lf 1188972292462395396) (lf 16644595832) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12416622757) (lf 837768498280611892) (lf 12416622757) (lf 12416622757)) (node (lf 8255135771) (lf 7674539163777948139528) (lf 8255135771) (lf 8255135771)) (node (lf 16980582645) (lf 140753058660456) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780631) (lf 1035945575126450262) (lf 10805780631) (lf 10805780631)) (node (lf 106115557187765) (lf 136352864600176) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025113761) (lf 9445795890026731372552) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104664527037) (lf 1071978764487606342) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1008911880453079196) (lf 15033794656) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197695665) (lf 135800021368858) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273498665) (lf 103364830920736) (lf 57731273498665) (lf 57731273498665)) (lf 3326217)) (node (node (lf 101716168319113) (lf 9371909843336049639448) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747535) (lf 135801497763888) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 7231970443788607258660) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3162463))) (node (node (node (lf 2195460) (lf 107212987826206) (lf 2195460) (lf 2195460)) (node (lf 1466519) (lf 1117009267364134996) (lf 1466519) (lf 1466519)) (node (lf 15101239501) (lf 7231862342004387381256) (lf 15101239501) (lf 15101239501)) (node (lf 2023655) (lf 1153018270220599344) (lf 2023655) (lf 2023655))) (node (node (lf 981886983952621714) (lf 1135033563021803622) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100905971869) (lf 1135030259722092640) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162520133) (lf 10335338522) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099734106302) (lf 9445795929609149972560) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229436579) (lf 126456722931776) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221259480481796) (lf 1112503467907874848) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915945) (lf 7231970441589584003104) (lf 136904835915945) (lf 136904835915945)) (lf 3227941)) (node (node (lf 130304812884133) (lf 7084333436405832597532) (lf 130304812884133) (lf 130304812884133)) (node (lf 184725470445649) (lf 1112511166905303108) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856913489) (lf 8707800041680603316260) (lf 62129856913489) (lf 62129856913489)) (lf 3244397)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 62126769446953) (lf 1134992876326748188) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443416773) (lf 999913472794427443) (lf 16443416773) (lf 16443416773)) (node (lf 1007715) (lf 114361826410556) (lf 1007715) (lf 1007715))) (node (node (lf 12147990675) (lf 138551552737404) (lf 12147990675) (lf 12147990675)) (node (lf 16711622837) (lf 109963645943866) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186958) (lf 8707655911099364409352) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980598971) (lf 8781713131959281877052) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805829787) (lf 139648178307096) (lf 10805829787) (lf 10805829787)) (node (lf 17114341567) (lf 738665109102297096) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132901) (lf 8191237158922709663770) (lf 130307766132901) (lf 130307766132901)) (lf 70926889394241)) (node (node (lf 11342766215) (lf 15301738596) (lf 11342766215) (lf 11342766215)) (node (lf 127556839309448) (lf 1112519960850972708) (lf 127556839309448) (lf 127556839309448)) (node (lf 1941613) (lf 8707800039481580060704) (lf 1941613) (lf 1941613)) (lf 3375425))) (node (node (node (lf 1105927) (lf 1597612) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 1117002670025932840) (lf 434227) (lf 434227)) (node (lf 8120885273) (lf 1112518865902731368) (lf 8120885273) (lf 8120885273)) (node (lf 9224480056518695862450) (lf 15972810822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671562903) (lf 1116999922857476160) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 1135012667536048192) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 8191291192222633558024) (lf 6510338081) (lf 6510338081)) (node (lf 17249050875) (lf 8781695121958818873412) (lf 17249050875) (lf 17249050875))) (node (node (lf 10625756967207516225564) (lf 126455112319016) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241696) (lf 1062947927477813256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 61029808136231) (lf 8781713113267584204826) (lf 61029808136231) (lf 61029808136231)) (lf 1157564759124410560)) (node (node (lf 89464347826474012186542088) (lf 864774698855563288) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925315) (lf 16577790056) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 122056797306916) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342663))) (node (node (node (lf 92919001325703) (lf 963877532842246168) (lf 92919001325703) (lf 92919001325703)) (node (lf 16443154597) (lf 1135009372222488634) (lf 16443154597) (lf 16443154597)) (node (lf 1794203) (lf 8781343808202534502408) (lf 1794203) (lf 1794203)) (node (lf 16980549861) (lf 882802288686039088) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458905) (lf 1026943873429831776) (lf 12416458905) (lf 12416458905)) (node (lf 103916399665325) (lf 9150548947436481200212) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248821409) (lf 7231844337501482516506) (lf 17248821409) (lf 17248821409)) (node (lf 2089087) (lf 1153049056546455622) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 17047060606) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 1071955127940530202) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66528037642341) (lf 122056528871456) (lf 66528037642341) (lf 66528037642341)) (lf 3260685)) (node (node (lf 128105521225897) (lf 8412426952121298173980) (lf 128105521225897) (lf 128105521225897)) (node (lf 14966989007) (lf 1112516663121346608) (lf 14966989007) (lf 14966989007)) (node (lf 140203773255855) (lf 8191237164420267802660) (lf 140203773255855) (lf 140203773255855)) (lf 3318163))) (node (node (node (lf 13892968583) (lf 878307491728326696) (lf 13892968583) (lf 13892968583)) (node (lf 1368215) (lf 1117015864433901664) (lf 1368215) (lf 1368215)) (node (lf 16980385949) (lf 8707601867903835865096) (lf 16980385949) (lf 16980385949)) (node (lf 141303956283625) (lf 8781587024572645507120) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093878299) (lf 139651063988336) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697948) (lf 1035953266137808996) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731139018789) (lf 130852219371546) (lf 57731139018789) (lf 57731139018789)) (node (lf 2105473) (lf 9445777922907221852254) (lf 2105473) (lf 2105473))) (node (node (lf 125906229469349) (lf 139650862661696) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172896167502018) (lf 1062947929088426016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474212521) (lf 8781496943784004911136) (lf 128108474212521) (lf 128108474212521)) (lf 3457321)) (node (node (lf 129754989961380) (lf 9297996768450533867548) (lf 129754989961380) (lf 129754989961380)) (node (lf 114912791199944) (lf 1071964475467087940) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129856716849) (lf 8707863092075386617892) (lf 62129856716849) (lf 62129856716849)) (lf 3285391))))) (node (node (node (node (node (lf 286727) (lf 3539313) (lf 286727) (lf 286727)) (node (lf 131403519221927) (lf 1135017067730141212) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 135803645329478) (lf 6107603027) (lf 6107603027)) (node (lf 70926084186161) (lf 103365904662576) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13825851550) (lf 1116999921246863400) (lf 13825851550) (lf 13825851550)) (node (lf 4362543157) (lf 138550008840304) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266031145116) (lf 9127378952) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 1153058410315284664) (lf 8781695110963702595632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805813403) (lf 92369177608216) (lf 10805813403) (lf 10805813403)) (node (lf 4362592303) (lf 1144040757645934694) (lf 4362592303) (lf 4362592303)) (node (lf 107598382910851810972958756) (lf 8191147086930162090010) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023808625) (lf 9445804950002544263272) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8412526040113757855906) (lf 16644636792) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504854511682) (lf 1112485875990003748) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129196200) (lf 8707745996286051516448) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 97318524526761) (lf 94569275195432) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839151175) (lf 1112518864292118608) (lf 5839151175) (lf 5839151175)) (node (lf 2007251) (lf 13153910852) (lf 2007251) (lf 2007251))) (node (node (lf 14295441541) (lf 1116999922052169780) (lf 14295441541) (lf 14295441541)) (node (lf 16711622825) (lf 954868681635692608) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 8781496930589865377800) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846119099) (lf 1071964470836248644) (lf 16846119099) (lf 16846119099))) (node (node (lf 122608365609119) (lf 117658213859356) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325167) (lf 882803942382665736) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 1044919782925189146) (lf 130307497435301) (lf 130307497435301)) (lf 141304359002361)) (node (node (lf 15503581351) (lf 16912449648) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 16577495108) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 8781650066171335786528) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178821))) (node (node (node (lf 1122439) (lf 1638595) (lf 1122439) (lf 1122439)) (node (lf 1466515) (lf 8486529186987256873000) (lf 1466515) (lf 1466515)) (node (lf 1549304248956272724) (lf 1071986465699643500) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131061) (lf 130855843250256) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 126457260564582) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 117661166862422) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 8707863076682223829000) (lf 6510223393) (lf 6510223393)) (node (lf 141304224719085) (lf 999913472794427462) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863954585) (lf 11678351406) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 1153057303420731400) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266394278) (lf 738678304516898848) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163)) (node (node (lf 128104447402149) (lf 1117002668952191000) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906513101) (lf 15972884590) (lf 15906513101) (lf 15906513101)) (node (lf 69826572574823) (lf 7231916400593078714404) (lf 69826572574823) (lf 69826572574823)) (lf 3211601))) (node (node (node (lf 756688309476966532) (lf 109964250284060) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515699) (lf 117661167353942) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 8560009900915381501960) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 8781532981377116962864) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 1035953271707844708) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557138589) (lf 9371954913417183887446) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772459235) (lf 738675005982015514) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985951) (lf 8707863116264642429008) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528894308389) (lf 12080513076) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 806241101060374560) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 792721500045443104) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277083)) (node (node (lf 8560081976655523119240) (lf 756690506821730332) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1958095) (lf 1112516663926652988) (lf 1958095) (lf 1958095)) (node (lf 1144045712428351662) (lf 999889283538534436) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 8486529180390187106332) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 135805256138822) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129454063665) (lf 122057602613296) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269907) (lf 107214464712756) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 109962840637486) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 129751499767816) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 8781532987974186729532) (lf 8523849851) (lf 8523849851))) (node (node (lf 12684894365) (lf 105563317338136) (lf 12684894365) (lf 12684894365)) (node (lf 4228341791) (lf 1144052852273938544) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425541) (lf 846761397039104026) (lf 128108474425541) (lf 128108474425541)) (lf 70927023743041)) (node (node (lf 8412526040113757855876) (lf 14362214486) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128107132035269) (lf 135800692457508) (lf 128107132035269) (lf 128107132035269)) (node (lf 8255283307) (lf 999887084515278880) (lf 8255283307) (lf 8255283307)) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 864788446912544936) (lf 7822284270745919422504) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 135254360342678) (lf 1153057308252569680) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023635) (lf 129755526299716) (lf 2023635) (lf 2023635))) (node (node (lf 954848893111255172) (lf 107214866874426) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11585104751532957909018) (lf 9298122889031309770816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194654) (lf 8707745983091911983112) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 68727732019261) (lf 8707800059272789360708) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14966579351) (lf 139648446742556) (lf 14966579351) (lf 14966579351)) (node (lf 35738221944865) (lf 936823494652878856) (lf 35738221944865) (lf 35738221944865)) (node (lf 8707908163813707907236) (lf 8707800036183045177370) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 141304358969537)) (node (node (lf 26940786663433) (lf 139654889193596) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679555) (lf 2023494) (lf 1679555) (lf 1679555)) (node (lf 139104127639725) (lf 8781713116566119088160) (lf 139104127639725) (lf 139104127639725)) (lf 3293509))) (node (node (node (lf 1368199) (lf 15302418532) (lf 1368199) (lf 1368199)) (node (lf 11363716799950966136882) (lf 9150620980841263448104) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 84671522357256) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 140752387571806) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 116561319690324) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 1117018065336205412) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821471) (lf 8781695088973470040072) (lf 17248821471) (lf 17248821471)) (node (lf 141304224653501) (lf 1153035862406725702) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123708011454621) (lf 1638572) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728433) (lf 1112492472388780058) (lf 141300197728433) (lf 141300197728433)) (node (lf 1908841) (lf 8781388857392947822624) (lf 1908841) (lf 1908841)) (lf 3211529)) (node (node (lf 101716705222821) (lf 8265105198911463276568) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695823) (lf 882803945067020336) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 8707655926492527198244) (lf 69826438291503) (lf 69826438291503)) (lf 3342673))) (node (node (node (lf 900812294652502150) (lf 107212853608476) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 2023609) (lf 963886880033259604) (lf 2023609) (lf 2023609)) (node (lf 16980336853) (lf 90169080578056) (lf 16980336853) (lf 16980336853)) (node (lf 974935) (lf 1044931877553094704) (lf 974935) (lf 974935))) (node (node (lf 837756402579759250) (lf 1144039662764933220) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472861) (lf 1117010363386036310) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772442787) (lf 96767358402586) (lf 15772442787) (lf 15772442787)) (node (lf 140204578824415) (lf 8781695128555888640080) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99517145063587) (lf 117660629778496) (lf 99517145063587) (lf 99517145063587)) (node (lf 1859779) (lf 98417028677664) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 8707655924293503942688) (lf 128108608659657) (lf 128108608659657)) (lf 3244321)) (node (node (lf 103915728511141) (lf 837764099160358940) (lf 103915728511141) (lf 103915728511141)) (node (lf 184725470322766) (lf 135802839941188) (lf 184725470322766) (lf 184725470322766)) (node (lf 62129856946257) (lf 1153011673150832676) (lf 62129856946257) (lf 62129856946257)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 35737416622121) (lf 1035913683719208988) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 135805658841158) (lf 14295916741) (lf 14295916741)) (node (lf 111225898279994892218925104) (lf 140749300564016) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10537345171) (lf 126456924831846) (lf 10537345171) (lf 10537345171)) (node (lf 12953526453) (lf 1144013269855240244) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 7674638242969750470664) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 8560289152679581302844) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302559) (lf 10201464856) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 1112473779482869768) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 8781496940485470027802) (lf 125909316706469) (lf 125909316706469)) (lf 70926889590849)) (node (node (lf 6912598055) (lf 138553498501216) (lf 6912598055) (lf 6912598055)) (node (lf 127557309112516) (lf 1044933530847346724) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040943843) (lf 1153009474127577120) (lf 16040943843) (lf 16040943843)) (lf 3522875))) (node (node (node (lf 1351813) (lf 13087506460) (lf 1351813) (lf 1351813)) (node (lf 105564995961000) (lf 1026930677478359080) (lf 105564995961000) (lf 105564995961000)) (node (lf 5839167513) (lf 1071978769118249054) (lf 5839167513) (lf 5839167513)) (node (lf 1859795) (lf 14898937926) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519273092) (lf 963877535526600768) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 9224227824150620029082) (lf 1035933474928508992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 999873890375745544) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619388) (lf 8707863109667572662340) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 35736342749209) (lf 105564391079976) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 1112511162878771208) (lf 70922862469153) (lf 70922862469153)) (node (lf 1892455) (lf 8707863086577828479002) (lf 1892455) (lf 1892455)) (lf 141304224555201)) (node (node (lf 57727649128457) (lf 94568201453592) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794255) (lf 16577593424) (lf 1794255) (lf 1794255)) (node (lf 1135037413930598572) (lf 107763145932836) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3227975))) (node (node (node (lf 9740061028098481635332) (lf 16913031292) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12685058213) (lf 864790096044884020) (lf 12685058213) (lf 12685058213)) (node (lf 1827035) (lf 8191047997842755108872) (lf 1827035) (lf 1827035)) (node (lf 16712114405) (lf 130857722298476) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893321) (lf 117660831318102) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187757) (lf 138551887888496) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490593) (lf 9445804897225986129928) (lf 141302345490593) (lf 141302345490593)) (node (lf 16980549821) (lf 1153043558988234822) (lf 16980549821) (lf 16980549821))) (node (node (lf 1008911880453079192) (lf 1409136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197695649) (lf 1112503467505221658) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642343) (lf 107762877497376) (lf 66528037642343) (lf 66528037642343)) (lf 3178765)) (node (node (lf 128105521160357) (lf 9150593950447406153752) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989319) (lf 1112503468981616688) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 846766894597242916) (lf 140203773485231) (lf 140203773485231)) (lf 3211615))) (node (node (node (lf 2195484) (lf 1144021518340046878) (lf 2195484) (lf 2195484)) (node (lf 1564839) (lf 117659287814230) (lf 1564839) (lf 1564839)) (node (lf 16980386005) (lf 738665110377365512) (lf 16980386005) (lf 16980386005)) (node (lf 2023639) (lf 8191291214212866113584) (lf 2023639) (lf 2023639))) (node (node (lf 1286173) (lf 1144040762276560998) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 1144037459111051360) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745951333) (lf 114359544709146) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099733975230) (lf 9445804936808404729936) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 12885819456) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910645915652) (lf 999897534305124384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608430249) (lf 846764695573987360) (lf 128108608430249) (lf 128108608430249)) (lf 3309861)) (node (node (lf 103365905588388) (lf 783712104586002460) (lf 103365905588388) (lf 103365905588388)) (node (lf 123709085573321) (lf 1044942877702815812) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913457) (lf 8781587017975575740452) (lf 62129856913457) (lf 62129856913457)) (lf 3309933)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 1369129474381430824) (lf 9298275991627431346204) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1745093) (lf 999913478498795600) (lf 1745093) (lf 1745093)) (node (lf 111830139851395718072385586) (lf 122058407919676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295670931) (lf 139651064365182) (lf 14295670931) (lf 14295670931)) (node (lf 12953526441) (lf 963880284305670208) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 8781442887394336833544) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816747) (lf 936856480001867844) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606352326811) (lf 11544002588) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325103) (lf 806234502379896840) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644037) (lf 8560172040397571784730) (lf 134705812644037) (lf 134705812644037)) (lf 70926621089889)) (node (node (lf 15503532199) (lf 136354743648356) (lf 15503532199) (lf 15503532199)) (node (lf 127557309112456) (lf 1153057305299779620) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129722712165) (lf 8781587015776552484896) (lf 62129722712165) (lf 62129722712165)) (lf 3408193))) (node (node (node (lf 1543577607) (lf 13087653934) (lf 1543577607) (lf 1543577607)) (node (lf 483379) (lf 8486457129393218813992) (lf 483379) (lf 483379)) (node (lf 8120967253) (lf 1071984266676387944) (lf 8120967253) (lf 8120967253)) (node (lf 2007157) (lf 17180917830) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 1135014321366990912) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 1144019866925006912) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 8560226073697495678984) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768189) (lf 9445777908613570691140) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10625756967207516209176) (lf 11275206696) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691421873) (lf 1112518859460280328) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214782563847118798886) (lf 9445795899922336022554) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157564759124213952)) (node (node (lf 89464347826477860678582280) (lf 9150449835259330035736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925339) (lf 15839158380) (lf 1925339) (lf 1925339)) (node (lf 1135037413527748780) (lf 127554355527716) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3162443))) (node (node (node (lf 110511187370119) (lf 1008913529116033048) (lf 110511187370119) (lf 110511187370119)) (node (lf 9002857885867424759972) (lf 1026926279700283456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070931) (lf 9445426594857286320136) (lf 14967070931) (lf 14967070931)) (node (lf 16980549845) (lf 7674728336952530599984) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393353) (lf 123158389456992) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 9150593983432754987092) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345375905) (lf 7674566195271317061658) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023726687) (lf 1071986461069115462) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15235063971) (lf 105564793733166) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 806234503990509600) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129454227497) (lf 127554087092256) (lf 62129454227497) (lf 62129454227497)) (lf 3293453)) (node (node (lf 128104984289417) (lf 6420223628153316507676) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040730831) (lf 1112519961656279088) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712696983758) (lf 8707745998485074772004) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3514795))) (node (node (node (lf 13892968607) (lf 1008913530189774888) (lf 13892968607) (lf 13892968607)) (node (lf 2023591) (lf 1144037462198173792) (lf 2023591) (lf 2023591)) (node (lf 16980287645) (lf 8781388844198808289288) (lf 16980287645) (lf 16980287645)) (node (lf 136905641238713) (lf 8560289146082511536176) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4093911069) (lf 1135043458626453624) (lf 4093911069) (lf 4093911069)) (node (lf 9298010295745849426076) (lf 9150621013826612281444) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328745918533) (lf 140747824168986) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841401) (lf 8781713150650979549278) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 99517413499013) (lf 14362935382) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 1112518861070893088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835670185) (lf 882793492593016864) (lf 136904835670185) (lf 136904835670185)) (lf 3522857)) (node (node (lf 1062952877965025444) (lf 9371783744745506291740) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 123159329751244) (lf 1112519962998456388) (lf 123159329751244) (lf 123159329751244)) (node (lf 70926084186217) (lf 8781650068370359042084) (lf 70926084186217) (lf 70926084186217)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p29962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a631885990a9217a2835c97d12e21c244bc5069865e088a833c4cd20cb0f141ff46cb824a1b2a40bc53707191b2e041804d09ae1bac80386ca8fdb205c3f6506389ae1bac39f506183aa037c033505f8a861a04141505d836e3cca405c80b0c3d416e29b8582a0b3005c0c447838ebe1d643ee881f0f061db4111813d20af080482ac117010d414e1b583931f9941461eb8e40a09f13cc2d150418dd641023a9c7fd0ea5413601684f90e89412e0698058a093046425e80d30275410639f873b05460d6c098821109620efc2f24fed805a3fb403a47518792410202dc80f0ea2016602d800100b141061b590410905411e20e84172071410e1b59042a08b107c2414355817a0d52821c0390709410620e841720753e8e33b8fa2a07f12ac217c677019210ba81ec19b04250ad612182b49f7f115c7df47738f361dca81dd03907813e8633b8fa0a07316642cb863c8d9704943655037865e04f281acfdb05061a043a15033831609541415031a05e3b341ed8ec6a05f0f541e98ed4a05b115c7fe8f89096140ae08884848d97135c365502989a23d961e48f64a04f1a7415a502586de18f2811c4bd01a604fa810c2a106b5407e06f8282a03b137c1ff501b81b601a280cc4db07fd405e10a901583f6255a809c4d907fd40461b583911f99403e20880b2a01b134c1ff500b8f361d82804c7fd0ee1401e257900588be400e33b842ea003131c1fa4fff88ae12c27fec6eb1ff7115c26784b09ff3132c1fa4ff78cbe1b6a7fac08f1ed53fce26283f49fe3011c0414fef81fe01da7f6c7610f361f3c1fa4feb804a01d27f4c3a71fb93f9e33b867309693f9633b867309551fbe3f783749fa73f4c1e883c9098a3aa27f1c02500a93f4e1e48fd28ecf1ff43b34fd39fa60f5425b83b1075a3f8c25886eb1c613f8e7e98125098e355a365c6eb09611afe35f86cb0c793f8632c853502b13f7e0d98f4e9fbb3f5403a4fd387923f4a7edc34906ae0a0a7ecc3af1faf091c12280209fab3c742d24f4d804a06dc7a64fd387a638aa7e8c7dd0f053f3e09284ac9f9b00e41e4841f06fd3f2e090812305053f260ca8f0a8fef1f743fb44b3854a038a257c4b3076e12ba7e3c3b9077e12b27e2c0c508593de633983231ef11bde33986f69f870b8c34e86da9f831a3c33587010b961b82159c24305653efe26884889f7b1ea43e34fbb805a3ee603a8fb787da3ed63b0879b0f9d3ece14e80ac85670c8415946878ce21a1a4ebc67113ad3ec603a875b00aa3e3640787508d1719c4345482b9f1a20aa3f9c81f0fe53cc63388f309f5f0aa479842ad847e039c1564fad847e0ab2416c82d10553eae0a783609f533e6c03a47a9903e1ea27d3c7630ead3e961b38f9d805a3e7403949d78afe275a7d1c0c91f4310242174f9f86ce01d47cec3731f371d843cd87b08f471e8c3d288288f13205c3c44793905a1e4a7ccc19f0a913e5e286863c9f2b3e141274f778ce20a9c7bb4f938ce215ec3424f918ce23dda792c3270bc51e3e054848484cb06e41328f250ef11d263a4878e849f08f41274f8f8ce61a5c3794f8d905a20423bec8050ef93e2e3d08815902e20527c4c6970db53e1e3be880510313e163c388129f0704ec7c0c759103e1db27bfc7490f453df633886571ef609ac34248098ce2196c14e86848e971d2c404861e9ef713942a4479f8f3e1e1e41287869ef31a8c37b47918e961e4413247e9905a1fa27bbc6550d09200e40288029eeb18d414143398f3a0ce27b9c2430ce61a8c31e425f8482097a155c23f05553dc63f4882d0ef13dbe34b86f49edb26e421f89b0835705740d54f6b88ba03c27b4c243056a18ac1414a3384861a7415c4a2f8ce2195c4e649cf84860aca29ac671139d14be5198a31086a28ba1b2c52f0c4a14d21b0c36504d20d827b3cabb16161c145864f658222107c2424f638cc614aa7b0c731063a1bda7afc2a503d53d76071812705050d56150814501c50d1e1aa834705051fbe3d785670e8f1d1c3f74f499e923d2c3fac7f50f57203c3d54f5b84ee0d727acc2a30d151f463d4881f0fa13d5e33889d7854e1a2a4e9c29f054a055a0f6c19f0a95079e0f3826b03d9273615386889397272c4e689d30866275a7aac2a90d15273e1548688939727244e784351395272621c843f13913d4e0d384e50a8d3d4632b86829e9f00ac7a6c07504421e063ac881f0f013d2e1b384f900520dd23a2c0750eb61d143d583749e9313e42d14f47852e0d7a7a2c3670a020dd27a1c3670a0200bc1ba4f418b220f0279fc0db015905ae017836706ea05ac3bbc7af0fba1dda79ec45f0c793cee2c885b89e730f841fe4f1b80563c6c03a4f37805e3cd60d88f3380860152798c6550d0d3cbe00b80111e5b077c0354f2b85420d8a3d9c81d0f653ca62f885a29e4f09943c28f25905a1e42791c1d100d53c861e38f1f87be0ff2050c3290d2e028206cc0d905051d8e40e87629e3b1fdc3ee875e9e3705a43ad8775901e1dd2201c3e10109100620083ad0805028633984a90e521bda04bc0970142008278cc675033e0a0a78bc3230d460ada78ac3e70111176e33985db14a3069c2a64a4f94a22c142af8a4e94a315442aa8a509e27154456a4f118aa2138c2824f0f818210b20e5c1dd03960a0a786c287057e0cea785c4e30a7d05e60b681790041) (ReplayFast.packedGroup 6 0x1f043eb511b86d60f2c1e05119853a1a1a88bc091081d445600d8188a22706c405bd0fd20a102c605b800f016144468179102a21f06c4886cfeb210e3f8a885c3cb0a26148c1bc89d3091616ac1e05109a10e01d2883d02d041a3fec09181211f96072c1a98236a20b1fac3ee8504a2070f342da90818da61b044e990810c79433e08e90cea2030c7c3ef505da1fa417287fc59103e216e279bcf3721fb421c7f550fb8a4e41ea87cc42912fd050602381410246048487bcf5d00cd43d61e690f38d9a16d2878c6fb0e7d43be21b838c8d4700ec293838486470c8c35186fa9f2f14647cb50ed875a0ee42dc50eb8106013414140d981c20362874c75700e5439e1c483730f661e9a872c4fd06e9438e28e85b8a1c3127c86fc7db0f7143763d9874ca1b7076403350d98dd612aa15bc6a7056d435e06180c70041169e35585a6a1ab1d343d98388a1a70034041502f82be40ba868c7fb0fd5433e08190bca19b18cc80150cb84120ad2864c15d0041431e20d863ca18b0d6411b501d82064072861c5170a5218f2860c539071542fe01981d100cd42f604780f0a1330d1484c50bb804a01ca83dc3c90072107c1c25077841a0212826c02d06e5037606a80dd050540be288854109e140b6106902787ce021a80ec08f015d3ff622c845b0a2e18f27e4c6a306460ad27aec1c903b60a0a3f7c3670fdd3c4e1f1902c9e1b02f47ae45e98c5617a2785c3d107dd27261b3904c8e8b0d9c3a2482587be4072411c3e32019207e3368fc8903b11144e4480f8cda3c2a29fc66d0a7d0dce1b3837286ef0d9c1bb437586ce0dd2157c23f055d19ee334867a8dc719ac37146e18cd61b821c3c369070d0e361b4838c87170da41c5480d8aa63c4a125c23d0495093611e824c84a308f4128438986d20e22405c3051e19201608190768fbf090c81347718fbe1dc23fec3e520f51f7e1e8902e8f4b0f8c7fe47978f4a1e5a3bfc7a50efd1f0640f87c08ed31f7c3b447e5900a1f923fdc82510151f8e41288228fbb20943f14795904a1e523ccc7dd0f311f4e3fe87d28f6f203c3db47bf903a1efa3eac81d0ff51f0e40e87d48c3f203430f43ab8f860eaa3e0c7c107551efe3df83aa9f8300d41c04faf8ce23eba18ac3151f813e6633a8f989f8b10347e24f6f8ce63dba7c9c2a71f253df62b68f7c9ef719d47bd4f618ce63d827aac6711ea93d463388f509eb319c47ac49cd8ce227327a9c6751ea507b633a81ec8de719cc37942bb84860aea15cc24305711bee33986fa8deb19cc37a440f86da103a344c6710d111a1633886848d0719c4341437f86d60dfa37cc6730df1152633a854894a319d4528454d8cea15322a2c6750a89151e33a85468a9719d42a544f186de13c21bec36b06f90e161b5838487070dac1c1438186d60e020b1c24502c53c3e33b8f0e885719dc215442d8cee10b2218c677086142d61b590b49ff70f9c7fd50b987c23fc2517c57b145d42de20884848fb71ff43ed50b580760f2420e8529070942ce36f8b0c93a7116c4e950b18cf2269284ec0db20e6076c0e48fcb213a054a857c3ad076e1212856c6ab090d42ae08e8f6b02aa0054049834506a60204854c20505051ffe3ee87fea14f143c28f863ca14b0f24851c36b073e0e027e6c36b1f993f3e1f2845709a23f3a850c3e7213f08342f1509d9f960d141158283009a020284dc11101b6056284ac0db212942661a9804aa12f00dc0c44745805a14043a2404b8092012a7e6c39f1f99012e0258282a12b425405745658a72159284ac01500cd3dc67b881b88feb1fd42d1508f886e014a846c11112451d8601687608f370dac7e647558f361d52844c67915951d8603980718ec21e6c3e783ee80df01bc0068070a0270f14809505180863f8a749c04320d90e8e1d18e1d202e0f443048e9283af075c14150318492063e0fd8187831e00440c34ffb809e083c0424cc1854202b2614c1290505274e22c863c8d9700b43a243a3a02e0e8c3659051202e0e8c3658e348ee340c41eb83d91dd11b2e1e883d30c123b4a1d1d017211a1dc480b86cb09ae0f3c0928083009a013c01e8ff108ae3ff47fd84ad1fce4224376842507b233046148ef3004a0a0c7ed860300ea274c0ab8eef0ec20aa481a879b0d560e8a365c771202e0f3c1e886cb21111dc680b8771211941060f082828ee30f3c3b890951ffa04b48208cdf81fe03f466f50418ee242541e78ffd042a133c8208131042a07ec84b891f129a255423f835b0542254422089088ee3405c1e8908e8ecb207c3b247538ea61dc284bc32f1ab5205e00d80b28ff316242c384e50a990e8e1d383a30ff21ef42d384f3102e160a33ec67d0e8542461cc8584a11b42341e89090a12b405c84483d107b2391a849c4190c79424672486071c89423e3048e3aa11b423476586111dc1423630386091d9d422e0fd818ea113422476583d51dbd42262f886091d9941ee231812d20f5421e3a78759903e1d6226ac4d507fd42160bd81e6a1070cdc712508186da0f0283fc36b00760e0282ec02520b941be021906e9e2f090c78b507d88ae121283dc0f120f300540415077823a3fd283ac6a10ded1e0601281b700ea1e041125019878a4062839c0470062019a15bc24306420ada838c759103e1d3c836506f804a41b60698052911b21e444882171119)) (q (ReplayFast.packedGroup 6 0x24b421f8928a4bb0f241c2525b8272496608b8f14a4af0f4492ac4c707d9494e01b80b324a3006c0c5524f89820fb2569c3c9006a0e1202dc05b0eb529a60d6805894c70f840414a57822a02c24f8c4a9014f0ca437c409b814e026c01049ef92ce25dc15f896a93db00ec1c242c593de0b144f682bf13e10b164f782c1058a295a51ccad3147a155c51c4a5d83e2482252dca6b14d215745364a5587a612e41f649ef93de29541648a5a8cfb1b2433e4a59a49e298c52c82bf14b9493e9278a5b058e295a927c2c305962952926c111083e00e405a524b8052014a924c02d00e924ee49d85631339491e08992458da2121a921c4f906e9490628689d2a28f00b48a34acb818a0082561c4b908522b0a4e3c95512a610e44ac49c58d1e483c35b87e3105d270e4e18acb138a10e44e34acb887a10ec56549c39586270c2228ac8a47f12e491ec3d307e548ee7de83eea34b191c8d246b98c9a0b3c12786b90e9220a27cfc8151001285e2ad8a1690431e4c4104ad38ac615645694adf805a3e7a56ec3bf076e2b6633a86730bbd272e01b80ac903b272c40e8ad9087610dc56f4ad995ba1104572481d8886207421e8ad8a37315bc7bd4acf806e02c4057824123712b3691d8acf159a158456a4acf8abe158c567523b947628f42ae8a36a473183c78543f987be0fe291bc58d07aa1efa91ac60907e148ce2f885a4891b1d6c3ac87ab0f8e0dcc1f68411096e121e24383b1091948c607c8076818f031c05e80689fab3f5403c522f820e3daa916c3d70852462287bc0db00620d141a68353224e012c04690f6a45704a48c75229823a020a913cfb507e142b601680750eb21f1c3ad87ab07620dcc1fa83ef082212dc8568fe8a44b010c1c452239f7a0dca910c02d00e5487e37c86f304d2273631186868b7f15fc4e645b78b6e0ecc2df521d8d2e12947b0521b894a3d843198f0ea43300847eb81a105051a6634c869b0781485e00680170319485610892138246021a908c36b07920f028e3c02b09f6471a365c3670d95483e34786e0a41b1c14185833c9f830f0c7e04f499e963d243d5920b874e1f241f752098b2216ea8fdc6970ded3d163ad87590f563d148fd8374a40f115c1f183c0a14b00ec8525205805601d2901c3d50bea0fba78dc4fb1e35480629c92008f2b43042fa8794a403159c3a387ba8f2b4744785477b8f2a1dea8ffc3290df546b620791aca3fb103c8944fc787723f1c25583290de947ee021874f0f6a014c02a838b05263dc28fcc5910b6947de3be878a8fbb06e43ee8504a3eb04940ab50ab820e42aa8e6c457239947ce1df85b8a3e33c443eec7dd0ef547be1df8484a3db19ec7c5833aa3b30f4401291d8a3d7131c8f4ce9323960fb28f3c45d01e543661f190d8823f040c08f90bca3cb19c42c151e387ca049404151e1824a05528efc6cd09ba12241df85b4a3bb18dc2cd51db8402021a8ecc07523a71d648e987c707d9475e2ca859323ab107486351d380861d5c3ad87b31f1a014c21d8388a3971d543e751c58d9a120a852c527214944ae1e88025238a44ac8e551d18f6e1f228e7cfb500e5472e021874f0f6a472a8e6c3e50959472e1c5855920a1472688b9038a38f168c78e8074a38b00948e1cf0b23833ed403a51bf824a40b28ded02d041a3f2c1a981cf045d46ee2c885e4a35319948d451b9811a0a0a8dbd18f044e02f483951b5800e01528d9c00520d945ae100916a8eef1ddc0b451b1a15246be0978082a35b44a42dc51ab88c2117c8cd43ab8f6e0eaa849c421212546a60c0825ea28b0e4c8a2515181e6454407851a783b2062a8d2c28d0cf5468e13e8212a3431224242865f0d3218f28cfc7e30d691d4e3a9813aa33b119c232919b8a26148c31e519988660e228cbc5210315463e02390a91eba463a8cac031083e41ec05780b50cca037c12f5193825204ac7ae91918506463e06f90729e53032421847d18b1a3ca2224c3730fa21122820c1cd2081463632e852ca2f7011c8bd9182a317023c010815d050604ac1048080a31303e42298119093e1f5c3ec87650f6e03a40028388a153020c8548084a30f083c1088282a30b10648945183808e42fa8c0c437027545fe097917d82620a0a8bdc083010a037c06b90a9864a42a2791c033008e3c8a206c40d200545e6085808f01e545de0129175a2da3a4a8b9ce93008643561eb842921a945c61e080f30d4a0ad28b7c457090545b63a78759217545ae08b8088a2d3148483d516782ea00828b2c2690265458e08c845301d145861f38082a2bf01340278282a1830f648604c29825630a28a9c08f217a03cc09591529ee306547b8881ea2bb168c2c583c0a2b7037c0255159802e062a843d0871d25455e19082b4a2ab0f3436984210915454e3ef848aa2a30c843ef514fa22e18f28a6c1b51e65452e14d80e2a29300b427c9147a25a01ca88cc65b223145161e5851b1f81436e01990daa28710a489a5141885214e4562513f853e079289ec0ad0cce02ba89dc12507ca3fc289cc3e71ff63f2c7f8513789ba122283bc3e720ed44d61ec8539070d44ce016913189fa44be03a912d9f360dd2895c75900e944a62ca85930c7942ce33c90b2a24f02b4057866704bd449606d90bea24710a41c4512193a618f42ca83c0a2230f9c2c8851d2221447e28d907aa23b) (ReplayFast.packedGroup 6 0xd3418053cf87620efc2dd53cd809e42a29e5c209010d4f160f8851d03a647940c3824127890fce1ea85f907e53e6e03c8f9b06e54f26104812301014f1687693c5040a082487593c786a6077411c53c5810a021c119804d0246072a9e1c0db20e54f061e883d3196d4efe0f99358a77b00b49ddd1c107dd4ee663585f918d94ede1ea83d11b294e461e686d927224d529dac04700624ece1cb806aa2430f3489053b1879a16d41df8482a6b70eb49ad53af87b248929d6c08f22a13ef67de924ea7570f4c9d4c4530f7d205e12b8817030e29a60678a68a74f1d6c7c687570f660f5c828855525154e9602190c0a3630f9402391b09e5b011c0188f2ca747090412182fea743091c12180f2a73f030c05e89caa73b020c09490a8a737045c36e84a0a0f3041c08e90791ed54e660ea8066a72f0f8480c5395811e042401b825701694e4e023901aa7230efc244538f89e61b2a9c6c12d1fe948f6260923ca5633fd408592b0889b19e4226538ba44e01ca9c4c07507aa01c29c3c3e5024a021a9c2c013003e06129c1c3e50111094e1298186a703199412f537f8c4618c429850eb9f9643aa9bec39d25314dee17d80eb0601479633a91e4a68b13f49a25379879a1b640898fbea6ef499c11c4b078a7217cc36f8b06a6eb19742985373869608e29b8c3e1072a4a629b7c0d720e54db636f89a8a6d700b47de8f0aa6d30e5c7914777805e1dda8c4c3d7231147b610e91eca1c30f5c87051df879a477a9b3c02920d94d961ca8f2c9f0b0a347c2412789ae049a971c71325c54a4e0129292a6c700bc8725361804e4392871c1f121c54d0e1ca8f2e89df13bc9a145e78636179a973c55125cd4a7e018929ea5c30a3497052a180664a82923c4dd248d48561f39214903f155440f47f58fea0dd29afc3e502620c9c04452df85d24b7a7d7c7331f5d4d760608fa0a05f165c8174fc58cee3f127c9c6571f254d6e1dc85baa6b31b642db535784ae061a9aac1f3259126be4d6897d0e2e26ba9a9cfbd07dd4b261e692c8a6a30d3411c4fbd9f7a0dd29a7d1190b054d361ee9318a6971b341e68488a6930cdc11153478db24cd29a2c3751f7a480a9a1c6a50b354d063e184a0a67f1bdc2f2533d8062036c80e4f259e4a177a99dc4572673134424252a3806e4a8a91dc60124753fd60858ff49f830e447e0524b8086492a99bc3d125154cd622e810d09154cce08280f0a66316442f1532f89fa451a996c4bd08520f5c24f501b8062406a995c6250cae4ca62a68584a64f0aa43435325824641023f7c5390fdd4c8e01a83931e594c860fb8f3aa63f14e44d0531d87aa495298dd08f07114c661e383fea62f0264010531588d60f02989c41115bd493e1e9924ea62344642c4530f807a41b2986c3c1204b0db4812530b8cb21a0a81dc36b082e11a481d530987aa17bc1f7507f871e148483f50cb88ce021c86592eaa60f178c2f083290b324c1625486f6a14700e4851411f88c6047a981c3cb20854c0602191228d470f2c1c7851b07010ade1e586a281db03b415b47778eee0dd297fc08f01e94bf6208904ca5f70f741ff52f9871e1e6a97bc40908554bd60a38068a5e716342f585a2a5e3180478552ef87863c7a976c04720ed4b06279907aa203011c85c92c1254d179e0a2926685c70b8c88045e18bce0ee42f04f85a5c23e148d252eb811e03ba891c3d7224517762eb85dd07814ba632486930b421ad2973c1970b92203a972c2950cf54b5e35a88210555209e35b92d7104d47b614785630c8e1c848f645bf8cb216fa971c6410ac619ea970c64704994b7e14b92dd8cc2097a96dc73505463cc2969c11325a54b6632a8682a5af1e24127479f864e1be2371c68f0dc50cf6126879f06794b5625b84aa86ef13cc2088376a5a71b4424452d189e6451a14ec65b05394b3e18d835e853b0a7434452cd853a196c12f52cb8c661bd2964c6d90b754b1e1b69264a58b213401052c38e4e3cc2960c32500d201ac06380df03360a0a093c6ed024e12c295fc2a505054af64eb8f5500cd4aee1758360a57301d43ac87c724c14ade36b863ca567115c1ee92b2a56b03e403952b3899a12c2958c12b011e45c2500c4cb1401472e02191cb1e1541660069058a29b009c8a652af87b24a2a956c4e50a894aae0888154a397472c02a52a987de472c7f152a7808e100a799c0431e66437486052a5808e076c0e48fcb01014a8e12b8184a54307140ae8184a53f023406b80b2a53b149428a863ca5370f940414fd387de3f4c1fa51f3876247ca1c1c03507054a661e383fca0ff0f0c83f529787aa0fba94ac591079a481c83a83c0a47748ec92150e1808610a48708388a52703fc03c529180520dca947c4c507d94a3627184f90b1e4344407528b80860e2a944c1b100a90fee26683faa50f0cdc93752858a26148c4e98482a16f0dcc07b90b6a507034c48841578106055c026804f1fb54a06204927f819210b293ec51d0b6d49ee04a840ea4f3034c4844fa79f4e01ca8e2c457099e471293bcfb51e150fce26283f2a4eb010c029527387b20e22938c01b002202ca40bc037102e0632538ca7d088629c2937c4c9027d49b609582b4a4d73edc039526981f24882933c2a106bd49960609002a4c709e413480e2924f24b44928435124d45660069158a4c30f542fe83eea4bf))) (q (q (ReplayFast.packedGroup 6 0xcbc92d906885a700dc12b917d022a023405a420f9c3a0cbc81882d283af095c08a942127f90386905802d291a038490581d7041e18442fe8f091c0648143ad8adf29063e342088eff100a44ec2688111248e34f4a3781ff13e63a72107c0e1005a50349dd40e1a41600b4070860915be4eec7f684111fd212dc355947481c3482ca4381d7005a083c308946d0eae1d6c3d98f8d0f560dd482684110c9e520c9e08dfd186a30cc78084dd248e044440280e103fe3a6469b8cc713e703f40d889f3088201629e0c54f2276523c2e0802d28663cdca48420fa416075c016807515be520c8e18fed0eb613142208f8d1da644eca47805903623702070c3e7008e44e47f8808501c21a0410741d7a416521c2a781d702ca00b41b8807515be1d5c3ad8759082a1ecc7c687ab0f8e0dd493093c10c12506c647942f1dbd4f060168adf08224eec7f684b7281a3fa4355947c83af00b4a4694030c22512c2e081650a9e00b403a8adf0eae1d6c20a87b31f1a1eac1ba9493005a01d43ad87ab06ea1d643e38f8d0eae1ecc56f841503ae50bc52a8ed283af331c9e081d6a92717040b2854f291e50bca48d4551dc1523ea2a8cd4a91b182403a93bb15be1d647f484110f8e1aac1fa84b728f9521e9059487139200b430493bb23862b7c2088fed098a0e8c9238edca90f521ca01d4691c75490e02393992271482e016940300ea1d643e38609238649841fa84c71b2a00b4a0180750eb21f1c30483f5098e470c9058d47280600b403a87590f8e18241fa84c5098e4eec1e991c30eb61eac9218b6f1b1e365c5b8818ea807500c6b0548b822a121aa41c3d303af12e47dd418f806e00b41ba84f30f4a04bc09881d727fa005c0c7540395be00b403a87590f8e10442639001249e3eec30883d11da60e8ca018ee0a487520c01680750eb61eac92187590f8e18248008d5ea9131b442704d7b81fa03e46bd5403822a500a922c1152489521e3078e50a90700b403a87590f8e520c3078da91db2521626383d11f75520e8008f0b1b255206720946519ed50e60469438a8ff0c5c16d87dea8fb0444243547b90561b2a9d4c3d72751519e6fb946719d151e62f886031ddd3e9e07c8fa7092137ce1b7815f004120ae28084f91be51fee5c88b932081167e0d3854a892303e48b144518cba14ca203c82b0dc1011630085ef005a0d9c365807515be3eec27f84f50b3e1d5c3df87b3080e114424887fb07120e1c3f580450a7d51de1ea93bca47700b491d4f4587a23d12a3ac3a30226121aa37ccd318fa51bc9305473807a518aa38cf0b28df3ed4902546da40a3702a35c297050551a601691c2a8cf1634a32c3db2751518e1f281250111505e2f79416a8c30954058545fa47e51768e89122a8b70dc4a2cc047072e406a257c6770ce612baa2bc1e12271515609287a48cfb00dc7ec420f841e08441f381211fb640d40ac87410cfa120435e84730bae4c32a29c2a30b0548be08e922ea8a31f2491f544f86e20e5a9ccc03301c24e62a26c31906b9512e1b8941b8066011c06d941aa83b0c641094455874a1154a0e838aa8931ecc980544786623682a22c1171fe9510e3b29162a88346d46dd528d86ce1ecc3df928d07151f062c683d90f8146d60148f430a0206c43d887770eaa46d28bec03722fa4fb2a1fc9771352494618e86f880ab014c02a80cf035a494a8bed25101c5063e8be825524a2063a7a4c6011e9150f635282b8a3d3131c01483d123d150ee3e387a925221f247c687c50f660f449128437249550e60478132a86f00a47494a37874228daa1ace931b7150cea178deaa863057c278525b8402496aa17c3d100864a2c02a81af2209496601e9258a85b16342d2542b87a2321aa14c4cf0905509e64587fd189d5096817863ca847007c0c55421803602d2a0fc0b500360632882c4e3220a14fa905c609241550763fd87eb103d494608a825706e60dd420884f327da02d41529250a30f0cbc07d9037088204e28bed1871e2a06ac8be4ae985e2062a4ecc9d9160210f45744cd99a96353c66c858d27521f1491f51a384f2468aa0dc06921b60e5aa0cc6eb099e1d02a0bc50127e9505612082450315504e1e883d31cd9504612382410165503e2fe8852a81b0f541e88edea81717d498f540986e20e5c4c254078482091431486390a56062aa02c03101ae023405753498c224d22a01c6d1099e121a868c2770265203e1c38389000201141ba8373101e193c20990d0a7e3108431e53eb821203ca830d3eb20c24fc2a00c42927c54ffe05e8282a7fb062c0c4825703f5033606b808d01994fee08c9036a7f3045424253f798523fd2905cf43005e14043d5920b0fe94fd62c687f4a7e718042f78e869d1318043028e88a7e34dbc09953ef863e084a9f5c033008e04bc9f550618066011c8308c28a7db095c52b53eba0c20a0a81bc0fb206d4fa610881311e294f9e19b84c3027948de91b87c483af071c0eb53e588ba122a0d5c54303554f8e08c8453093d4f86047810913954bfe23192fea7bf14042d151a1a3420f029eec0ff02794ac622e92b0a2f311748bc53db866604f29ecc04700663f5a8b3c047073944561048087063608d20c1c18322cd003e0079114a7af4e8407980952251266e4cd899d0aae267a8d7c04d235d4f5678a801501e94f4e1cd8846a7a3) (ReplayFast.packedGroup 6 0x15b41b88c1d25da4da4016882b1fd2391a60ec7f10ada307410683e71ff64854a3d8d2b0bfe309461190eb06a6073c11b4d2b8ada1fc460e947b1c86322427c8ffb1e961ebc3fb8bb7176616a47cd91bc983b1fc4723856d0fe200b47f484f91c85270e3588fec8fe315b430294088fab48dc72345d187c248922d2c5ed26d915b637e83711faa074c2d2820d07ce40b4976921524164e1c11b8121028a0ecc2cc8353029210c437b83ff0bc20e6484c856d138516969cb85a50c0a17b472345a58dfa00b42d283751fd21fd43d787ab074e1fdc3e490b72446454c72345a59faa0dc4a0d84f31faa1bf41b892330b4a46048c38e468b4b3f540e98c1d06e21bf42799233005a1634a3b8e1d0d62169469587f107b61b7c3ea85d10a6e4242695c80502b234ac7a48e1ca467074c8f1800d002e0e64988818aa44b0834816920b07663c7c1ff8149260e15dc11b520b841a4e1c90a92249fab4e5c37e802d06e2482c97683991faa14049198605246f2edc5d99106a46708349c3921507ce1fd42c5922595b2179488386350ded3f567ea8b931722441a911cee90c0a131482d520ba2fa00b47f4850122dd461e1e993bca3033a74774517d8e8a370a8b7c4131b75454e25f83eaa16f134485b512d83be4f0a85fd15306ce42fc896930119d21ed422987c0a2a737c46f3912da8764c2285fcde71bca339c2299056a16f478c7e7812508ae0f949c3804d200612c410492caa15b140427c8e00a13316142c491e50a861a1c3148282a12b17ac2f68ef0a127426485f508f8ce61782834c50109f236fa82dc5a3074e0faa82bd237261141567fa8d30a06300c408890949fdb17b4a164fe98bda4fd27eac60513093e6e35881ef1c393d263588f4581fa3f5274ec6051ceb13147f64c1d869a30726e9c4f3225d1d0633886730e8105660f7935681b303640ac4dd182b202f40aa4d73873a31526a8c58d0bde169265ec58d0bde168a65ac74518dd315626f84009843488c1f74c1d83de08e25dac4e50cba1622272c5890b0e13942994bb1805a3d125b4c02d0eb21ea485b807896cf069490c438d876a0ebc1ff4055882200b46a88d970086414402981ad086e01541c6911920b50fe61e284d907f12cce07c811927cd2cbe01684830912104407b8f9a8cdb19ac33685d093e711740868488901f095c9f04799821611748a9479780864c6a2c7ccc91d26369a27ac10b27c9063e1e284cd22dd0386070818f1c2511567da90ba87470eb424541c58c0a3fca0c7c18f038a1d14070802d15be520c20984111b9a374422b83a302221344a2a848509ea374a1d1c1c5031e03842c7418f838a0e8c01680750eb61eac7c68adf0826520c7a480e108aa1314220924b031e39b21d1c0e1038a0e8c2c78745290631c489d8dcc8d5f17bc9fa458f8e8a350ca428dc8874703841b883a32836320227ac6052159115601680750eb61eac0e28413139203847f68fbb0c0a0f440c794128747071407083a3290635ac2638415a8263eea1d1c02d038a104c03a875b0f5627241d184c71fda3eec30283d1031f03845ea8bd31cde39cc0c78e74874703841d18d66882717bc9c443a3838a03844e48d6d16ce2da401680750eb21f1c3ad87ab07a2470c94785ef1ae6063c6b842d3811e45e49ca8df30562424a0ebc07909e644b20e2ce0d01c3038472282d301c20714a20874518f107160708e35038a20142c78feb0eb63e343ab87b301c21e5c36584f509e62b7c2098415082200dc35785c1260241440218c1d184234ac0d681af08aa075c1d1928c8b1f1abc3cb82d3038a038465e8b2f1666170401680750d9627243ab875b09ea1eac4028c55196a1ecc1b383d708524ea42c7880e8d5f03841698797038a322401680750eae1ecc35783a71f9e10949128e348d5f00b403a875b1f1a1d5c3d9875f0fee2b7c20886cb09e651543578fcf0d5610942d286070f323b3a3cbc0e10f2e391a3ccd22500860e8c12b80548f2f0714070802d06ce16343cb80750eae2014a4047978b1a0714016807515be1d7c20887f724661aac357c4d128f90b4e1698e9c8c3f0334204c42b0c4e1024a02929f021e097a169c1c501c21b2c280802d00ea1d5c89d8367289620ac5c88b931be220149e1945728cd071607081c51c89016e0d8805b2409071636580e10a0236ec0e28adf082200b403a875b0f560dc41cc894f05a607ea27fd3af0086423a0e2c1c50d950b468969204841f0454a0241c581c207147224203875a0edc1f290af2912122a0eac4332301071607081c50a0236ea0e2c6cb01c2356c56f802d1d3a01d43ae90090ebe1e647e887f70eae13d427f84f909e6071401980e106ce10442098e4303b24ff4122815d1c8e2edc5d88bb50b1a17c40eb92331c3a07ec07f832f20d21abc0c382010406187c12482550f2e0b449fb82af2902461c1f29054838b1b2c0708d5b005a3a7403a875d20121d7c3cc8fd109f213cc0708adf082227cc2d081c503b240c410741c588220f9c0198c25184645f40d681d5038a4fdc69680f91fd23874197918720ae087a8bec1d7041f387407f820e93e72b7c208802d00ea1d74804875f1fa213e4279804701c2390c8188e1d065e41a44f9820108823c5408b93dca06300cc0ec81d69fd34fb408a806512453a760708e449d330ecc2f249f381fe)) (q (ReplayFast.packedGroup 6 0xb41e2901307fe133462880790eb61eac1ba837309e610448f289c31752021c7a4840298a303e407f8c5126261e6212ac03704724454933835f04aa0614938801b08f202b259cc59d007e32d42b68fd516722cec0f7802d06e2045419681cf03864fdc62c80f900f21d6c3d58f9b86ea0dcc27984111f353f5665a81d316e13e6e01b81ef04ae0454a0f456d807e15b27b5c1cb046532d601f8cb49e970f846f7403f939200fa7a4c04f046e0c6c5d64def878a37461ce83fc80ab479402a4dc59aee160c528836f09d60f026bbcf310d0e19642454ba9841208140e991e5006e2eb40418ba908f2042c099808d017a37cc9298a51269d2eb601b9415002e01348194ba983a600dca0a81590412479403d8ba9215204cc12a845d011e508c8b84ba9806e074c136808d273e37cc12b911914a20d7c40bc583030208e2340c34b046d00fe01f8681008638e2340c02d00ea1d6c7c693670d0101566b9818a807f04bc6e286cb09e6074c01680750eb63e3456f8411042a00dc40b805507c200b403a875d20121d6c7c687451d2641b401e8083022e386c5d48bad007d163e2d0898880ab04bc1f086cb09e6479456f8411008a270c01680750eb63e343ab87b300aa163a4e1c20d1ff641dc0438237002a01341aa831b1ae602ca02acadf005a01d43ad8f8d0eae1ecc3af87f70d9613cc3a289c3202601522c7cd952602419c2c749c389fe270c6bb4dc5825e01141f08dc5005a01d43ad8f8d0e8a50d26e2c02d00ea1d5c3d987451a8e4c048338d4a9ae70904a354bb1a0e201ca097c9c9176204bc7214bb1825e2ec4022802d191a13e46318fbd229203dc07c9426976304bc0168075042a3e6c4e48bb11c71205e0f788169a572724340c0451abd0cb601b825702b24a8c00d815f1ec602d2132c0f919f504be0978c890d0204bc01680750eb63e347498e348083391c2c69480807f03fc0699367209604e401f8041051e0cb41324cc381a6132407c8c7982763e040394c55821a3daa3d7c7451a911a063d7812f825e1a04a1585d096e34e3c0ac4681825e15b60228c62825f1d140168413042a153c03a8bb116e21d643e3856d249e04bc0e98c55041a1b2c2798037282a47940d583e7005a01d43ac87c70ada1d6c7c6837107321624340930f01111a0601680750eb21f1c9278e3f1c6e1a048bf4c55805a01d410a854f08262ec471e412f9bda379c62a8def0dd617842a187a5171a2e3c098812f05060d1c340941896e300b403a82150a9e104c5d88745008a351c0e98b708357013c0d54b7196e22dbc01684131b2a01d43ac87c70eb63e343ab87b30d9613cc56f874506e2520c0e2839900aa363c2c285890f4a04c4097905e98ab08348be4bc7841a358a5e1cfbd1c992c4e37f8f848fab0d3c11a47af808a356a2e8c4c71f7515b63028ff881b31b74835870b0e222652022c371008a011c2e880d9254e15b40e88033276515b602280d9254e17449769091178a2f2495293c281b31744022837101b23c8c9cb839681b3174402292ed272e42442b68bc901b115b62e8804525da424472340d98ada011497685d10faa0d641028047279200b41f49091215a0dd43d787b10f561fdc80587c91ca601e430080f720b62f1425b80d88fab00b472c87f51ca9174689680448477047407a40939b8a3964a0b8e48808b0dc4049820d07ce3fec90a9387008a08ec60e83b30bc617942a486311ae61bda11dc045012641dc01e820d047643140d6802d1f622724646423b808a15b46498e3f1caa44ac72440458126083402285d118aa2094862857707664282022c09320ee00f41068ffb205a16740168371008a43140d681d303ba2f0c7d88b20808b024c1f3820d270e48542b6920b0b321bdc2f08675220e08ec60c8c2d18762c4c1e8804481274e5c0498f49012615b43ea8c7903a6431472c4bc38732330a3eacc790ada024c72c8dd10ee21f547268e3d17862f1c022c045230d31e68be8093a72e024c69547a78f664aba049d39701261e9c0e990c518f11e9e04993870b3a1e9c1ac823503fa3f540438081076e00549998f4a9dd751943e24cc3824604847e58f190c4218b433885330b011e9e2b6802d1fda14047a186af0f4e330c77594491d9d024e9cb80931a573e6c69547f58b1a13e42f587f49a5732246958e42a1231b2c01684131055024e9cb809303a608141b88c791f3642445db8bb3040a3f2c1ac84dd2555424613790949ba30d640e9802d06e2478c09284d7001a1d040aa909101ee075ca0a4c798ada3e6c7244093a72e15b401683711ba2089c11480930a021abc5d98e49176e42447a584dd2155024e6e88229044e0824102856d06e23fb47cd8b91172631e4848909901260a0a84ccb9306e2425634083990ff14246104820507ca135c8fa90eb07320aa43fc4fed9f3637e26e8c2090ada00b47f685011e861abc3d88bb31c922edc8058359047201e40e584dd01ee37427f6c3711fda01348f1839914d6024c2f78c78812742fc049922e9fdb08241028f9b17222e4c9e382829fab04747a54f9b8bde51da7a5c58d005a0d9c8b785011e861abca4087a69e9332447238e531e961eac3e486011e1638f2695c02d09f20dd43d587c90f4e1ecc98493a51c69308e0d692a8983b0e7478f456da72e15b23f8c6fd212a17fc777456d8fe2) (ReplayFast.packedGroup 6 0x1e21f5c457079a133c81543cf82b64dbc83980df07d60d3e0f98239069e13841e743eb841208147ba8031008e0ad48bc83ea80ff0edc03f80f487d704cc04183b51fae2d9414143cf879a1b6471041ed879a0f042d78b2e82b707b40ad9183019e011c04283e5075a0f3c020802d1ac217447658ee7097a10a48c484491a5e10449ca879883db011c0ad808507720eb4063837121c60e5a0adc371018e2f0c0ad416b83e61f520adc047010a0f3c020815b02d61744722416ba0e6037c023808507ca0dc49da936f08620ed40188fd707720edc1d68081005a08cc11b81f306360d7c099808f00423ea40b5415b8082358483980df008e02141f28371276a4dbc21883b500623f5c1dc83b7075a0f3c04080c7008200b49768051042a08cc11b81f306360d7c099808f004205ac3d8900b00f2056c6ad416b86ea0dcc27984110b6a479420786c70d7630a40b0863c82b7056c04786fd0a9e03dc9d680f303da16d41918191034613cc2bc83750e761eac25b87c907d635043bb816b051206fc35c877f1036201c8d286131612171c5884bc383be0e5a4c0c0bd026507b60948f6901e5031e023901b018d041607a80f1020a0ad2063cf2d008e4bb4063820920b607b45e18983130a15442ab8981145e261a5e1c031108e01a47eb80d7177a3d723f7c0d700d1031e7968f2306e2011c976808501020f9482f93b5035a076c0e481ed0fde41c45e18031018e10c44bf907d1bfe10a46f6507d8bea26125e1c02d268a13f45e150719c722ef47258bbb098e10a4614918919f51fbe6af80310fde031c6a38d4b1a9e10c48a0505fa5da3cb4023808507ca02041b88e43276a07b401880c7086238d472391411c81416e796837127691fbe01684fd1ac635642fa87eea0671b644f9502b8d9a2cba7fcc6c5256d0b6607a80f105b20b8411c477b8ef606fa7bac62b1ee93fa6023845d1fd13fb6240869907821b6c312859a9fd303cc9d082b50c5642a2568c419012202ba51cca3915aa2b442ad8a3a9af7336c07e8d549a2b0f348154ce39af6345407f8ce29fab0bc405941c3839e070c1414fbd86ea13cc2db4f4987a20fb27a1c00522453b5690c81a505053a5e36684dd276138862db93cf1c0316f42444d2ba2463a5a68bc0fd00f133662db85b91e7608e4119859325b629442c14cb5879a455424586c1229d316625f8fba98a3115c088933886430f348bc8ff506424efc15a87df0b2a16d260bc4cd26992fae1e891d2976b0efc2454b7181b6424c87b482b8082323a3fac7c724a916f607b92d08a031b649df9355279e164c8aa853089f3133483e43a3a3e646b2101c4f31f7904be16f80b481271b641e685bc808300b4097809304064bb495390b907c208241d1804109f21fd41ba87b1201601e407c80ff1a2e2fa45f5922a80830e8c0978203254e082410290b90082024c022802d0062388407f80790eb61eac1ba8f4309e636fc0e89415177a4182101c041012604bc022802d06e24bb42808e1d040603fc03c875b0f560dd49b4882a8a0304bc9768041005a0dc44e4874508264da4700406f806201ac8ad806e87470104695432d967208cc11c8319068e499a020c12f065a00cc0ef802d0a02024c1d1804726ca387407f80790eb61eac1ba84f3282a0dcc20887572306037c976836723ca45ec8d883ad0f3201023e0d1190d0e195c0c547af8506082c11b86af863a1792280d38f008a04bc1d1832d0066077c6ad8395268610042c4818b09b244621d1c12f065a00cc0ef802d074601d436584130eb213cc3e39415249e460c06f925725da3b5460b91b0874704bc02292ed1ac604bc19681df0a0200cc01686af09e650542f78045025e460c06f83a3247e2d948d88d5c874700b4022812f06ce1f1c3ac87f30f521f0403c8d5106e6113c07b86ab08222d941d1917a8a0301146ac432d825e011c97681df012600b41b3803126de41cc9b280df065a140470e80ff00f21d5c3ad87ab06e63d0c2088b93172242a48d883ad1be21e64a334501805a1d1420994851bd90cb602287af025e41cc06f80cf26de024c022859d005a0cb428086af178e270e0fe8232865b011409792ed276e011c049802d06ce2d7c5b08d4f1a8e42a48d885ef075a352c66c84b90852112420887988417081c10540938b3a04bc196809303a2075a196c6cb012641a2101cd9b0fea367a049c12f0126077c5b84093805a04bc19689c304060dd43d8900b00f203e404981df008e00c4839936501be2ecc67b8bb722f24fdc16b8205046d024e0ef804725da00c49b28e471fd208e41a78092840714044e1832d025e077c0238045005a00c49b7907326ca379406780df17222e4c85491b11be212f42149189089233a4208810904052e7608a820293870cb409781df005a1d1403a86cb08261d6427987c7249e05649768b9d173637fc2b6d1b107ca09b4134918e865b0114097832d03de270a196c12f03be4bb4022859d005a0dc43a28d4f082635241ca856c83af07bc0168371065a056407b81d68b1f042485e456d880201bc2b6858e975319d433885868b1f1b2c2c7898496730904122818493872d8c5b2918303a2095c9b780df25420a0c10482328adb3ebc5da420b84160a0a097c9c9007e04bc6464055809a0c6c02a412f825e00fc59c8cb50ada011401b81d307c2)))) (q (q (q (ReplayFast.packedGroup 6 0x25c02392ed094201fc2e78bfc80ff01fc2508141a5da38f203fc56d09424bb47268d3502821284976807f02d6353c6ee8cea82d701fc69a92ed1a562e642b687710282011c99184a1085237a46d58ce5178e114c25c804725da020408b849f0fae1f6c3ac87cb0ece48fc6be86b90c0205ac6d74de9885212e4976918919f901fe0238d2b1732050403f4d359a562e6497684a11c8d34ae250861f812e4bb471844a1812e011c30f84a09a23011c30fcba50b9f0dac01a8fd6894305042e7856d1c6e05042e7861f03b634442508d588ecf03f469544a1808e4c8c67a84c10942000c01584911bd21d9c3e592029a2305042e781db0282173c5cecb991c691286229811901f20f6c7d3807300161d5c3ac87c327561f1c25085c52479187e0a080470c3e01fc0ed461fa54e42e4102919283b7025c71341418ada00c402393c9278642747ae81db0282187a2e7cb9d0b9e15b46ae45cf8ada0f6479680470b9e4c8c5cc8b9d1a6a388490187c70f8a1d643d990c1000201cc07c80ff1e863442710c5cf17322e746fdc56d1c8134d66d18ee51bf634d4263802b01f249aa695c02b00f12e762e78f2d1a5614e4247804726464bb420f907b255a3f640ed8b9d27024a7c2188e209fb3011c9b7815b82b602046afc20504121402695c0472646357c2478b99008e4c8c1ec8e43249e1f1c3e287590f6634ac7a1cf4303b62e765cc8047083e04545ce940521513d0e5cc804720e64dbc06f90a9173b107c5ce4d2b9b8a01dc00080ff1a553cb62e78047173201fe03f907326de037c8548bc3875a107c5ce87988b9f00c404b80470b9e4a9c85c83e126ca08141048117231e464c4038e2d1c56355c5e18cf280ff07240ed8031008e023c614939d01020ed41db807f0412008485e8163021218c415a45cf808e1fbc04283e5012e173c6ab8e2b1c5233cc6eec4c12459173e02387ef010a0f940408f29022e0ed41ec8031012e023c095812900423d7428081a31e5a35146ed8ddd098210a492a8961131a1f142e787c309453cb61ec802b1e591fbe0188047040a082428081df1eba0e5c3f74f2d812e355c6e28e289c4310a44c645c3870e170c91f4ded8cf22bca5e1c45317852c462fa8b11228537163fa80749af717d45844bc388524cb486f9134973300d41c8910096231edca284b0987aa2c169dd80011e164744860488f911e059c44a4aed8c661b6a060c0c1086129062708af68feb1d643fa47d983e64dca0adc15b026503ee214811927c6114c07d87d70fb21d943db8f4301d120762668132900f0f948d747d594822bac2b18aec8f5b0dbc1d783bd0b764dd42dc477f8a72113633c85f316090956151881c82b7011c1048081063608da04bc097272e056a0f6c5bb0b6e164c29841d7897a48b20adc09707c2404c1e28449254e082410290b903da056c8c181d1017a037c0eb8f75056a45e40998457099a3f94597917b0c521b6a0adc09707c2404c1e292a70412081485c92ed02b6045412a80bd01be3dd437a844d08ae133425586139f421212226c09706e211241f0901304aa3d5485c80bd02b604540f6836500624a9c10482050082011ca1c813308ba4e848c7862d187a2e64625816309fa19e4475802084ab056c08a8097254e00c41e2820907c242e41ff84cd28724c4c057415ba5da010404b92a703da0f8480983c50412081485c81fd02b602f406f8f75056a1bd48bc8ce30266115c26684ab165e247c9638fec82b700c40f68097078a1124953820907c242e4020802d20e6076c1ff84cd2872449c07b80790eb61eac0ad41ed812e0f84809837108924a9c10490b9005a4c6460b84b7006207b48c181d103e22ce48bd80cf017a09540998f9b272a1eb420887d3177a11345e641eda1724a9c1048c1728720f8498c844903da184c05e80df0266042c7f44613806241cc0ed8227224e184c23c80b288930e5479640c78d821b4c2d7930c812f025c9e183711786031a0adc4491b81025e04b815b04120814063804106e20e5c5e08bbf03be14069b7919088934d8c72843cf96fa2dfc141434f822a4e4204bc15b06e20f3c04b41ed83e6140204bc097289e031a04bc1df012e112404b81df02b6082483981ed04720fac93341ed8062011c1f2808303be07b40ad8209005a01d43ad87ab06ea13cc8f291b71fb20fac9768209040a0f948d781df20e6037c7ba86f508ae033c0238083022e00b403a875b0eba1eac804837509e647946e291b701ee18ec09d900325a9025e0ef834f03be056c1048205008e00c49b7907301be3dd415a809722f208e4099926701061b349ad4097879a45e40998083076a0edc7eb82830c5a47940b185b3012e026c24543cf83a20f3a3bbc5950de91ae62fa860b1b6507b60638371178607b2280c1150a01184e9c092dd0b6d0f3e0f880331672460c1048205276a4dbc06f851d23ca0a0a0f6c3cf03da112602383e5010604b40ad8209018e0dc422b83970db20f340f9802d19b24d54279859506ea0aec3d8900b00f203dc17f848b015241ca0f6c371276a0f3c0ad820920e60fac9bb92ed041208141f291af008e020c096907301be3dd41f586f508ae11240f692c70955112683980df25da11241e685b308fa3712224c031079a011c0418209005a11241ba84f323ca16d48db83bd1fad11263d8900b1af6) (ReplayFast.packedGroup 6 0x51c45f64fc184e625a474f821504e2084c2c883cd0b6a13cc7d48fbd04022d8c133824304820d8c17e80f700ee1d7c7e8934918024dac60c4fbd9d3e183c5dd896904e63a7c10a827104261644308860f1f7a310c36792c903ea2d8c7d48bed17121fd61e887f52409310e6218c010db23ea27dece9f04e625a410a827104261644133824304823ef41b183cd0db216f62da85bd05f93ef61398e9f042a09c410982d192d21b3c2c883cd259216d40fa84f305a20f44246c02d228e01d407b848c85a32e3401682d09f530f2c28d85b4986f183c7ef4ba3a49e0fac61b49699d3e2d8c5d1832f042a09c4133835b12d225dc30886cd17953d0e01d81f51e853e76197884492d3090c120896512d20b1c4bd4b9b968206c45cd4f9b965606c45c64f2d80723cb2791c1151e453d0e12282410a4e0632799c2450482465a74fcb6317423a7c01c807f04ce09d40718f2d883e50425e3c3d1178d3c8e36c93a29d3f2e845d28e9f23d22eaa5d8c0251f4e03e40028bb09d3f01fc5904e21841a0f9c99845cf808e173a6fdc10d1abd37a623c8d5e9bbb045417e4d7d81c602b26afc45d2741339659285fd16812ce6057829b0169115628c912087df0d3c6728b39173a01fc22a85ef07aa01049c683ef1a312ce6672834f0bde01fc2808cb7247a1f1c3f98b3900fe140422ac04119510fbe1f780f908a9002e07c800a99cb0d3c71a45a789e6169c24147538ea601623b1c5170b35002e3b194650016458a158c08f05624faa666c34b0d0d151e27585469947199431e4bc98a4233321a7c07f007e318c8ec834e8a030094209434f9ab600fe1a7803f00fe14047e683d900fe41ec279851b24aa1f1c3f98cbd191d15b608a848a869f01fc1a78501007e0f642b68d7b195915b60168fbb2776132c26085f5179233441f58cc4869f01fc01f850119ca0f646af834f16522c9c2b68ca0869f3eec25b84cb09820d3c71283eb1945357e1ec8d3581fe1fd403b4d2b8a324902672cce51a3701fc6474ce580fe338e0208c84984f45fc9e582828a03140401fc3d9178e00fa0acd11f1f9900fe03f803f184e3f340ac816b1b75309e70e87b181fe45da01fc03f1c51187e08a86d9274614f61e5836b022a1b643cd841f20f6442c0f7c3b7091505660e9852102b103463cd907b0a420e7a01fd1e901a21ec41b8807f007e07bc0f980290db23ea47de40d1a3d200a402183d906d201fc10a8e1d007e03fc7ce9221228e1d5c3ad864f0f663e349d2928b1fc6014c29e853b01a2187c3ee41ef9bea309c0f747b180523e6c3d88755286d33660e9851d19b1333601d83c907012f262f785f519992f1e01291ea97870f348194bc189e64ec25cccbeb00e91fbe22b94288ecf07cc28d93588d73132c2fc83f487570f6421493010dbe1ee43ed849c83df38a40f785010d72045472281f30db24e8c2b683ab1c851ae66ad8e1d0c3f00bc07f9087244115b636c811503e60f349ac9355279e4d6c2868519077a122c20c91208a0301fc64444a1825a4bfa1d5c0270755112604793ea83df01040f743ab836a3cca0f7c1ef1aad08be1d5930083df076c0b58db683b701fc642416b804e025a0adc295037105061f083fe81af139c2cd4097a2123a4a03fc09700fe1ae204bc09700fe050204bc15b01ae011c2e7809700fe4bb46b184c70ece15b467e922d1c99035e03f861e812f01fc02392ed012e173c5cc8d9f0ada01fc97680470b9e2e6477484bd085246243b38d30812f01fc04b92ed17fa3ac43f792a680ff035c5d7807f230607440b580d70a022f04023807f1e46035c0b5932307222edc2f78675263e2ef20b5c16b01af035c0adc07f008e449206bc07f03a2460c0ad81db01ae12842808d9281af01fc0ed80470b9e11240e8918309424c743e387590ada035c3b387ef010204cc18d822f03e207bc6718076894311245ce81db83b6056e02384a10b9e01fc0e891830ada035c3b3815a973b4c243e387f316734b0465e44a1889201fc0e88033012e128459c93d903e22fec2f788528943128422483e900fe074404b917b276a0eb41dc90e31c5d128625080970ada38aa250c449012e355c2f783d5247a1f143d993bb0002448a224c4a10892011c2e78b9c8943112403f81d1012e128495390b9040a08245f690608943025c74f44498942112402385cf173237ea3f7c07f03a2357a224c4a100fe074401984490a9e1fbc1f0917b167207c4a0347efa6d201fa224c07f03a2025c3f792a721721124102820917ee41823f7c09717e215b47554501856e07c429380a9030d128602384a10b9e2e642808d5a8ecf01fc8c180df01ae011c2e7836b0066462a280c4bd08524624250807f008e173c5cc8cf7178645ea250c48f00fe3c8c8c180c10942153c1cb92ed0a9e4a9c102854b00fe460c85c80bd07c214e40e88033008e10a446a8fd721520aa43ea44a180fe0744791809709422fdc1cb92a7217208141049060894301fc0198097008e4d946c08097097a10a403f91891a362fc40e88033008e12840428081076a04ac280808f2191128604b8bf10fdd01fe03f84a10d734bb45e444a180fe2ebc35c84a100fe17d429c86751341128602384a126462ef403f46b989421ae4023932300fe18b431083e107223f0494c852c8d732edc03f44a180fe05ae04b8ba680ff)) (q (ReplayFast.packedGroup 6 0x3e7c30a47a38e360b0c19d87a325d11ad634986b510423eb283cc29925b93e563238f9523493e2e19d8f8b234941c6135827d01c53cd6069875298e7009c79a4b0f961e31360d881b71b7d2c3e65281b318e51b7636e8b0e98870f2462647ad879a310a01fc135007d071e1b587ac8357071c0d547f18c0a1fc2833c3692751418630494789d1318249f943118c123a22155c31105552d460198b5087f70f141fd503b87ba419a066c0490199103614a92e2818b03142064b7385a22dca23ac4752075417e1b5910aa0b71a7c1e0504793e21e7c04350439f02488220dc41b214d40ce7c190baa03b117401c841f1fea3d940a3901c892b125470f503187ae010c688c4b91a2140ae25d8453075540a61f38ffb242a43aa80dc39313091436013928888ab143422a4f6ba0ee013410691151ed5402e01293ba9fdb01040704fe98c6e14b27f1c3df07fd3f662ef8f2520e93ef61dc85b49f633d44985904294db0cdc069926e94cf0f8483c4a6594ca29b421a8a669f4729a40594f9b843a24ca761d0b9008e4bd2734ce691d763b0c3068e649cd33e6c73185ff1cd13e6e30386031d7d3d9e88c80ac8ba7400c31b854887b317ac29c858d07b2174a7a7c6031fbd2ba657481889e870c9c37a4f3f94a2069c31c8282837b0a240de4f33952a084a5c6c63b20052c3e7998f67161e2e32799c7070e1e1c045604b0f8e421c2c38b8b0e9d3f09d431d842c9afb117408584848563119c1584cb593a632d2688d45d07d9339689190df2659313601a808f0216107c8ca812f825e4cd2621c6cd226d30fe199813e981308348624bfd88ae40a25fdc4cd27f10fee1ee83fa97db19643444be9a08e2b0a1fac60907e92f9626684570db22f6e08a848897b30f348e24bd3808e4e0a5e5c1a309da1522097c115011e04bc8bc4bbf883e40c2204c40908612e8e151865717371ce43434b9782a2499c1b08319046506f612691f7037902fe05e80bf01052e3637f897a970b03644cc4b5d87c2404a592c45721b23e8c3d24ac386d60f249034a95810a0c9404142ab8d2a0aaa534c6590d0d24d649f8937043624d251ec2d117e128de18e83170d5128d601d81d31e6516f6300802b238e0e9c9dd44fd89fa16f45d246cf80623cfa27ecbbf09fa4e3c3678a37005a28d43ad87ab06e610441688e9705a228f40168a3514d22f1251ac2d1146a01ca534c7590f8e0fcc5e54a3d8c6a09c42c883e7041a46fc87a933e946f0b44016863504e201d456f875908221f1c74b8e2507e62fa42c883e7041a46fc99f46cf85a2043c3674a3581fa2df45a546cf848609041a681f305f119f62c890f489fb2d7459084fd0cfa183c5df85bd16ba1b3c5c28feb15be1d6c2088f8d006e28dc53494108cfb2efc2de8b5d09fa2c943678a350a3a28dc0d6802905a2520c56f8fb117b2104401e867d18a128d6592802907d218a4139826703d60e843448bdb1ba62b32367ca9504ce09cc0f183e90c7218a431d82750732400c36785310d122b345ed8b97181a06c41e8943b146a28f421c83ec8d9f18ec13a90030052099c13981e300ea2b7c3ab875b0f661eac1ba84f30b0a14dc99b8b8d0d9e2f4c02d843714692a565928611168a2cac16883e90c7609d41cc9003079a044436684dd1f7e2b0c59a44fd96ba2efc2de84fd15292e562798a9d805244ba27eca9d09fa2e1628e8bba953b2a5451b81ad164200a48e58baa952b2a5458f802923862e3254ac02f2776470c1e98a9504020b4460486cf1656518c01e910c952b2c845cd8ba0946f09141208037031513f613982670a9e07ac1f482450486090427e8037030a062c0fa85b307362a5454e8ad7058e51a45f244fd8a9e0b4431c86290a6213f45c28b1f036e3d348c3910d040251cc5ca44fd84e6099c2a781eb07d213f451b81b503662c925cdc1b11e9d2d760188b5c96fb041c6af4b638b220f349034b5d85a2090412380db022202b25a8c245048214748d34b4980fe038249ec93d1342156c49f4969934625042ac89a4927b155c2b1893c861b091c18646cf9f362f4a2dec24705a20c36120924c85a30b441868e9f042a0fa40708bfb0b9e2cf45be8bc718210c3674f821505a20fa407086090b7a173c5f692770b7a0c3474f821505a20fa407085cf17124f641dd8b6b00ee48c407b93a116a116f613382750482091c2de87c70eb201dc03a80f7004635f22dece9f0c123c2c8008b6e861b3a7c10a830d04ce059413981e3240a1d643e3860905a23c2c7cd81f912650c3674f821505a20fa40708d1085a316744b482bd16920b442de86fd0d9e090c120896b12ce258c4d3830d0d26193496b45bd9d3e085413882671f790b464b48e9f042a09c413386110bfa183c1688363189a16441218241079a1b642de8c4285a33a7c30789690d9e0f345ae85910b6a0b4428d8bba85a32d741688ba496bb25a46fd8e9f0bfa2d8c5ae80f900ee1d6c3ac8f8d0f8e2e6c5d18bfc9737183c2fe8c3f042a3d0c8a28b9b209633927e0c06100ba00827dec36312d2090c12086d91bb92d264b486d912d22d8c12182411f7a01dc90280f701f20bfc0fa8d5f16913ef67e08fbd12d23a7c100824304821d7c3ac8fd10f8e088c110832b05f607d47858c0d03662e327e0cfbd04e625a474f821504e2084c2c88fa9259207d47e082d11712) (ReplayFast.packedGroup 6 0x52c0a886710cee0d740548487034b1b340fd89c680fb18940ba80a905360c644b4835b02a2052c0d2821300fa33942ef41a5853605d418c835b028a06668b0821282ff0c6c09941758536066414d817504be18840bf8d73068a01fc931417f8bce08120bac1750146069488c81d102fe24b20e8c0a302ea02a4492417f887e05fc0ba80a3125105fe0d29119053602a40ba80a304ba05fc2c38151101a1f7c0329101014a02a40b8815d065a19dc49341a5853606661ac89e882ff21a4963886b086a10cc4388b9b10d905d60ba80ed22f105d60ba817f0b0e07444d08345014a026406d90c103322f9c07e8b5883330a6c6b9819916ce08ca0d1c0ff01fa33720bac29b068e068c9c081750cca0694288862b0132147407b85870152121c36d83590d3613c40c1469b875e0eec242451184f603dc2c380a9053605443ef926722021cdc1d783bb0915069614d8347034619949c0851102ea05fc07b80a90482274c11983191ae6069488083af204a121424586bd172d0d1e07b80a90536074c83c81df101a121a0d1c17f048247940d18583259a425c88c815d068d068e4e7817f81ee161c054829b02fe05448d490af203241ec06d839882ff05fc1d780f70b0e02a414d83cd0346121c96e8171220213c602f80e28347161c14d87df220205c40fe417f81ee02a40bf848b077605fc278822d01ee161c0e880a9053609042438457101a1f7c8808099134205c49a1819d23ca4b3427081a30b0513c607b80a927c905fe076917901ee0a6c96e817102fe291c0f881810cc208b40e880a9048226848f2848519ca0eec34d89d30db613c40d1c1a3068d291e07b858703a203b414d880d0fbe1cdc88085e724ce0ed41dd92c725d60c7425a89a126ca138250dc3b31769161e0e880ed01520a6c2c386610cb6199405191791246121c0a889a10b12077c0714a1999be387250bc1cb0b11161e14d825f142e0d6488c858702a207440548241143207c4a3e8d150d8211648f98bbd2539286614d8a1706b205140a88345015251f436d82051ee9285e14d89e980fe038a2c3c1d30b12161c0c089cf92d208ca4e1c68725b61ce424349a19342344c07f8ce0934303f407c8d78933719c4339873a83a3153c14e81d0927b24f44cd89e50aae279a4cdc563142d24f64f48a1b0ab2286249dc5bb279e47f23efc05f10191ebe20786a90c791896339831d1ae5074649e862503a208cc3ef818112761eba4c1d0270a9524f63d781d112d224f2462c55b13411ebe0e887af12d223141aa4969863219d40d38d72918b1ebc0e8854f053609044628968927315644d148c58cea082c7a9480d82a2038a3d7c7af03a208ca3d7c1d10fbe18942a7829b0482060447583550cea068c2a4854b0b2e0f9c3d741d18c4a07448a5862502fa1f7c14d8241068a3c644cd47df8c4a153c054829b048213cc3ef81d1118a0d1478c880d073a0e7c1e189ec918b1f7c31281d122951f7e27986250a9e02a414d82410fbe0dac4f683ad0766231433a81a30f5e152a462c4f306a91f7e49c84f30c4a153c462817104520d5433a84672202068c02f8d7307360c6c525446789e61f7c23348c58c4a00dc31284f303120574462898324ce09ec196498389e609041a3867506a923162798345118a0ebc1aa8675034635ca49cc9870ac224e2462c34509e60d5433a8d73118a0ed40d148c58c4a13cc56680a913da153c0a880db07fe0e82312c8c50c49203640689828c4b0a6c96693810a9e189411681e900ca296a312c29b04be189496693810a9e231e2a48354918b0a6c12f86210132029496f92cd27020904462882103460d520d4ca190aaa27a20d1c1a30351231613b89c31e323d741b5854f073a231440688c693870d540d383bd075e16d44e147df8ac215744424467910e23e42af88ea81db0a6c18b80ed2282097a1aaca47149e2c045248afe835306a488040ed862e0a6c12080a308ce0ad431580ed00960d52076c29b062e028c23387df01da3da40549101075e122a233c31708ce42f44e74467876e0eec2334a63809e298a102c04f040a02028a0c62305693da60ae8f68833b060c9c0419985360904141819d0332440605293169043067488042ab90420aaa586c5f30cf22c3289bc599078144be8cd907a88cf0ec4233512da74e451a050c5911ff6083471091b9010e179405085b4a24b1a0c7a886550b6944561f09318a21b0f9c0238ffb00d201ac54a80bf257d442e0bb9078a203066401050f78c86157433d50df8d3e1bca84ec4112139111e21484bb088d3d061f38f40a1930e3c97750c589ba1b3424346ed8dda0c942584ce5876647ba409c083009a10c23ebc2a31aed191e32391a5233e204a07dc3d701f5001625e845302320f5ca008ce50fae0014a2150c186d60e72856c55f21592bf62748162894f129c7944a4b87c2021a524c5591495291e5238afd1492154c5264afd8ac2156c57e4f9f9f3e19ea523c5630aae157452350bf8aea3e62419c5c70dc218544018832a16f014407150ad82ce36fa233c9cf056a023c2339170a15309dc13481e2a13b03dc7d244d587ba135284cc59107c6446a84ac3c908ae41ec20f836b07ba2fec0c792110cba1a642d586daa127498c4c04f83823203e47c19268a12300948b9507d878e3f8a7d6c2111e291fb63f688009f3f))) (q (q (ReplayFast.packedGroup 6 0x28e2187ce9f0c52099c2a786890c7209cc021854906260c3c1cf8c1f147213f430083d118450c3e31482670a9e1a2413a939716ba038c5bb830f18750c4e31c854f04e6152431482670d1210a4189839f158a2b1c2ab8ac88627424402191230f721f4c13383c904ea0904123939716ba3ce40718313170219e4807844686270e441c782ad84e6099c01d837b03d20ab2187c67901a62462181c55710a50b5629c84290fa90abe2bb83fc855b153c31c862904e6099c34488c685570f9426881251ffd0a36109808684b7084c9c342058dbe10a44c841ed9fd63c743e841c98482091c36741a98b1a2f120c8c2ab0d6d02a61468f94814b133422b8bda813313f45d9407d9692173c5f8406f862602e43c84061918a269202fc6a92049012e03082e705d2012c310405d83da0d92025c07d0cca018417282e705d20a6c12081510152012c02f817d0352029404c806f04b6081402e81c9091606441d7802106c613a4797852c832309ec0c88afd0041072613b81c906c5096e037807d00be0264052829b035205f4054866500c20eec1d8882106fe14cc31684e91ae63f0419f90a880df018417482e705ca02a40e6405f80960544054807d0cca018417282e705d20a6c12b806f101a017c12d82ad09c2286c0f78457242214cc1b784e922010ab61ca839106c9096e9e783cd091501be0308257015201bc03e866505ca0b9c1748a1b0f364b24272836483a31bfc4a241cd94364b220d4c0651019012e03082570e620d0c0a880a900fa199417282e705d20a6c50d84cf01c64b24025862d0a5a414c299404b80c20ba41738a1b0132029403e86650536090402589d306290646963819080df01f42c3806e834b0c7437b419186d60dbc1d7893b0a65058618e872f06c5046e18d8319010101be32d867100c20a6c120829d0d0e0d441a180e31ae60734037407d80c20b9c16a82e9053609040d480a914360ab4157807d0776116422d84571e1e3d84052809904b6270c08d834302c201943ef858323ca008427681d082c3162478c858082370a6c0d4815101520ab403082e704b6270c03e845708b23c3c15782e509c20e54532407d80c20ba40d4815101520b9c24583af055a07bc50d829b0692133c0528099061e01f402e88210c4a05840d28637200501f603082e905ce06a40a880a903de0d2414d82ad099e0c3c7f39119055e153c172805105aa0af4181811b067e35cc0c8895b12962564498891f12661a4c03e82950ef5046e88c82e90a9e0b940a882d50536046a181d11905d2153c172815105aa0a6c10a811b86c60c0c18e8319128e256c4a589591262257449986410dfe046a187c31b061d0d2603082e90352054405482e709160f1415782ad1436138439883430e720c5433a91e500ca160218ac06104b6026405282d505d20a6c120804b01821eba157c0990536018417481a9055e0a7417283150182486c0a882bd099e0d8c1818319128e255c4ad895912ba172c320870113890c5603f82ac855f0ab4157807f053601840d4815101520ab418a867104fe09ec33a8ad306c6133c12b81e506aa30c4612948317f10c5613d815109b20c3e03f8362855f06a4054806105ce0ba4157831d0e620c3c26683c520ea122a187c1a902a20abc18e82ad05361cc41b182411eba02a45698241072e01ba157c06104b6018417482e701520ab40f78a1b05ca0b5414d824103a20294025831b0632022402f894e82c30f0425a83c509c1012e1b782411ae6012c0b08020855b06a4102c151229507464e987ae8353018417382e90c41069612b8163220105d613f93cc828b0f2c1c240ed809e020a030c29b02ea018405480ed04ee0d6c0a2835d0e6a1cac0a881a5065a31420d2c0c1034905c6429883f043220ea0b7c43f10a903b614d817500c209dc1ad814b02a2188203ec30f05590186076854f053a07441028099014603b40ba80610a9e0c6c03e816f130606a20b7c29b040a028c0b880ec80c3153c14d81e51ebe018402e806502de219c01041a9855e06a450842af855e278c2a989e4855f156c2b08a0e82e34e042a7817d1ef624f2076c29b01da19840b887350d0d0206023808084bb14742c1417182ea03b412e8171014608140548929087e249212ec1510e6e0d820b8c205014624b2076c0ed0c4a0abc0ba817101b61cec1b04171814602a410281d10536038c1a484f081db0a6c2f380a3040a074413d862501da02a4120865b259a05c43438fdb01c6097402f8922855f179c051820503a20c6c03e862502ea03b40a883610dfa1ce4490829b01520c0c8d4869b055e27ec4ee8a1514122844288811b13c605dc854806514090abe18a892a82371a4c11f866903260a5497288110f2620b43c886e302360aba18ac29b01520c0c8d4869b0d6627fc34783148d671a4c49783158b42192418a882f0fc61aca34dc9fd144227e45058a13143a287c34a864f0b961b84418881525ca27ac0718065140d188605484868bcf0814051891e8b0f15e414e45118c8a192c50f44f1924a446492f434788ba120a102c1d1063603b407b92eb040a05441a341ef875a07ba1a3c34701fa03fc66d434799e203e46aa425d84ba02640528241220237cc1dd83bd258e1eba102c07d03a20c6c102432d875a0ec4258420581ee02a4857808683a30a6c0ba835b1ae6) (ReplayFast.packedGroup 6 0x15644434ac5877a0ed42f188f3044e2a2e2b1888294ff195c4e74a7d941e0d8470b8e251f3a28e23d8c7b1196529960cf854c94b721442e38858949f03fc0384a4b941e292c16883bd06de0dac1da8a4f1706362c01692490eae1d6c3d987ab06ea13cc52d910301c1296e5078d97077a0ed403f834f18da36cc5329336949f292c5078e2501fe293c03b87570f660ef41b583b500fe296c7548cb3007e4cdc7628a658a6e427a52dc0770eb61eac0168375008213cc50782d114ca47a45a38a5a94cb0ef41b783b51836440c7704a5b877a0dbc1da910319a9292e5078e251b42292c527c3611f3a385a525cecf141e00641a790771ded292633180b4948f23a4440856311d528e65078d6490b722f442d843d116d28d642082bf108501be0c9806f0ef206e2510c4f326a5287e1b58e3294270ef41d781f30d65283e5098a0f142b0dac1cc88469427283c50a8a1301b6211c1b58eb30026006450f4a159426004c00c8847142a036c50fc067106a15fc42a8a1d88862b7a50aca13108e0dac00980191d520f4406d8067106a436c2bf8de310aa00ac2228fb89427211c507836b072d28461b593d2941f136c1c64a0b8026006495e416f82de4b12504c3e508c244da503c62715d903ee25e80fa89130f1c0f885ba8157120c0558488940b137c0a049ff8c16385a4fec54507be27ee4978f7b0bbd27ae39a838693d327a44f58a7f0e0e29f24fcc46b08fa45424f5c70d0e3e2a2a4f4ca8515121c2453d49e59f36255a4a3c957126608644a349e384ee152479249dd81661b8c96649cf8a6207c42954325854a0c92393c6970caa1c9c36d49c78656087449a49c59eda11042228a74938715bc956479187261522184c31b0632021a05cc0b906121e424c1c31904560d8a4b4c22b0b850cfe126833f1e211e1e3c382508fdb1c6c10e833a8c2b0bcc88540eb85c203aa2e4c5c925ce1fb430a495b9f2616da4a7c457091101c603880768cb319641c3494ba2be02224a2c2a30d0d24f61518a689277007400980ac81ab0a5c172835c8097035402549318cea069c141492f8bbe069c2f2492d87960dfa30dcbcb0a920dbc010450b8b22177a283c5070c36142a495c591079a0f9c56c902513a63d02494c6cf1e8124962458a1b0f970eec3e5432583360c92490d07b1eca42d47fe41cd8db20732463d07b0832430a462c45b0d32122a0e6d2c909e20732436c4dd0e851f8e3f187ac90d7265c4ca871712e121a6913920490cf18249dd482f9ea24c2c92e481d80ea3ed491a47e39a56477a3efc12126491f463ac87c714a91f2e36785b48f6f105c4e991a08f5f19e425d844a8f27182427e477b93a6105c81c92108b5716ac2d883c08ea31b640e646e39faa02ba36ac0390792107c09746cf88b20edc22a46c7a3564262361c457099e2c9424146b38d3616ea351c6bb0d8e409234dc6c30daa4092334c6991fed189613b826903d5188601686d91ba616d20adc1930432056a2f3c591078e44922e6c45725a5111e2c684468207433c08e8103076e432a2e2c72f0de9170e14f819b03c516263078da88b0f04348f34419812200dc08a8257083202d22c0c3dd08be0f02288c591259113c61df9155230913b654a813288e30f9c238449f87a210a425c849e89d713cc87a44e980721a8a272c609238512861c98bc888e311e4238847f0ea111ee1f38f6a88eb107423a44478bd6471a1fbc133065217841e7c5e509d61522050c3df078e44540508f3883570f0c1c7838080ab07c466c4017841a06ac1f381d320ee021c11b800d002e01521d5c23d06123c9c1bd439188f64c521c3c2a30d090c9619293fe86f71934165824c8693196499342b38482012c172827d0502037481040eb81d60aca065c0cb15950cfe3f2878a862b437c7c785ba862710a41d483a709720c4c3ed849d0b8a173491f91d1070d0c4e21483a70f721f2c2e1430f89760eaa11dc35920c507a611d814d86260c3c0f4827304e2099c13a814d167a0f849cb83cf20ca304484884cd186505360a6800d062a0cfa1a1d31301610cfe18981e904e2099c13a824107c24454041939701c602c46f4881c862b0c4c1e38f39029a0c54006831307ee020c0a18c1704e209d4121917902650c5688a8312829b0c4c0f4826704ea0c5484e941101c6053488a4315862607a413382750482091c056939701c50c4e04c830f80822e8211dc0ef174907a603f8ba081df2e8403f80ef25f207a45dd40ef83d203bc5dd41a9823a40b2077cba1176628d418782d109fa03bc5a5807517560f441b484fd0b3a0b4431c86350eae08ec1f291bf0b3606a43df844f242108ee3ab87b309fa2c845dc933720ce14dc2c590a1035103be1218247094208ec08e844f205a03bc3b880f700f206a43ab87bf06d22eaa187c02500562c7a156c42915dd08ee1218247047507a65d081e92076153c133863b04ea400c1cf8fcf05a22dcc0719283166107a61e4836b055a2cac59a81e91fae00f489187b70f920c3c59884fd0c0248fa187c42904860f849cb83ff163212dc8c4917916290ab631c854f04e6152431a8271061e0c4c5ae82ad0dee305410685e08627153c602839f09fa18044c242ad8c52099c2a7868904ea4e5c5ae80e316de306406986790be6276a0f4c6390a9e09cc2a4862904ce1a2401d81e9055a)) (q (ReplayFast.packedGroup 6 0x31c2e18a4a974b0a9c7984a4b86d63864422836b066238224c1c71710a9170e54580c7077a0eec1d7836d10760a7c5d585c306ba09ec138831d062e1aa452545c3960220ec5d58bb303ea0a7c063836b174a260c1a08b3d0b8644e481e4bb9877a0ebc1da85e30ae216d24c1c29f00320ed41b18983176b0c6c0444bb3877a0ebc2dd4bab90760a7c0638bab0db20d725d5c31d25b62e5e5cb805297373eac0564b9790a62154383885896ef13f45f84b59974a1a6a281c7170e3a2382127c5030fce1d241274b3d80320ed40424a8b8892284a4f1c26b1eb5239e252842a8893153c1de83af224a0dac063805310a618345e7854f16b2112459e8aca891323cc2ae88e68893153c063836b00a6214c30685f31cce27745ac848906de1124135829f0a922a2c47949dd877a0dbc1da89e288930dac0638bcf00a6004c00e836306ba1a6c2248b3101aa0bac359c1510159122635989dd16ee014c2a78b590d6627742ad8537018e0ef41b583b5172e18342ab8bcf091222f44758f250bc60a7c1ae819b089205ec0f24b9780a61acc4ee867911f12d661de83b515b22d622adcac70ab623e24eec54f13ba2e5c15188bb0ab221f2359c54f077a0ebc89286b28aab15442aa88848d671acc5bbc5530aa223e2359c32b018e014c5bb86b2972f0a9c4ee46b38a9e0dac1b688f9159623ac3068aed0b662f3c5e886b296ef19e40294b6f8ce6273e34b902486f70a1c1bd48818dfe2152244c36b1cce14e472e41c78cae14c2063c215018e12240f4836f0a8a0ef41d781c70b7216d44e78a13110223a42a9855511f23ddc44248818aa222042ab8f7711d5273e1de83af042a031c24481e9038e16e42da836f0a8a0dac47888e71c5a22042ae8f7711e5071e02980c70912273c0e38b5906da2dbc94e4b5986de15141b58bef17f22d645ff4b6f818e014c24489cf077a0ebc36085ba96cf3e4c0c24ac58aae38b24e7c36f0a8a0dac4e785b30cae2b2c1168e2d110223e4478855b8ab62212244c0c706d62b142448e2c958b0ef41d7912493bb0ef41d78f910d0a195c2da4489876a0ef424485370bc627742ac8557110e089c44d49dd876a122429b83bd0bc623e42ad8885044e2262244c3b5077a2b644ee80c700a60ebc1b7836b16ce2b144788f990a92119c139826b04ee24bc24488e8958b2d9c4ee80c7042a07a41da83bd15b2014c1d7836f06d62b147cc854908ce09ac13b892f16de23ac244cb3d09122b2c9bf81a509aa0d7a562c3b5077a2b641d78ac5167a48225b7c0530e26158c59e888896cf014c0638b670c160dac7144b6786d60e5c46449dd818e014c1de836b076a27745fc8b6715b22ffa5b3c36b17de19d45acc5390be623c2509c36b1c59277610a89dc818f08540638b0113bb07a450940c780a60ef41dd836b076a031c4ee826f04f619c43398bf315b22ffc2fc88fd11f21b7c384870b17ea237c45d8fe702920d7a5a5c579108d2cf61de83af06de0ed484049dd876a0ebc10a81e906de0ef484083bd075e438c2dd85b50a32014c009801d167a15e49668687055227740568479118528de1de83bb054628dc1af4acb959623ec47c871711752d1600c83b50452021259ec89110a52cc659888e111c61c4c46f486f90e621bc389887096632cc447d871f11fd2cc638c871511f1230e46188cb0e322322592c4b71f712c7e57688fd0e1623e258cc8a30e2222aa063c215160207a40634b0186d62e9a57fc89f11321c1c44d4aed95da1c3c3908900947328e4387871b120528e647e870511f51ec62bc88c8818f214c1d787b107760ed40638a3895db230438388bc94730ed451c929895972b2445f871311792b26390871b11fd28e61de83af0b6a15e44e44a1f8e4223824e4c0531123215438988568f63014c1de83af06da16e42dd8f970d2e226444f870f0e1a1c1c44888931746226a359c1c70d2e4a72224c3bd075e1aca029c053107904261b68855088a10e441a92651095014e3d88053139210441dd8013003a112408482dd0169272656f8a1e8dc70ebc1b7836d1ff24cd2029c0530dc62b2c51c8a1f0f620ef41d78d3323d2317c3108b4880a71b8c50f87b115be211c208805318be0e5469d89c9226634fc0fa8cec80a72b2c50f92490eb63e3401687b10026007402946e3943e49243ad87ab25fa287c924875b0f56413450f802d24921d6c7c68acb002600743d886e3019e49d451c80f907760ebc1b7836d15da2d1c5a28ac895db004c00e87b10dc62b2c51c8a1f24921d643e3875d20120eec1d7836d24ca2bb45a49257185e30b434d856c95db42e408b81d510952b2e60d8c19143e1ec41dd83af06de0db456f841115933fe42b640538086014c06786e294ff0eec1da92c7096929f6304807094973e5c2da4a0f8bfa4eea3d8ca0f06de0dac00980191c4a292c71f885314fa2b2453f822714a222045658d8b1d7e4d943d84acb94960ed44298a7d14fe0dbc5648a51044e22041c68019010627c45658a5b1e0d2b2e52583af14fa29fc0168e25147203fc03c875b0f564134208837509e60dbc5648a51044e0e341de801f002600742c19119031607f42da8faf016529fe00c8403149522062a7836f06d62204441855f0ac6239c53f88f29593292c00c8403041a29f2440c36f06d6155c2ac8551110e29fc4404ac78aae) (q (ReplayFast.packedGroup 6 0x53c00e83bb029203c428386a91e2e0544103854f018e0dac10a86af107a210c41f8839106a08b40fe823f01ce20ec0b28b53052601ba357c22910791aa6127804b029e0ebc1dd87d7172d0bbe21b88d68097093c088824f018e014c1de83af06d6004c1da801d07fe214c1778ad90d5e090414b804b015e44f481286a90d2e29a459846a9840e014c06383af076a0ffc1b5885305de140c28386af052e0d7400e824f0096004c89381d3077a007c2ef85e50d523df411481888d5f014c06383af076a0ffc1b5885305de093c2838013003a02b405a82e905420d2432f86db0d2e1aa628380530a060d741da83bd0bca08a44f44507849e20f417282eb05da0ba60298013003a02b405a815106922cc2127c24f10a50a1600f801305461f02127c24f050a0ba43548b4500a62bfc283831d099a47ea354d2db05090ba614280c700a60dac177850305d20a8c1af85b385da20f2174c28500a6031c1b582ef076a0ef456c8a3d06de0db47fc8053018e0dac1778503076a0ef456c8a3d050a093c103801300320d7c933826d03ba0ba411480670bca1a5c36d865d0732285a174c053018e0dac177850324ce0a14174893b08fa141e449871f11350ba61748f46850b0a1488c89c8850b014c14288908a070ef41da84d586321aba142c2850546119e009801d1f450bbe17786050bda3ac2177ceaf0bf23b02142c34905460a14127820707760ebc0098019090604541af92cf24c60c749b28a7f09c10b6e2d08894850b014c49d8013003a02d41a48890849f004c00e8361050a4aec172824f00320ed416d428580320ed4142836305b70c645da428586c2014c15182a1052e0a1444e889b0e262262142c013003a0bbc056420790a60074103828505de0eec16d80f3018e014c1b58e69069a284c2ff8d871a4203e441b42859eb2014c44888991eb2081c063805306de0dac009801d05ca0bac1768b3110de02b405a82a102a23d8c1428e69045a096426a428580a623ec47c86ff11fa0c745a28362840f031c02983af06de0dac1da850310a6119c1fe82071f3208b44eb889b158a225a103c36b1c5a014c063836b10a6119c1c6850306de17fc2f98ec113ba141c142835f040e0a8c2a48ac710a1141e1d7836b002600640a880671839140e063836b1cd2214a142c3bd06de0ed44ee85e3050a0d7a233c4670bfe181475644679d76182c757425988ce291a0c2c36f06d6007c00983650a5609640c244d586d636145fb8bf901f2347c15886e308424092224c29701590a16135854884c30dac009801904a34ecc9e940c788920dac0638e2c849f33041b140c784c20ef41d782510b6a14644a283bd075e09442da85190a3a0984063805306da2cc426a824f050a2c047cb428580a62cc4281836104be0544142424f84c2093c0d680c706d6004c00c827111620d8c0a880668a070ef41d785bb05ae0bac172805316620eec009801d0d520c74359836289ab0ef41d785bb04c2031c009801d05420a5c14282eb01590a160298b31002600745cd4251907a098496d80c704c20bb44f1824f035a16cc224859d00a60dbc1da858309aa15348dd8319289a0354142850304a223bc474870711d509460b386510a0e1f9c3a482508a07229445387071155135612781ad0b66479413082ed018e0ef41d7836f076a0c7426a835c84c3140c42241c181ce34320ddc1c104c206ea2e1c5791195140e1b58503018e3822281c5c3049e0874281832b00a60ef41d785b50d371ec456545c380a6140c1958acb1eaa202498580b38026007405945038892031c029836b0a062fe45fb8e630d360cc47464503849e031c029836b0a06170c120866110f621f4812869706562c7a43ecbd106622f8a43dc241065606b41b583b505e61a6c33a827b04fe19cc5e8850b042622322e1c24f035a031c029836b10f6170c43e88b511821a6c5e7833716d523065e8833716d922d60d688c090fb0dac458869b17a22ca40d88b8a8b87093c0d6887b018e014c1b585c3116a21f472d83371aea230606d80130032019a45ac0c700a60ef41d7836f06d60ed41988bd1210122c65e78b2703622e2243ece5b194206c46ea487b803e004c28e818a8b872f3c1988be0849f21ec12785038ce20ef41d7836f076a3cc426ac2672101093e43e887b0a062a2c224859d00a60ef41d7836f09aa170c2ed83270b72160c8fd82e30c2a093c391872111be129446b8435110f11dc467424f91d623cc45888a709c60a1c15f8651049d170e029887d0b862c7a26ac87d0b86014c58f887b151621f428180c70b3a014c1d7836b06da19cc193869723f63e5c5e78b77066e13545b5487d8b8621f443d80531176221c5d28aec910f170c43d887d1176140c029832723f6221c5d288bc910f1c7c45c84a5116e10d423b88b490f7170c54580531766170c029888710f9140e2e180530a0621f443d888791121c6c442487b80a6031c2e1850310fa221c338887b06d61954442870f0436222c5e789ce910f21f444387211109140e52585c300a60dac2818903118219c45ac490386d619cc5ac48c195da2c7c45d45038b862a2c0298019076a2ee45d580891182140c47f87230e16238c4f889028a07014c28187170e0a27c448048c180a622fc45e86ff0e2a23044f888b897672b2c5d5c3bd075e15ec2da4a4b80a6) (ReplayFast.packedGroup 6 0x218a02fc05f00a6224447c405f80de0a8c338805f01760dbc0598a3706be09c413b831d062e140c8129119115622cc2a6863f0cae0b1c46689d701a902ce059806f0546017c05d83bd07760ed400e82bd108e031c4eb85730af24464343863f0c46035418e8161028e17142f1822905b20aec08a82fe8293223c43c40d591fa222c47b88ef1156168414480b982ce0cfa059c0531186012c02f806f0546014c05d819702c208540a6831d0ce20ef41dd836d076a02cc7ac92650d0e15cc31181a50dea12b42f180bd041502ce03782a314d2017c02980bb032e0c741af8013003a02cc05c82e7015d02e64518719114902ce12480b280bf01bc0a4805f029e02e400e801302a202ba02fc14901760eec1b683b501aa09e4138831d06360c5c02f834111ca22cc43b84b10cb610b445588db058e125206ac0d500a6224c38c889881ab052c0a482a306ba0bac06a82e88297014c05d8197068a0524151814b139a17120a5c149077a0ebc1da814b0452178c7be85b50292052c116834d050a07f20a5c18d0295065e47e871911c906360a491190319052e1a6814905464b340cb814b08cd065e1a68149259a0ba2037c06f1089052642a8053026f1c4c42940f3832e20fa05dc0bb10ae2204029405f877a0eec13d831700bd02ee02980bb01e602e40a49119037222a43298f591746153c09b88ca8373014c07980b90292192c38080bb1eb22e8c2a788c9026f275c2b981368293234438088ce826f014c09b88ed11f622a444488f50512059c2e3881f0f0e1faa09bc66b0e021a3c45288e9110a23c411e828902ce138c09b92c711ae10143a587850fc209343588504826f104405940f381e61c0438188de81e723ec38688e2817701bc02988bf0e0222ea037c32b00a62b2c03780bb119615e406340bb80de014c47680f311f602e4468864f1196031c4eb854f0ae6222488c88f5051e08740ca88a909c6059c0dc87dd049e1de205cc013003a0d2453484791f6501be02980f3017205240e0806f0176014c38d836f1472233c47484490bb6192c46488d711e2275c33784050aaa138c4429119114a08f40b3837b0f0a1e2c3a587e50d5a141205dc0530e36195c9938a39119e218c22482ee8173070402980b9017628e4029871b13e223241da80c70ae64c1a05dc0f300a502e602980b901e501be23c806e81730704029871b06de0db451c88a110ea112418388d70cde02ec16088e91f26195c44293271ee60a3c0c9821710c622bc09b823f058602e419c42c180a61c6c46489d7110a44641478193114a059c1d5420785c23f220e0c98300a50526029832b159603dc009801d02920d2488c80b4829303dc009801d1ecd051e1949304818f282c860404b818e012c0a480f70026007405a8349015903ce07988fb0e4a238a079c71b0e3a237a063d11900972154063804b0d52014a025c04b00a62b2c02588bd018f081c06382df0292012c0298845048219845b7801d01ee0eec079836b00261c2c16588b308ee0b0405782f51a1a07040a3887685eb09043308b6f05e6227a103c14901ee012c0298013003a02d4056935d08ee081c45b84391171070616081c085bf198434e82df0db5051e0a380f91ae9081e391872111bd05260a485c3106e012c029820715961c84391847d11bd081e0a485c3106e014c103847d0a662382103c85700a6170c4c1814985ee170c41b80c700a6052423e872708a21c9438788e482930bd40a485c30096031c029836f06d6007c00991190316081c32b871b0cc90bd602985c3035a0d9417a42f78a0e170c029883705ee0524103871b0096031c1b7836b003e004c57486570ccb1a6c29545078b86014c17b82f58292081c38d8506831b007c0098b670319052641b814905ea045496642f58292170c41b80c700a6199438b885700a611f417a86b28ccb05242e18837018e014c357866508fa1ace3308f8905951abe178889a8ccb014c063836b1c5e23fc3588e188293012c02981490cca2b2a354c71710ad19960a485c3106e014c23e8533143e237a299c7250e4623e2165c2cb11ca1c2c47042cb8e461c444804149859605241b2c83708fa170c0298ba506c9114647e871111bd0d96442872510fd0bde338836f06da3fe41338f3082930b2c32a883708fa052427985c3018e014c1b583650c6a2e2436d82f7111d0d9632a867106de0dac1b68ff9204a1c9c34e8b1902ce375415f88ad0e2222ca165c149059622a4465836513ae22221b2c5c3050e031c029836b02ce377c1b28dbf0ae623ec47a821d0bda3dc21b2c0530bfe23ea165c1490b8620dc02983650e360dac45282cb02ce04546ea43658b86014c38d85328293170c41b80c700a60d941b7836b08fa052422888dd0e4623aa0a4c14911ba1c9447443658b86014c1b288ed0e3623a21b2c05306d6031c1b2804b0b860524564869a8b87012c4224533910a141e4eb88c888930db447342938cca14ca127c7e90bda207a0a4c36f06d60522103c0c706de0dac10386570b8614aa103c01f002644640c589d71195052632b853281cf0dbc1b5852b0a6615ec9c2406f80a60eec1d78013003a21cc245871710e20d247b3404b80a60eec1d7824f0096053c354831d00de13443eb91fb10dd01be283824f0096053c00e86a9063a004c0a8806f08920d72037c24f0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac424414986de071c2a240eb80be0dbc00f801306da006400e80eb00a605243398697063a064c962885302de1c7c31e865510a9064e02f8149243a212c18e80eb0d2e19cc1b7836d02de18f432a8171886a21520b7c04b00be099c0a682150b660d720a4c0eb0213014c02f885910a61c1c96d885481d7017c00f80130032007439b873502dd02e652d8c3880df01bc05c40b38e6e1cd4084406f891e124c16f884a80bf03ac02f829d05fe02cc037885710a606ec50a40eb816605c204cc181013102ce02f806f032a0a5c0df83bd075e20f417291a90b6a07ea02fc85700be1bf405981490a9e215442080a9107a210442b8019076a08ac163884301d6020a0c2c1511e5505c6037883b0326215a0a4c0b300de05c412c801f0026062c0a48dbe82e302cc03781bf077a0dbc009836d00320ed400e8261032a215c02f81df037a05c403382070cea15242a2827304ee24bc37290210c7a0614524417184c209440378195002600640de80670542077c0df818506b60c640b8418585d60612128c06f002600640de806b06d60e5c03782610dfa065405983bd06de0dac1da838d0e6227ec4fe885710a6215442088590456296c7c2868f1d7a1d1432341bd875e0ed40de41df86d6004c00c81df04a1098627981bf06d609843658e6284c3214c13080b310a909860378563107506161de83af0b760612115c85710820b3c41b42078ab6220c478856311e506f686083fd142102ce03780b3037a195c009801900d6019c2bc8534837b0ebc05983b5037a0ff42bc90c0837b2d2c508414980de02ea059c3bd075e16d405982bd037e039e0fd883c817720ec4208167109d02e624b8838816701bc0df83bd075e02ec2dd938501ce02e4115838d0292373c0ca8739016502ee1de83af01760ed405c83fd037a16d41bd41c7877a004c00c83b5003a24bc30d85de837b15e40e341959076214c10e8844817301bc1b5801300322854028806b072e153c2bc88570ae6065441d8841109e0cfc42882890c9a02e20cac88511d2229447881670c9206540de40bb80de007c009818b0cae0ebc00c83b5017609841fe90c1033314d403340bb80de007c009818b075e00641da857900d60ff450a406f90ae01bc05d883d02f60cfa05dc06f0b3a06fc1a0409986de0dac149406f80de06fc1de83af069216ec05d81f680df2cf442b805f05660ef41d783490b6a098c39e832706de176c3a185bb06ca02ec17f86fd033606fc00c82bd033240f414786e50132081c17e8243068a01bc42a8841067202a2103c36f06da0904651409989520db410382db03ca02647cb42db85e20b6c0a182bd00be1bf413682a50266039442d8843060a1ad21bdc1bf03f10d2641e81bf017607e2159cb3d033606fc05d829f03ca153c4b4831910ae017c37e83bd075e004c00c83410b6a16ec5d5857d10aa01a4159884103ee0af416b86470d26210a1a0c1f9107902ee05d817b107902ee42b805f167a0dbc1a083490176176c39e43658ce219cc39e434982ca214c422884f10a2192478887e70e920dec420817710790d061de83af0b6a0bfc0df836b068203847328ec1281e3aba1a0cb3d05fe215c0cd836f06920d042a4434980be0ef400f801300320ed400e85df0e5e1cc4084434583360ef400c83b5033240f456c83248683076450a43398aae235421e886080df23e403788d685ef0bdc19c88f8867f213c2d0885286730bdc478855311d10bfe1da88572026017a17bc4890aa2155c47542f58d2a0bbe20391a484c715ec13142e986de2992173c26d04fa07aa14ac2e7052a234c22288d885cf217c432843910b90b8680180c909610b7e1b6927e85b7193432088a6852b10f421d88e082130424962428f86da10ba131c3bd075e0dbc1b581c70cae05ec2dd852a8457227416d889883bf137c1c641bf837e215c13181df142a153c02f88530dfa08541d783b507d20ff42be857f0aee213c42a88510b42172430b883f100208ac40a8845052243da131c3af06d60ed403f8dd1142106fe10a883b10ae0a3c0c9c85510a60ebc1b583b5081a158c408882d032606fc0288a1507fa0a541ce419380be1bf41b7826303260654173883f10a2216452885c1241d0a56206881b1efe206440185630c820a5402f86fd075e0ed41f4838d07fa3e7c30b84d30b821684427856f14b61cc4191884505c2210a147c05f0dfa08541d783b505d2153c42981bb142a0fa41c683fd0e721cb42b9884510b20b7c42841bb8a9e20ec009801900a201ac2bc8573109e214432485a10376059c41e8841051e0594966428f85ca0b744228843051e0c143d141bba3e206ea174c36b00260064128829d108220ec1d7836b003e004c00c83b510a60ff41ce80670a6a195c427818b21590b9e1b78193032a20fc2ed8850837f0a540df8f8708190b86147830505861fb216fc68f061620ca0e3c36f06d6071a165c3bf1f8d07260e48b7081cf195c07342c186da16020adc56302b50a1626785cc849f0a84406424d9d8610020a7c457029d09260168374847f0f84914423d878a13e2105c65513d5017e355805e8383013c5d641b983b21fea0cbcba90ff106361e8876082c319d479f414f878a2fea0a5c02b082504de09a83ee81ab0efc9eb40c796fa42aa05dc36f217d02ce42b805f80a604dc02f406f887a) (ReplayFast.packedGroup 6 0xf241f382d120f60654115860f05e2144c2918b7b08b20b6a0cac79b20f60f4416891c300e200ac07b8b6120be3532011c02320a6064a011c06d032606f416883e916360654633839f0c1e470c011802b038e31820cac33b18d218248e1802b03290cee58d83e705a20f2c17885910a363ea414e833b004600ac1c28c610846102ca12433b8b22470c30890f518d9004e0098a088673004c2d5431980262312185c0130cd10c1600983908607004c86b42ff80263b52065c01301950bde009882085eb004c880419d80260672178c0131e810bbe0098b6285d7004c22a41838026060a174c01327b10b7e00992b085b7004c89042bf8026177204dc01301350ae600992948567004c7eb429d80261a6214bc013240d0a4e00992188313004c1e04179802605e2010c013004101b60de819303120a4c02382971ae24c240a587cd1a861ffc0368d6d16220f646b5820107ca021214bc1890326182414b8b9d002636ac97891c307921f1c00087f328be369c83d83e508ae13cc8ae4297831206f40c99053052501b60098393006a076403685210706026c0ae815f26510a4e6328c6b0c122c24633814b032b45a46304189832606f46318d53032a0a4c0c490fb1b5e2c246d44293a28a35820cacd53032a45140c49471052506566a6819528e10626307818885270f446a78b051b7d064e0c982930326355c2ce829587d20382149c0411aad0a2636c8262832735840c986d91aae098e1e88adf1f76123420884b7178109860fa927c8327355c130819303bb01fc0ee41939ac2064c6a98591005a0b448e1860f0c221b2c27990f51b5a2e0c8884193805a354c1e881932385069e00983cd1e821b3c0d342619aae09840de8263051201fc634428980fe06f4144428f810e0134194813285130f4416892051f7651a43ad84b70f5603cc9b193b90376319a131c07f18c109860fb83d11aa6355c6b0802d141e1b2c6b184f304b30f3479d42518d9a385a115c6090b11089e8cd90a2840f1a9c15c41df8a7206cc52641dd837a318a0e9c1dd0d01071e00990b507920f9c1c0837f0a2e11c423a87b6837f19d484741bb8b220f9c7108ad9037506f60128b991ab106ee2a08170834f07dc8f9419fa22635620c9c6110bfa064c6d98b2501e5065630485fd1b5d064e5078d88831336ac2fe8d6c82e3004c2c883e7079a24a4881416f869e35620adc189030e057c333863c8293067c2b88f7a821312dc2ce84fd0d9a144c291899b079a274c82240f38d9a0f34597848d077e13aa075c47908ee0c02073c3cd268e1e6205dc02d083e36da05cd1cf0d7102ce14c817d27010266326882680df004c83a905b0ded017e4ce85611349014e099894a8097069c9f7401f86a21d0a00ec19b0bc5006627e8b908027004c029804b00be211442980190e42215432a8b6f04ce4b0a00cc01300a6012c42288530e1e2162009c0130096017c1de836f06da0ed437e87330e52039c00c85370bbe0074148806f0482198400f80bb10a6216452d830b01660cec15e80eb0d4618f434686e11062205441e80b9013103ae1378bdf18824b740e98816817714dc1b7836b0a9e156c17b817d0a6102ce3ce882d0f422054073830b003a0a4400c805f00261bf433d86190c8a1b842e38886803f01bc02f804b003d01be009805f0e52216400e80190a6e039c009805f0e521bf4185806f107a042434a88531082296c2ab82ee80df007400c86fd00de21040598831102a0c0c8d240b381ce0c2c00e80190a6e004c02f87290dfa214c52d88430aae1b848d2861d10221fa441e853f05c603ca037c0e70616007400c85370026017c39986fd10820a441b7836b057e202c7c587a10a9e0bdc3c4865d0a620594970401d8026017c39988548033004c02f873310aa214c00c88510cea007403780e70026017c39486fd06de0db442c884110760c2c8d291ed103228d43be883d04861a74171863d107e197405d815a80df007403786750026017c39483bd06de0db41da82e90bca07a435f883d01ce017c1718227146a381a037c0e70026017c39486fd0096065441e82e90212216442085c1060a0bd200fc1950c2a20f200ec05f0cea19841b7836d04821af431e40198026017c394854f02922142009c04b108a017c00f80130032007496280b300a61b3402f80eb08fe21241b7836d00a61b2435e816f108201bc15f8843048618f433b867102e2212a037c05f0d7a1b24368836b00dd03ae02f83bb075e0dac41b84850cbe03ac02986d10d7a1b340b78841059201be0378be11c4605341c688530c1238720b7c05f0d7a1b241b7836d048218f433b8671052a0eec1d780a30f1d026604c884e8213017c421885305c6086c41f40eb81662132073c04b108902e632185530cf502ce02588450e4a214a037c01f003a004c00c92c500be0eec1b7836d076a2dbc31e88591fca01bc70f404b8172017c075884900960ebc00983bd06de007c00c83b5003a11dc96280b3021209ec138908101cd042605c805f01d6212432f804b00a60d7413382a316de21543848858817316cc02f40b380be004c00f8019003a02ca025c01301d6017c1de83bb06de007c1b68019076a007410a804b0e561cdc0f48849258a2164429865f00de1af431e867515b23f9405c404b842a017c025814d02de197c5b7810882df)) (q (ReplayFast.packedGroup 6 0x470c7dc84230c16042403f91bf199504261e5810906f50d5e20694710c1617d4015842300fe335c664880706833f3c7d08bd885b7076c0e481a700560b6c11d83cb0b7a13f41e8843b0a9e51c43058e170d9a0dec26e85230a26266c4e98483082e466c372873b0e7e0d5c34442db834e0f4421d94710bea38520edc1db034e16f468d41db87a2069c21d85bd1c25072601581a70682076c305845108aa44c401581c90477102c01141c98a9e0fa41cb802b07a248147dc8759096e1f1c52a82db0476423484d80f7039108ee6598cab0d9a08ea22ac5f5226638c2228c1a703b6182c2fa834107a210ec0159133238211420edc1a708aa3c2c3e387a926c6076a22ac1a71e161f1c3d4936307a210ec70443418056069c2de83d1087601d43ad87ab26c60d02228ce171cce0f3452a86cd0d863982224c5230a2632d2220c4f3049110ee015860f277510e61948fac884f115c8df938707ca0aac88d82090eed0dae22b91bf07ca201c7e782ab0312400c34f91dc869313741b541bd88b606220d3c1bd07a2069c2e88022834f06f40d3807f07d20dc41cc924907a21d5c3ad87590f661eac3e3904d1e9210cc220919912fe244401e91e3018106f62138bc7034e06f46df84270692414c637442f80fe31ba1a4c215178e0d22213c427034e008c0de8dbf085e414c21c802517d642ec07b83c91b7a115c2688fcf100e184a21ccbfd18f510be217903118dd10be991803d0775109e0de8db686273a6c620861e837b10340de81a723b201fc64641bd837a447c189436b8a3608540f483591d2e43d43a091d68627069c0de91d9042a07a40dd807f07d232c45948399130a17e41b58cb2837b069c8ec807f042a07a40de9471062646fc83b9107007a0eec59b431380fe109c59f8cd30bf2335426e80c718b60c4c5fe8cc686270f441b484b906263bac1f6442780fe00ac1e8814b1f7212e45fe8cc8883b08340df9106837b01fc10a81e9195e2ca40a591071961069e0d382950379069e0d381bd07a2098c36683b59c2e13147dd436b82221f8a0d3c3b51b7e0dac0de83d1005a219c27e8fbb277612dc308829504c603cc36c8e05173e069a1dac3b506d60f440de802d10ce13f48898fbb277612dc308829504c603cc36c8cd719a22d1c0d343ef90ce37021dac36b07a206f40168fbb27761b2c3088295070206f427983cd07a23eec25b80f304c61b64990838ba90644ec7814381898e008a1b5c3d1037a00b450741bd870206f41b58e870716414c8ec8c9e86d70e2c1c083b5083a0dac6e68c71178e0fba1b5c36b081b1fd4011436b87020ed40a5838b07a210341b591d919350dae01593bb0a362e842fc8e171d2e0dac87a441d876a0e0420e903118e11076015842288170f446e243b587160e048298e10871738241c0c381071600ac1da438b87160e0490287590f8e00ac0de83d108464a3c4338fb91d723b1476084c708ae008c08887ac880f1aec39e438b870200ac1c583b58bfa470a1c5c381005606f41e8838b08463ee477d84b7098e115c7b280228717444c015905309ca447c66943819b6e36fc0de8dc307020e2c2178c6e87172f1c8188023223e2ff46fe43818bfa4a5c3e287b30f9a1ffc3e387f31b7e0f441b484070b1a219c82b8cbd1aa219b400086910c9249cc1c584270a7614243f0874b20362c72188c429131d06f60de8e09070200ac205905306223a1417784231cfd0c4601583d12386108c7dc83111cfe131c1da440b9742102c206819305de326c8188e7e881b476464e440b80560f448ec91c308463ee43028c99098e385c1dad45500450e065d08dbf170e4764638803507260e020dec3d1037a0ed401591130816108c4338fb9098e008c89d8eb508263ada205c3d1195a104c433840a876b36dc0dec3d1087200ac90287590f8e0f241da85cf08464a3c4338fb9098e008c206913b18623be477e8591037a0bc21dad2050eb21f1c889802b07a2470c211928f10ce3ee43c984c7004610740c983b4883b523c663438187920f9c1bf8381083a143c3bd44399b7e104c829843923b231f221cc40718dd10be8298dbe88470f4403644138b3a13f40c9440d87264e4a16dc2db17e9102e6ef9113195d101e1e88405804a219a1f7cbfd00450f061e88a7c838f0f9c0e383c1073d0f6686a8c72878342d481785210ef60e121dec0e11c110eee1e88d10876b0bbc66243af8d9a266c3f143ab8c22335a1c8d461159d078689c81e127850e360fa935683270f9c1e6859103760bc456c819287070bbc5a44193834e34ac0c94349869231d21a0c341195d0dee2c890f286df165c8c6422b8456385c1998e0686d7146c1b5436d88ae0f940c4436ba3ae09bc13f81e323c90d760fc8a6a869301fc6e34345969237821a0c07f1cc90cfe1f48b491c5d0cee10681be85b70f8c56e8fe484570cbc84141dd87c62b6479e8188832b183c9de4023804635620c9c6d90b69008e0ee802280db12e47dc40239aa601b40c98023032a08ac85a860907ce0b4483d84f30a2e3c2c3e387f30b46162c9088b6513a508ae0ca83e707920b6c11582f10b220adc293846f0b690b6e8e18001216a0f241e882d120f6107c293851700e22dfc07b89d328be0c64242848b1b4a430c46384cf140d06560ca8609238600ac6a041bd88b2116c8cd90f4832b) (ReplayFast.packedGroup 6 0x193c3d98f8d220a43bc92541dd802607720c5c0011cf2453464b414980023902029c3e7041a46ec2c88ad907960bc471086c7031602ec0a48f7b20ea09f41358c0900a5098e0008e0c84470004714413d866e088c8b5813c84a3023c01041d98e5247ea0e4c0bb20e9062e8ce818880c301842b1893882bf2c3c703409f9c3a08aca238d68813b057c01b81c11be6062c17a809d013e0e420c6cc89189a39e40da8dca817709dc7bd8f24800302ec00082da817702ec0128beb1fd602ea0bec6110bf238520b8c759249102ee0b88001017620ac14a40bb800202ec1f4817d039206346468c91278a0d3a0c6c1c9000232442fa8001051206340ec8c828393098c36986c10b3a13f41e680bb21fe1454495417d851200040be81c91c0e327c12881d981fe03f40118805189d072613186cd005a00041e89469141e0eaa0bec0011902098c366859d09fa000405d83d128d206543088cd1168e44420b8c0011909043e17f894a80e303dc019813508a1000603f80bb000212840be81710b3a0fa41de400185a605f40b8805107a2043c703807101fa0724000901d1a11000603882d307a201440b8817d021e381c07e81c90c024bc49dd87c500021ecc1c48bfd203a10a468341c98b3a0722038c17102fa0b4c5d080bb07a201dc3ac87c725e22f749218e8900e1043e16980db02fa05c405d83d104ae043c058841f0b3a01440e4c3e903b248ec0e442d382fa008c19f82d31c0d0cfe1e88d3485a7008c169817d067e03e436a8cee867f02ec011846705a705f40b8859d07d2076497887c70eb2011c1698fef1c0d0b4e0be817107a248ec5e88ba1017600cc19f80f905a6340219fc17107a2180403841d981c2398a0bec17d067e02ec0ec93c2867f02ec0be84a1004605c4304946907a20cfc07b80f910ce000467983bb08a905f61c080db067e03dc05d83e928b241ec20f80b102fa4f0a1c0c33f017605c401182d101ee00cc1c0838d076a11464d0808f20f6107c02383c1830602d21dac0f901fe03dc30480bb25e21f1c3f990b5079241ec20f84f30a2e16a4355848b09ea2d3c4e9438d8702008c07c82d101ee0e3436a8cfa871b05c430480bb25e21f1c3f990b5079241ec20f86d509e6145c2d486ab169a274c2454381817605c43049469004603fc07c82d107d20e5c1c08d7b05a200cc7188ba722190e060198bf91d1a347c02382d2867f0f040b8c07f017605c4250833e82e30e040b885c1067e41ec956838d28163a121c6c33f20f605c42e092ad09e60e0420f8e5124c21f143d987cd0e8e17f429c91350aca10d4570433f867e0e0603f8380833b02340ce438187020e3470380bb21f605c470483d1005a098c12886cd01fa03fc70b80230bf211c21c6c381017643ec27e828903ea04545e881cc870302ec0b88381076a076428e838d0bfa02ec87d94691c324f0c07f8022876b0f440b880bb21f60ed471687950002283a1dac5fd28d10e060b883d10bfa01c2128c18d04c617f42fc825082e301fc0b884511c260e040b884511cad0e0627e817108a202ec1e884a10912388c1c080fd01fe008c80e83b4870313f403b80710eb2183c3e38c3d07020fb2244c0bb216a13f424480f720f6107c20c86d50a2e4fb4a02900301b6008c07c8b5b07ce102a244c0bb0942119e85a841f022a10649f6853524ca249a1c0d24307010ed65ad924287173ccc0424171871638bc1c5846709fa02ec1e881d9091205c47478d35091905c60ec851d205e47940b8438b867e119c27e82630d9a0f441da82630d9a0f442498fbb28d21844263838b0045124e13186d3017614740ec83d1205e47944e98fbb15be12dc20885d11a2a008a246d3c30045122628e838c88cf119c71784671c5a119c704860f01760f44244802307d25162244c489149e3862244ce3103ea1442239c3cd241111c6610841108e1119e14a84fd01760f3414482630d9a119c2448bdd1d0e381c70b924307ce0bc42c8802306c20c14239822b01fe2802244c2630d9a13f405d84930912008c2468c452485124e783848d8c2251a2244c13504c61b3414483e906f626840c692210c221d643e38383249e3bf2233c2630d9a0a2401683d108ce381c70b860b031a308407f80fd0822008c238d33d19dd119e1e8819488ab1ff47154451a1f602ea227c3cd268d10ee5ec842f88424612211cff524da45e2158c419272a0ac49f84417883e103636a87988817107c4e991c92421071e1e4803b038d0fbe37e84e08633107c18c88c686f70f3422e82f0812707d4049436f873e26121abc6ef0bd10d1685a803b24ba50c486342db81760fa4068423b87ca115c0c4811109e231420d3c2f108b611641134109905e42c205dc0bb2256069a05dc0bb021210ba0edc0fd1c3d02ee05d81db021236d41e68109034e48e43e287c305e20bbc2278dbd07ce0eec24f803d022e020a0edc1091b6a04240d383d10c1e2c146e140bb821236d40ed81091b82069c91c87c70eb204242a783d12476219c03b800101ee0eec6de8db7017641ec22b83c915860dbc24541db821236d408481a707a20fa491c87c70eb208ec7018c7f068a219c00083bb188637fc675913b03b508ee0d3810907a21e5400083ee83b748c40114109834e44ac08441c9872e4e4c64a41098392076c0d3802b05b608ec1ab802b07a2))) (q (q (ReplayFast.packedGroup 6 0x3ef200cc01d0b3a006427583e38b220f9c56c8294876b0ed422a89a50e1226a21dac999132a1c1c4c94357876e3f621a2c3e306ad0ac66fd82b083733c8c0dc42819ea212320eec71b076907362f3801c82eb09cc0ba41c9933640d20ddc3cd0c4106e608a81cc832b0d64436417584fa05d2017c21912bd00762ce801909d60a04366802f21f6167400c84eb05020bbc0e4802f032a06e471f83e7041616440dd839b003a3b247378611095906ee1f3859109aa2b6492181ba803b0074566419585de167400c84eb0502125c7bb81dd005e16440ca82b70d8211bc23b8e3f01b219cc1a285d9242106560ee802f079a43fc2ce801909d60a0436c849709da065424f8495096e105224ac19502ee3ddc24a80d909c63de425889ee89db077412c4415882a12c41988976892f07742ce801909d60a04017859107ce2b64276892f2376177c24b854889db47ec1948327204d07762c8859d003213ac14085b1005e145429281dd0b3a00642758281039316c42c883e705e207244fd44eb89fa30120ddc36103760d8a272c0231b190a061e68591005e16d41e682f108b60a02271ce6b097e39b2258c60d0c223b2220ace6b082a39721e8c33107a112b67648ed1230e3a8a0cacecf1d523b7476b81951c2d127e7488e1d1c3e3a2c0ca8e06892f084404e449592e226543908992892729c44da442d95e610b457a44138826124c38d87211355124e4bc871312f506ee14f81ba891b20247ab8186877b1c641de40d9a0d603645c28723135912264d289a90dfe269a238caf715ea1c14559446792e2264c387899888ab1c7c38689ac88a30b1470e44498d121cf2161c97712d60b0c4d3401d8c4a0a7c00e442d8dfe2bda173c2e7085a1c8438789ac8867110c4a8442d934a1c2c4d44413934e269438b897687a32a6c54982c715790ef638f872515810eee1dd8a0313ce085c4fb43bb8776086c10c89e08777277c10e89f4876b1c0438c8ab483a3250c0e8894087570ca403743979312261c37f898a872326dc542843d14ed0e36387898a85cf25dc4bc870712f9017e02f85630abe267a00ec2e703d63c6400e42d38eba40249ee42278dba26ba0d3d271253e407a0c9c6a70569062e6268d6c80db0ca48fd402f805e0b4a003c0070a1900be2ce84fd03260064036802f171e0f342ce84fd0316069c6ec418b803201b40178c771b7e0dc41cd818b1b92079c626860f1475062e1bd818b05de339c0118bb11bcd01b6017806d0032321a036c413044e0f4c013806c844f00bc1c683cd0b3a13f400c82f105de116c22c8c0b044e3a821c6c0191fd61d6c3d5936105de3b421c1c7c70eb249a21c0c3e70bca4e6c813402f803200bc71a419587a6065219fc765092100be00c802f1b71078672e91451cdd014e2768082805f014c1c18053005e167427e8019240a1d6c3d590e503260e02029c2ef0032014c01181e1067e4514713433fa40a1d643e3833f249e3b4219fd2050eb21f1c307923d1c6d0786015807f1cda504c2608fb880a7167427e804707ce00642c8913b010a080419f837103c230dc0298381a9063b420f0c07f17aa0784a2c433f808e0f9c042820100fe44ec2ce84fd067e0e0461b8c0f04463a8a1c0ce5d17aa088a19fc59100a50bfe26584c11dad0bde30789fe85d34a3c76b42db83ee16da169c0191c690ae69bf80bb0dee27ea059c0db20f6107c0888bbf016602c212ed2f708561164245425385ee07920ebcbfd044506ee0fa825280a700c41f380471fe22b6415987df2785006600c8053042a07a40dcc3cd21fe297428a85250d8224aa029c0190b224d54029414989864f6a029c37b05de000470e81b919be052400c821503d200040dd820d07ce46ec1e682f10b22014c33e85b500de11bc1948145001a3c520ddce291b764cbc72141b9803205240c5c20d07ce38847fd921523763dec33e82b88293006410a81e90375048602183d881270f3470085b4803300640c583cd008e0f9c90a82f11fe244ec042845b0242024c1749399051224c437b850a8127062c00c83cd05e2116489d83e71fe204842168ffb0126516c0a485cf2276088c9e1826f03c90526000839721f23aaa049c047032600c41594019879a0bc422d8459003200040498b7516e644bc6c0409381260f34178845d000210a425e918919ed024e1e68591052e052200cc01906e20e5c12e818b079a0004178838308b2117421581b905d2024c1448a19013e0d842708fa5153e10cc55041b99a9237c40eb8ce8803309740c58001003206e414ad11103250a261e682f108b619f4140c5150a4a24aa049c3cd05e2116c22c859101262edc94e425da40a1d6c3d5802d06ea13cc0b283cd0b223cec31081f6844700d406d811115a2107c83d842b0891062e00085910446325c12e8d690316397c1e682971cee0a0473c837b1a0a49a407c912c84bb00041118c97079a062c72f800124922b7c3ab84110f6631449808e7683170a041e680010446325c2c890a51b96062c3a687b326020972140c22317420a040b28192850300041118bd7174244446e5425d852e39da111c25d0002088c79b8c8884bb0004644822304ba000482e8e4284bb010c2ce85c10a9e0a22111c159044506e633a828104f619c45c981b904b900662ce8b5100310a2692480b7153a2b7c3ab875b035e) (ReplayFast.packedGroup 6 0x774004860320c2366c76483e7085212f48c48d2d00e31b5416f400983ba002425e8d5a801304840ee8993008e01f401a925d00e2002427283d708520e1c6a4837d240a3f7c22391c708a61d5c10081731b3d00261e4803500e2138492e8391180e002485a851713a60e0421291170c7a1af427a848b1a46045408c92311c3a3e0481b4381a16a011c01a838124b900266218de50012348a1c8c03500e2011c92e83d7085246241be8387a16a0e0610580cb131d0df66218ce9240a3f7c22391c70eae080469883a902e7162c3e1838080e3366c7648429231234b46218ff50daa042c79480711419032e060843104da032c344817306ef2a1422189b6841729cc56d81731f8a0082004c02b041600247d343318c06390a17cc2f908a1048682980d120a607746448dbb024238d2190c4291bc901a60238068862b07e41c84313886209b420442d383f2289a105c1b31e35080e72080011dad07761e88e4083471374490417d8126447c37e801903460bdc0be81db8dbe080a0bec1a302fa12ec00c8eef1cfa1bf417b809303b61b6470e83311566082c6f641a380321bf40d18f8f0976125c23341a38032068c36f81dd040712ec18941dd8346024c10a80ef02fa1bf400c85f3184a080c98584bb10d649440ee420387964a149d841a389c605f6049911f00321bf40d18f8f02fa4db400080190dfa068c0be86d30d0642c476d41a381260b4c7d480190dfa080c28d817d0346167427e84ad09c2122433891d7056e286c08982da85a700640be86fd06420c5424441db8dfa2bd418981db0dfe0b4c579417d834600640be41a38126447c0d1849f003217e43058e5285a719641c385232761068e049911f03461b7c169432181260f2c37e930b1ea22b4c1cf837c86271bf457b92511f1e0c4a169c5f90dfa00641698f8f13510b4e00c85f90dfa0b4c4d48315a4a2104a169c3ad1351076e37e831483470b4c0f881db0126068c1e984bf00320fc43e3875900ea3fac01580b318fd0c562388313875a21aa169c95703b7182c0ed80928407437c7c78fa883bb2664380899683b7447c00c8e52834712c40d1809307961bf400c81f3062a12fc27082d2834707cc15e8093003217e430587670625024e0498e410032024c0d18e4d03b613c435c41db812638aa0d1c3990346024c00c8da71ad613ac6c141a38126390404981db0032068c37e83990a16387c0ee84cb0666140c70f41dd8666132c75c86b90f9e1dcc26a41db8346024c1cc80191b4e360c01683d50bf2288419041a381260e6400c81db03ba387c0d18e4d01fe02e601680b883473ae40d180b9004a01fc65541dd8032024c1cc81db03e6077410185f907aa132c1bb42d383e61b649e783cd0dfa120c216893d08e1080e0f98c39037107765fa81b883b7369c6c18cdb07aa17e4262802d06ee076c9c540938a0a077427c84c304060e6428886df05a6145437e822b06c211741f78019012514561f78bc285a7080c1cc84f903ba141428883db0dbe38341698cf681272ad486f8f8f0125144600c8e7d0a1a34c419b84c30dfa49243ae90090a16135470e450d96663e0493442d389862ccc229811926821daa0eec4f904060e6428281dd1c3a0ccc26182d30a0700b407f80790eba402426ad44527b90b4e00c81dd1c3a13541a7833309862864281802d05a601e2281c1191a45135619984c301fe48843ae900927ba045c08c905483bb1bf400c84c30a061b7c27083cd0dfa07cc18a86d9279e4efc26a848315f6198c38981dd199a2be2281c1f30a05135637e84d515ee0cac7c7879f10d6256c1184505840638a227cc3990406356a276d0df0de61a840c442038732080c308849f8dfa1384256420387a612fc10184f90406141c1e984bf07321bf400c807f093e1b7c1a7802307e21f1c3ac84ed1d164a4c65444ed879a143224fcd8917fe32c4012938b01fe14247474203873217e424f84ed0bf200646b1802d04060f4c25f80190a2203fc282451180023a52101c203277d0dde0f9802d07e24e2c3e380f70f520dda286c01903e60c545204377a77e0ddc3a8450b89c22f0a284c1f3037114167db9220895b12fc4c94399873212b472044eb805a4ae2256c39907a3000471b4399900a12b41b384eb0a1217ec1cc83db0dbe00b428580190dfa0f3470e850519ee114c07e80790eae1efc2c589a90df20c8c9288f8f04d20f448d485b48a1712b41e683990dfa006436c850b21be048c2da8b951911142e27585090bf64db2284c50909d60e6403f88051c6a32248158cf68a130e6470644ad9c520e6627586fd003217e425692511f1e048c90f839915aa2b5c38b8aa2895b12b4275450780023972282c3151511048e37c879f02460202281c019185606e227cc3f109e305c43e344eb8032391c00c84eb1c6113b600c8e1489d70f4c62c44b18dfa006425844e38032391a26acaf724a22aca0b3cf51152e294c0b38b0289631b649aa811303e60d349e890df2232089a256c5f926d9127e00c85f91c61124e4e28492882b164c2a642f785ee1054721449784160ed2131c2631c15125670e80011c3500be49a8495138e00ba24ac977042e258a246c3cd077e116c22c929d0b69115671f80011c9110562f9860d1cf90bde30882f70bf23a1a0c9c19303110eb637c86f304d2188c342401d875a)) (q (ReplayFast.packedGroup 6 0x47e00c8e3c817302e400083e9003238f401492b881e70c4c05cc12307d203c4070812307d2006405c817701e20dc407980931c2d03f68d1805281730fa400c8001024639cc09180fd01e200049c680231a060fac07c80b91c2d03f609180f126f2381c22b83cd07d200646288111023e10443d692911c2e1eac3e483f31a1603f47d2417787aa0f4c741412381e200a41f4817700320f34091825d00021dc416982ff07da1f1c3ac87a906e60dd420884f3244249a407f93bf0f32343a169c3e900321dc4079425d82460fa400c80230ee2000418e83e906e2024c71f42238412484a079c0f3096e3eea091c22307d200649c684c7000238f41ea812307060fb2111c457079a0fa400c80231f9e0aac2689387100e3e84241820917b23dba0bbc0f1008205da090c3c9063103c607883068227044c99d40f186260634090820d00020fa400c81e90682008c078822301fe03e471186d51a51088e2638025044503c610680f105d2008c0008025098e0dac1d283d31a4a03e412e90bb022e1d6c78a8f8d261d03c6011802505a604b42318f15002a00f4078906d01ee45b2169c36b074e008c00083e90792004c1b7834901ee03e45aa80390f36107c83d82d3069a0e7a1a4c1170692008a1b7c4570792004c1f383e91e2a3f9c00a800d009e2fa41bf83851fd60e7c8dc90a70ebe178420787f7094a0332111c22321750dae01180251b890d3604890a68693034c263903286830fa420e8fcc85d3107c1e4840c8297044c1a684d123c104860c681210046054401283d51b8904861f4812106821dc47e6800106923fac3ac87c714aa0ba2090c0011c7a0fa40688001024214046f5412187920dac090800102963b4a1a0c8070682109a1aec27d21a10d4608a8750867b107ca454331883e35f2189c001190d0426352810883270ad4352819285a702bc59c90711e190ab606e815684bf00e4981892d0a360e7a12ec0d3027603a63b6876f0eca3e348d980e884471d6c3ae8f8d2012034c8369259027505460008e3c8247000467a41098d4e062206dc18d1c5101f60d9807c803f036c08490fb01b604248a28035003e1bf4417801905ee011c89d8123076a122417386d913c6054489f80668213007c06d913b0731036e08480db02ed042672280db803e09740848223006a1bf406d84a1105e0b4a12ec223006a007c37e80db094220bc0848e790bfe39ac33c83c904be044c1898fbf1cee0974156431397ae2e8436288c684bf17fc33c81fb15090426084801f044600d437e80db094220bc12f4109803e036c11184a1006a1bf4417810885a7181400089a50cf239ba12fc6070002269433c8e388213181c4d286791c85036e08480db05a6007c08480db0c0a000490287590f8e48fc89d8e6c8213383406dc0db003e088c12f8607006a1bf43cd8393021236fa12fd2050eb21f1c3038ff281b7036c111825f072600d400f86fd105e181c1898113083e1bf441783c924ba0dbc99d842b066219e44ed8ae3086e2bba198c3811dc90c4e3038e1d03fe1ac44db8a85150e11142218a7b08ee29ca12fc01f0c0e0d72111c22304be0c4c12f8e0904463a7400f425f84be0634111425f8446007c3088e7484472d2471441d7a6264fb2066c3c90b4e497200fd13b019a00240eb859d09fa000483d80db21f6107c0888223016209bc3388c1b003e4e020ebc009019a41ec06d90fb083e3cb4088852303ae02c41378671185e007c12f43218a7210a457540cd819a000471380cd0002002400c8771063a520c76b431d89ba03ca066c00928b2011c01880db272641cc0888ad1056615f421591df185e1f7c0a980cd0236410218ace7b0627000473843118a0e397a169c0011b9100261698009060f000470542d3801238320d1c03520f6310c20f810b011e0f02004c00901c2068a004c00901c238a2117c4bd27f5082e1eb822e834700240c6c0011c4d06063a1831d0e7505e60128c8482431f447f54009824200240bbc0011c7505ce6218ce68243002409081dd0046182491e87c70eb23fbc3b283d3098220740018491000233d436a8e1a8243077400481210c120f4c0008173097221a46dc417387a612e491a87c70c121d6403b80f7006a036c83d841f15a202c42158181070d048600481dd0002321c1e9840481973ca4409404989ba044c1a8801f1fc2491a004ce4502420cc409080090092032c80a8e43191206dc15e8165026a255c49f8177210a259c4ce84f70f023d3414383070679032e0908331024201240c681e705a50126090833103ba04840048173062601241888ecf180a301c0d14049806a4bdc21584311f8a0304313863704da09f402486890f22032c0bc83551c8505e60bc837714e5032e97b84250196082a189c173001204840ee831506260e440fc8a77064210a4764401f89ba1b4400f439180ca0e442df83111d92379427d89d8872307e41c3ca73136e10dc53b431582e60024090837901b60dbc21581dd062a0e1c7788ec9248e10a40ff8a76870f0c840ff92471d9e37e421481b314850c865138a7703660c8218aca2f06290e06764837d88522744577844315b50dbe3138fe882e7002406d803500d100260ee8121001205cc3018d9b1d92424465f417382420dbc004c41f0011032e21586270c6e032c296407da402450a004c3c90242) (ReplayFast.packedGroup 6 0xb1c2148377070605a42fb81de858f1f5429c82c706fa0e0a163c5570ab2291212ac49506ca274c245831908522aac55482550e5a28bc5588a310b8e15641f84255955e1cf41918a9904aa0b1c0518a9086330ddc18c83830bee14e455b4255955a26ec2218aa483df01fc004419980fe007c02381ef069a28bc32b819883df408412a835a82c701fc0b181ef063a04b42278008863b058c0f783c900fe007c18e8ad30b9e04cc1f284570312139c25684a70ada0fac88b8ff8895b01fc00f81630266115c1e493f8863b1b4499a87ef026507be1e4803506fe0e4c03f86fd05ee07bc01a83c906fe0e4c33c82fe85ef0bdc00c84c307aa181c18e41ef879200d41bf83930dfa20bc4d24163806a0f24569804703de0f9422b8bd30312139c25680c5200600840d0841902c5130e30685ff062912b61f284570312473425a84cf0bae12b437a41ef808e07bc0418115215d07be03f801f09c21b440238083022a07ba1a6c96d12f210d44b7426380fe098a19fc34d069e0cfa260c13705a512fe1cc8137070502b600a800d015912e62768af0814b1b4405242cb85960622258c58d05d112ae366836088c3331429c8cb685970b2c25684aa85c318cc23084ad05c212aa256c4610d3e0622252c6370b360b02203d19b0dd2101a209c3c509050186a1f89a906563e3c90f841280bf017c4e1806083ab12f408c92210eae1d743e1900927c607547d2423b82220f341f2812508ae0aac7df8fe70f5a3dbc13883cd0475082e229820a85a30fcc1a783d082df0c1c1a782e8807f05bc1f6402787320e0c01f82d0800f06c40138f8d0eea001a1bac04106e90f7e36c846f056e07da05dc01907be0f1c2c8851b13f602ec0374207a87a081c0c444a18976422214bc3c5052d0ae682e8d58848b0e7412241f580320f7c2c884a1057207d42394487878e2f921fcc0190cfa1b3426c83f906f2121a250c9fb017647ea24fc9fb0dee0d5c13b8f7a892f11740c4842f01cd10ae22e8188857f34648488d1c818310ac0608ad0850b0a140d982be8923243c4b7843712d9106e1e48039083e042c04786d509ea03441d8c0b516724b721c4c4cd08ae40fc9594071879201c2196c429071103261ef86eb09a6208c19683b1076624bc86c85df0192174a0d5c03907860e3c0d5841b06fd112e1e282de882f0f0c20b438987121ee43e9844a88e312dc0664467829a2c9a232c0771e3a4bca1b4c0ff18f101561e3805483b717040ed42f987ba0be2105c36904150ebe26e83ae884b3d54212417d891e05f21abc3bf06ad0cc61e4833082eb09ac0ba440988ca49ea050c0a100310bc620482f088c741f400c42459e4200620add41502b5069e12281a6813b18b404e4451a6163d444f644479f1e1bcc3508482885b17cc33c86df134a487c4d4442795be036a212c809261602c2022c3c1008a036a206c6df123910261e38018880b089c52c8e2487eb2a3c515821d15190c2e266894e85f3133411e830b129d000600082f8813f000404f43f380023bca1f8c0011ddd0fbe0008b5687db00046cf43eb800230ba1f4c00118550f560008eec87a700046fa43d180023b2a1e0c0011c890ed60008ee6875b000477a43a7800236721d2c00117ad0e660008d9887230004755438780022fc21c1c0011dd10e060008ef686ef000473b4375800235a21b9c0011b410dbe0008bb686d7000467b4351800234ba1a6c0011a610d260008ce886830004699433f8002348a19ec0011a090c760008e788633000477243138002366a183c0011c690bfe0008e4285d3000472342d380023b32168c0011d8d0afe0008de4850b000476441e1800239aa0e2c001180d06360008ece82e700046ed4169800237c20a8c0011b95048e0008df8823f00046a440f3800237da078c001172102e60008b92816700046ad40039912000600080b30172000c1ea85d081730fa405c807f003e000c01692b91aa502ce1f4811f000602e41f48b488007063400080b300060fa40a84023803e354a001c0b920a6000c0008baf07d202cc05c80f1003e008c1f380f30c12000416890010f8e1d647f7923105d20484687400387d202e4078801f0046131c0798609000205a40b983d3247a207443487c700060cfc091416981e61824078800107d202e400f802305a202cc80087c70eb21fcc9028b8f02d105ce0008de70b7a3b42090c115024105a61e4829717d2162c8278ad282a3006471d412382e602e2079c0011c1603c603f80b88167054400083d501720dc41f480f30166007c078802321f605a409184c710d105a687d859d09fa1b6419e84b70a7a21a45c7412387d202e400f8023149e375a059c0f3017243ec09180b30046131c1ea8fb9005636e2091c41f03e60d42079cb9d1c7503c62fe85ef1ce202e42fe85f503c102e600080b9190d001e0038168817303cc05c80f10246009403a87590f8e08542ce83e9038a131400441c5817203c41fa812281e70b4c09180b901e23fac3ac87c701e6182417f8123017203c409281c50792115c1558fcf052e0afc2c5946306de01345c641c59fd61d643e380010c1216740e290171fa60a1477142ffa002008a091c001190e000471d812305a702e407885fd07aa402a079c18d017302e41f480f304bb085407040b9800202e4643417781f2313a091c00107d2)))) (q (q (q (ReplayFast.packedGroup 6 0x68e1e381a303924bea0e1c1c319a217dc66b41c9899a068a0e1c5fb0c1a333a0d1cc9302ae012c1e38c81272e318c19b81c3199e0f8430681a2838732049cb8c63066e055c02583c70bf60f840d1c4ed12ee3d641b082ed0911055e0ab8591078e0db20bcc3c709b21b340cc415783be012c122414b87c20622093c59108290496286812481f703ec092c497189d012e81d83c7272e318c1f0812507fe12dc0258b411686332465c8061892e48b4627404b990204941e383e1202613b49cb8c630196322c02580611975012e64083c707fe12dc214922d131e26440d185cb0b8e45e44b0804b131904961f09299078e0f841ff90130189018636f85fb00c1044e0c9812b063e021a087c1b5036e350a076c1b5036e3722016c02d02f103761e283dd08ae0b2c17084a501ba400c13c86f481bb0f741c440d78052439a063c2ab1f9e031c08983e5100e433406b40c7818e07a410a827101b9031e06383e508ae049c06ec113024a0f94076825a818f135c09283e50226043c7ff86e708ae07bc06e84af06b2052c06391e1100e055c801935d092a3c5c051863717b2166c0fe818909022962087c12509ae0f944039387021e1bb41939006821f135c09284af14c60f9415640dd824a135c25783e503de043c5318807171a055c802812701b9043e5fe81c3021e07a412e8386821f043c0f7935d024a135c25783e502ad070e089823a821f049426b8113021e00ec15b83e508ae3ffc92e92110dce1d8a087c1ef024a135c257811307ca478c00a800d009e0134801845717b2189c31986370c76049c7ed810f01b603840e191e123ea166c14d836d22b212040e4852a83df135c09291cc822746fc177903b01c2036c7e784d105de115c8f1804d024a0f248018fa10c4e044c78984828247063409191131c2d0796182848c83c303e4015878300f1068e58b8b15052a314c62e83c507c2404c81d8c5f18ae032c0d141df86f60f842c88ad905e24e5c631845b08b2077c87a83f9233603dc58a8b2b000a2cd20efc2f10b2202841e580bb04b20f7c2da41d596762d1c5968b430be60c820d3cc93160e32320c1c6df0305068e2fd86df085212e20cec27d009a0e2a0a1c14321a504c609893ca83334924597875b077e1eac22085b483070f6c214853922861eec3dc87ff0fb6127425183a9022e476c2ea40d78dea04c406b4169a23a12720b1c3e1208d007e03f801e827b05a479b8390823f15642b18ab882370c9c03740c58b220bc47fd8357060a031207ec3e101fa100a073d1ff0df6035e1938086818b46e42da409f87160134099828c81230f849be408b989a2892004c0030012104420f8426810310f44ac40358f36036a011c5b709562982004c009006a008a03ec1b30bee0892011c07d092a008c07b8263001201fc00f804701b602cc1748b4924421d7c3ae8fd12012039c1b5808103ba0f945ec84550bf6132409e408180fe007c11780b280fb0454011c00901b62d2403e80910116008c0238031056601fc00f83cd01660dbc1b5802d1f4e07741f2845703124554894407d804600c4131807f003e02bc067807d169202cc174836b24d203e43ae9009250e11545ec81dd07b6075203ec00901b5008e00480e7004500d600c80239692036a010c021136629e42218a6e804300844d8843d14e9008621b843513710026004820f001209b45698047033a4a7a004c03507922b4c2e7807f008e008c13d802100fa020437e80090d9a4a12040c3c9006a0dfc1c98ad3004609dc7bd80470102084421c85e0810300d41e4837f072620bc03f807d008e2b4c0118021003e111c08d8a95066203648578373031a0d0410180f7000901f6023803515a6008c010807f003e01f4270402184ee0f949f4845726be04c490884b509ce031480180210c662bf415b859a80fb133c03e80230dfa09ec2e7807f0a7a002203ec02300fe01f404084cf0862002404f832b079209ec2e78ad30a26148c4e98269006a0dfc1c98689222e101a04fc269006a0f241bf839315a60204267807d00fe011c04f8fad0012148c34485cf0a2609dc15b81e50d9a3dec08d84cf04aa14bc14281e0813f0204267807d079200d41bf839315a609a403f831b0652002436685230891020622a807d806a0f241bf839315a601fc00f80470dfa20bc270807d2535008e01a83c906fe0e4c569807f003e011c0b180230dfa0d8404f882f05ee2a9c06b808125361382040c07f003e1bf41b0809f01022aea06bc07f003e1bf41b0809f15762a9c03e8081887e2aca03ec07f003e1bf41b084e109520f9422b8227053a197419c86da804701fc00f804708aa008c03e81a3026501f601a83c906fe0e4c56985cf07ca115c2678bd905c248442418fe509ce1b24296863d0122011c010818302ba069a011c45507922b4c01183e508ae1e942678bd905c2035c908402382c610c401181ef092a0f2403f81e1003e1394197803506fe0e4c56982b70a460a14040807d2042019429a852e80fb01fc0238067033644fc2484023879210c422a8163006a0dfc1c98ad309e601fc00f8199023e008c189839900fa002208fc49500fe011c197837701f6068c19e407d80320adc1f6811f0bee01f20ccc03507920dfc1c98ad30b9e01fc00f819903de006415b86cd0a26148c4e1825520421ce41ad829f05fe) (ReplayFast.packedGroup 6 0x3de48bc41b3802e03bc2704169802e03bc270813790d60ef409b871d0e2a2aea09bc3bd157a1c8c5854125826e0eb2083c017007e03bc0c6817d037103be0778017020e069c06d81b3024903be083801701de142400b8107036600fc00b8495002e01fc00180d3034e036c0b484b701fe51140af41b989820b420d9c01700fe106c00b810701b606cc00c810282d3041c00b81690032069c06d8103002e069c06d8169036700649c6807f000601041da909107a1069e00b807f083505a600b810708ba042c9a5807f0836049406d415fa08604ea0aac4bf0769041e08e8359020e13740aa412580820b42081c21506ea0e9a07acc29129503be0e2834f06760fa2071c3e102ea083404393070a9218c42cb933e81373bfc9d28ed280f7137c082401796ba005a038c1a71b49005e10a81e900e201ec10683e1025205d40df81030506074c23d808701ea0f1479c83ff03fa4c1c2b7801680f701fc0774071a72e01c41f0812901ea01fc25980e3054208dc11c83c508563fd48bc807b09de0b8c04d84f480e301c497c8103271a1be41f0812901ea05a453383c50862068c092815f034f01046c1415f80fe000c069804102be3ae2092c1a307c20ffc25b807f0006169409280d3034e010475341a780860f5c214832d13a21c1c4ea41a380fe000c0bb80290306062c09282051b25062e0699091081a3b7a0c1cda51da63bfc069891d1d26245c3a685c70f4d05de6c38eb721223a920b4d38d00e2393c97c80f500fe000c53381691b624244770416982d20104754416980fe000c02090911b1504a60268129010504161f083ff08020f0c8b3407180fe0f840388f4a81eb040c1f0807f253203d408293bf089e0de46f7410587c20f1c16f410387c20824095808681eb0f8403f80f5047e020c094810304de038c08281f300fe000c93c8b64820b040c315842282070f8408183c7092d040e10a81e881eb085408181e901e9040e1f0929904de040c082816916ba0d7a0b4d11507c24a640818105078e19c400a938d00fe000c5ae89f900ee393c5c190911835041600a81f3277e15f4119845d00f60b62081c62b002a0f8494c811d020a040c0f993510afa47ca07ac04d07c205d414181cb07c20f1c3ec8113002a4e34065911502ea10ac22e91e7024e03d423c807b081208dc175945282cf149c28d81e682bf17b448b410f821e062a092cd89008236ba07dc917121e0874483407d80fa03ea084c6d904c103ee01483c5099a031c22b8adf16d21d3c3da8d5909fe358a03ec2ef018e40ec7f683a6805b000c01680d306d1002e00590e880ef01bc113402b842e28ea011d3a521ba3a4a002ca950526100a001c003024a01f46318c8b0046321420b8177189e00146434023804600ac64080fb000601dc0af8c930c0e01f4631812519160f141f0850d2492313c3af842b272a1fdc2c593df18dd01de0018077272e318a03bc003078a03ec3cc8177189e01dc3ae900902120494645822f190504be09782de82bf136492240fba62603ea0abc26f04fe078c5d4405589a601547f14125a0760022084c02b190103ee20f8c848047008c64740ef87c2039c6f7409181220f840ba820d07fe021c98384a9079d01261ac841d205208346048049046a073c0fe40e7878a0f841ff821501de05d479c8b5d041a41dc0df8087001a11d498391b9070902461ee900c80c3042415d405588020f0c1ce402b800640ec645800307c2008c6478c87019600ac214800307c2404c64984bb0046323c64680410bfe19e40c18c85192241dc577800d105d00ae97c8ce2804702440158023192207c4004911501ce018426c8055050203ea011c0611916055c649807d18c632040048b2316420f841e38023024a3212011c157004600aa0abcb23164200ac00483c709b21b34246814b082605e40ab40e780120f1c07386a10b2a052a073c00900c20f840734157a3ae3212030cc170011008e03e80090096149c64081570386068c011402b98de000c030802b009608540af8467078e02449aa83e116ba445479c939706da0624276830508da11a42da89250af209bc13d8b4706be089a030c15f0056012c1dc821508ce0f1c030816708a6313c591849682cf44542668c8a80c344542668c8b02be3214048802b272e318c0259115096e2d742c583b906ce085423383c7190e0f5c214806102d22d1c36f8b4282bf13a4015409183be0062015c00300560f1c26c83e10d9a266c0cc8c850122062487a845908b62c848cd4091877e104c59091d680570244640800303be070c0d1802b0122057c0b281e71902289c0d98b3b0371057e0b281e702be289a011cc630b6e1b6411580228123000c0ef83e1078e00ac88a8b5d099a411c79c8091034e32947128e1f0dbe17cc586880913ae059a0d3c09100060f8488a84cd16ba077c82393bf1ea203ee6458c930dbe2c3464640918006077c0158b430a12329a03ed397000500ae0018c1707c200ac0488c8503be05d42a5821501de4e5c63183c701962d7427680fb0806322c0ea807d191a324c36f85f306662afc1148a8881f7003441780fb1c9e33246628461089903ee10a80ef03aa03ec0d38c8681f7318c03ec0fb197100ae015939718c603fc64080790ebe3f4419781ef00fa32320f7cc9103bf02840ab409186e202420e4d1671e71)) (q (ReplayFast.packedGroup 6 0x445c26e86ab1ff2063424a85ed1e8901ee0058049001a017c03f80030962082a024d02d022e00342298215001607a403f8003060e0dbc87084bb00921152022c00b008901be005800d00ab01bc059400d802e0dac005d3972076017c03d80550016039c97c83e1002e404c04d868b105e09b4006805281370f0c1f084ed02ea4be42a5858d013636446c78d970bd642ca04dc01719b601fc001820b1b461dfc727407b80aa002c0738d6280ab002c073807b1c7a01fc00192f9004a0154048c0f922e9015603f8003002e424467e805519f101ee00592f900f601fc0018025002e3a4c011874f0eb20994039407b802e33d403f800301a60f0c1f0802501f201cc3ad875d1f1a4024836803d0106045c09d8071896e0502005cb5d00be010400b807f0006002c66d903b057d002e1f0805f00e2045c043820d207601ec6c1800b1b1101ee03f8003004a03e40399087021901c61e2805f00f640ec03f8003004a393c661807080f7002c03d84b7097a3f8c6c4407b88a601fc001802521c235fc07c80d318f1002e03f80030b1a082c6bf807f00060094005406f81f201fc001802508a6412408c80e880bf0f0402f903b00dd017e1f0817500be029c03f800300f6031c7698eb71dfe0f0c97c8a050a96026c77c8e4f0f7614e42f986790e8e15ac0da8dfd08a2268a03dc0a700fe000c012807b0eae1d6c3d98f8d019e3a4c0718ea480f7024403f8003004a01ec95a80ce81c7017c03f800325f240ec04dc09b1df1033e053807f000636bc6c98d87274a4be46d4407b8f7a1d546b0805f00fe000c0128e9320763b4a02fc48f00be0f04037c0a700fe000c03d810725f205da02fc09108a6029c03f800300be311c6248ec107e63b7c1e192f907c24c0421490911e0a05d43dc8daf0fa6038c50290eb1e120d4c25d87af21c2033c08b811102a5017e1e0848f014e0f840828ea507864be476c805f1b26038c502806f1dc21b7c081405f80fe029c0828ea525f23b641f08091000603e406984bd02321d4c83d879b20263d4402f41058122114c03f800321220c3c9cb8b5d1b610246053801700fe000c1a88d211a520f841e192f902ea34e40488d372122336c071807b140a1be469e854b160e34fa048c01706a2029c69092f91a720f0c694807f00060094063809119b6008c69e40a7802e08540a6812507820f840ba8105014e2d6c69e90131a7e34a40858d37100e309a085c3e120260f1400b807f0006123c25d86df0852424406584ed15ce136c66d40f580fe047400140a787820f840ba8125042a0534053880702620a0c31786730711029e10a814d024a0f0408283e100fe000c0538c3518263124229830f2026312a053c215029a04941e0810507c205d407a820905060134041810b16ba029a085c3c107c205d410a814d024a03d41048283009a020c08b80bf21d6041403f8003004a060c08584b720c9042e1e08b5d021503d61e083e1042a05340928175010e3f2c07a410b842a053409283c1020a01fc001845321c2364c0c58ee081eb0f04085801707c2021c03f9093022e08540a68125020a000c01280f5030606b422983c507fe12dc8708d9301f23cd2082c3e102ea083403d8087037e45fc083810b01ea04142f083b3055d04961e081250dfa4e5c1f0826904da0dc400b83c520760ffc04a805300de204c0438015001a08340d182a9054201dc23e8477167104969cb83e1002e01fc00183c5202640ec1ff8db11a7e3c0425b811d81a63e0a005c0f90015043603f8003004a005c68c8ea11d4e1634005410587c20834085810c81c70f84111407b81c60f0c03d40e3a42a08540f4841d018e050441280e280f741dc10a81e9242a107406383e102ea07241d9909f021a1524318807b0ded01561f0817500fe083402a9077068a021c0488105028e3a6207ac3e1002e03d2086c20d0bc9042e1f08017051e100a083c3e102ea005c1069077010e01341fb41039f622c3207ac403046e021c026817e81df005c19f409584da4592013c6fb0d3e06f200bc1a7002e025424a80ef00fe000c0128027003206a406d810301fe01cc3ae900901ea045c0968041075a05241da40f5802e025424a8027003206a40d380db020603fc03f8003004a01cc3ad8f8d041a4c3c78a403f879a125a013c10b002e069c7fa811d012a1254013807f073600fc07f8922812b02540d48095021a4e34077801709c20064013807f0836109406d83a100820ed41ea84a10759025601380ef002e04349c68107023a049404a815501ea138425d81db07e219e42128af2824b005c083811d271a03bc285410788ba163a07ac7f107e617cc1ea4027900a009a036c4770d3a429c1c2402780da005c01f80ef00fe000c9c684e1004e4244083409581de005c1b98125070101b68bc8095041a03bc22e938d01ea01b400b807f000651fc27080d902d1025610683e701de11749c680f500da17942cc83b30bc206fc00b8019042a07a432a857520721b6c04a810d0b0e1f5c7e1823080db3de403693d481eb4e3410683e701de06e40d280f5271a0f9c07781b3068e29a413489f3032645e20d2d38d002e03bc03f800302d30dcc7279091031903d69c6820d037e0f9c077821503d205a40e1842b0b3206942f0854322f20c5c15a834b01e9070e9c6820d07ce03bc0dcc3b30bca) (ReplayFast.packedGroup 6 0x50c40782b120e212cc273809c811b01b402b809b000203e4934875d2012412481d80a080af015c03680291d2605c43a7401d81a601b403f800107c207a401f808d023604ec07c926909923e943ae8f8308224024050801d029e050a046c00102f201b605b8007000100b625e802c80b70f140524043877e0f1c1f08d2b07fe0c142da403987c20bc40b3401f8002001c02d8003008e4a9c01882010566007c1e28039072a010c0368ea3011a3d3c752408d8002001c1f0803f20263464754860d066e13240f0406d8002001c00f805b00060f1401c83950086011c01882b307c249243a291330eba3b64804803f02f2349c76e80f9250d010e5f79133181d00e679c8000803f016c00181651ab200c4000824d2786136c1ca804902a2426a000c001060d006603082fc8003002487e8001016641bc0044001803e000406880db003e000c06380e100321dc400bc0291fd62b7c3ab875b0f663e343cb40018002025c07080390852007c06380190ee2000c02180170822035a01cc0c70122040a00bc001012e038408890c5003e000c06380930245000600f80030086029c00b806d061a1e6c01c8111003e031c1cf80c1000101b6001910f020900063cd907b0af2147c287859d083e0f2401c8111003e274c2458f65222e01b47fc80cd0762005400d808d00420bd41278000802f029c83d84f30072044400f8003018e005c05c80f120ba07b46df80f30a1e147c1f380c10815029e00f80a702b20f4a053c41f003e097c00f80030086031c08683d90769025e00f800302e6444c0834091803e000c063813c80eb0c2415180ee800f4be40039011000641ec1e183e1004a05a404881b7189a14a428b852701a6025c20f8039181a303c76c812113a601d474881890ebe1d7419780ff0b161fdc8048471027d024620f816b07c241ec27990110006001c0b492f9012203b4293810f0232028484a823d019203dc23280a68233034c03f81e9004a12f4090814306d2046408b8ff5023505ae00390110006009404b4169800e404400180252212412a04fc015011a014a005c00b013d03f600580fc81db002c076416780160e2a091c00b0245055e005908a8097002c0254155801650720a9c00b04a50546005913e829b002c16d4149801608aa0a3c00b03090516005903c8287002c703413b8016385a098c00b1cd104b600593ee81c3002c07041258016468a08ec00b2575046e0058d02821f002c738410d80160c52085c00b1ad9041e0058310820b002c1d2410380160dda07ac00b042503be005835a81d3002c1b040e780160d8a071c00b03f5033e00581f6819b002c0ff40b780163822053c00b1ce502860058e6c8137002c6b34091801639ba03fc00b17a901ee00581ea80df002c0f1403b8016079a00bc00b02a1004e0058dc8800f404400193970076005c83d84f30026149c626807b1fd64174003875a807741ec28d80139ac2005c83d84f303da358c005803b071e004c7f587570f6601441e1815700fe2d7c6a3930100de352a03fc19f002d00ee00980171fd61d6c7c6907b09e631348288007800e351a009d07f00fe41ec28b85290076005c7f587570f661d7c3fb83c305722dec5bc8d912602368c00991d50c7a117c160858b099a033203fd07b09e6005c0f68dab20ba3652037c0130355005e00b80570016382c00590c920f60f8406380cb078620947a880bb1c2e01bc00580c71c22002c33c85ff15de10a4707406f8016031c7408e711d0a12ec214867909b62b9202bc00b1aa5005e005802500a241ec27983c307c24e5c6b892f900de35b46b3853900864e943dd87bd0e8e1d5400b856900ae159c22185eb07fa35bc1bc8167147d005e0058d6d274a1ed43f984f3002e149c9798d6e80f702dc6c8406f8b3e152c02fc04f080500161f0800480ab002c0ce4049809e066c2014045801609ac13b836280830eac08d8086804719d43398355044e311200bc00b021d00360fc800b801a002c60b8041002e008c66d800b001a0f84050807f000635746ac8d6308a6404c1878d6480834e5c006403585aa38fa011c03500fe000c00683e1001602840129013182e01048488e4d0046392a020c00b014238fc71b8e39085a38f201ac00b001a305c01a800d07c2002c98c84b7002e010467a80f51c6d010600b807f000642440228cf8806b003497c807f0006389c8488e2a801b002c050800d018e05ba00ec4c9187d0036005800d0d9a0104005911f00690036024800d001600d41e6821503d2015402f851b003a16dc03791e504f619c41f5822d00ed01be28d801d1f520f348eb89250906050c0a2405f80aa01040054055801a002c01a821503d204441d74049801a002c01a83cd042a07a41db83bf08b201247d485b501260bac338819507d5012600581dd0d9a11ac024400d80160774050800c809305f422a403580fe0e7c01a801706d60c1c03f80030016077401293010f6a1d643d4824909e64efc68b84948083024c22a400d80aa03ba005c00b001a010406381dc8083002c1838215001607a402f801700fe000c02080db00920fbc66d80ef02d6071c1a44049801602cc022c07f00060094048400d80de017c005804900f60b4c2c681c5008a0f24006848f042a07a403f8003004a00e43cd907b0222107c1cf850f0a3e03044e98f650916))) (q (q (ReplayFast.packedGroup 6 0x4e5c1f080090db20f34025806b20763ce402880c5008a055200bc06d001e1bf4000939707c2002436c83cd016e06ec2668591002e004c02a804b003b009c0228050802f024c000400f80024e5c00380090db2003c6b28d5709b202da007c001000e003c719801196ba0002007c00107c20f340bc800f002240ec0628f38801f002400b8cff24d21d7480480f92092003a00bcbcd000200c41f0803e802300049cb83e10012011c025806b152a40ec5ae808301fa015403781451c9e396472a8f29089e05845348034801f026c7274009800200241e68031009e002400b800f00720174008930b0d0a195c9d8401180ba001c0078009008604d4074813700be00c40088031079a00740a5405d8072010c0078149026a03a400b800707c200241e6868b00ee393c79c916708062a5406580c50b3e01740a2893680bb25dc08f896f08523b7201cc043026a005c1e6826d04d63ce4013c00707c2459c029845d0071004600893ce801f00c41f08009079a1364007873b0302009c2398289019d003e1e68009002e001c02e83cd09b2266c0188289091a052c03a8595001d01760a680cf0cae017203ac99b079a12345f68482802f012c00b854f07c2010c09a8009079a167479c8b5d008201d400985790ae615fc0a49119029a24dc4bb897d12ca25cc4ba8165035e19442e39104809f13341b68457031e0234217404380860374000404380120f340008031010a005c33880430f96052a021c001010a012c009804309b200c41f1848f002e487c88c804f272e00241e683bf013a080403781250d0e29a46bb90b70a3203dc012814d24a601e40d6857f0ebe3f4410f838d0441027600080850096004c02184d9002e4e5c07483cd005f3ce42bf802e811709ac15381270b0902160278001272e010c26c80e9091e00241e6805080571a2c7ab806f005501de1f08077044e058c378859105e203048fc4051800e0f8479c804122ce089c20181cd00de1a2a027c00100864e5c26c8d64808700240008007272e02dc6ab4011891a033a007c269054643c2004c001222a003c23582f108fa1b4c36683cd00020f849cb814b067203a42d780090ce23cc4135826903260354005400f899a0002004c017079a0964021800f08fa11fc004801100de01440c380a30925004602190ed002e013c042400f802e010c02786cd079a43b412c85b90da61b040618011001e022c8ab8088801f01bc092800e8023002405084e0801f42dc0289097001e00440ae80f5015e2b4413d815a80a3066c028404f809e011c90b905905320142045c0170d9a09641e685b921da030c36980890116045c000806b22f20d742a3805106aa26841dd806d021604ec26480d302bd022e13780d50129010e06186cd079a43b412c84ed002e010c06d80d9001204ec0458c4d013a11fc068409d8d9a389487691f3079a16e4242809d058a090496e826f085d027604e8a3281b70f3400b86cd04b243b42dc86d309c211f4050c0071e72028402a916700a6059c13f80d4808700ec023800901b61382004c1410011005e00083cd07c200c41f1801709b21b344cd81810e76009c21d836c802f00c41f1939707c2010c1e69115099a032c00b86d308fa11ac23b8305067216bc2c18049007200548a883a304f6002a00bc03107c6012c266939701d2058c1138e4f1c4a0f8406584b7000e0f3405082c301be052400b40df92ea25f44b785c70932126c8708ee280bf02dc60140438cea010c0008031052a294402f854c808719d431c859300020f34021814a802f362c6d980171b2d037681d93971ab903369cb8d58802f0f6c00b40c987562024341868b054e0a8c985865725b209a404a933501c6064c52c81871c4638948348a8314be1c1454040bb8612039a016c309005900c61e28141272e18d4314827304e2099c13a824304820f8426684d90dee1a1c0738031008e0acc029803308ba357c6fd803908fa033405d4031a72e136413884cd04ce09d407386290d0e0f14120824707c203245c0807708fa11dc01840c9800e4e5c26c8271099a18d437b80c90052099c07386290d0e0b9c7279173183103261338275216e09c407386290d0e07a45b58c0101a60cdc4e089bd0e0e26fa018c0b1016a42dc01840c3a72e0002059c2d70b0d001602380c90009016e02d80b2817b05ec2b8803a80570fd405e802b154502f610c821b1459019e13680c3017a0c0c033816d02a5036e024816681af0f140a040d1945210fc511407b854242da037c26b04d203d2035c3e1008e0212001c0470062020c042806b064a000a028c05100f501a6028806e8077014401d400380d2000a035c06b0005019e03380028193037c001406580ca000a031c0630005031e1ca8002806300c400140338066000a023c04700050316062846281830edc24f40bb85f6101203bc6fd00ed02e61db81e4816f0f340cc40b3899a0372053d32b032d029605d81f4813f0f1417c408f811e027a050c113040d0276225800080b7016c000409b890e000204bc3c50615024e1f0929881230f9c2ef406b808e01aa033c04700cd012e9b8804a811b0f947f2407f87ce2b6202bc1b7002500b614f80e6803b10bc241401380024e5c028800107c201b41b883c500ae01fc04d801d021e1d14009808d02364e347fa842b0252028408b812b005a) (ReplayFast.packedGroup 5 0x544878335066e0af404c890a802b0af4009802d01760a8c17282ed120e2464485891b00ae06c4589400f80020f140384005800a2422005c0e90292243a002c00b01860004003891f000a003c4a48b5d01d2253416483431ae9003e0008b5d018600041e28009000a001c1f080e9013e44644a6804112b225743858a1d1b15002e484800b00060004007800504ae000c000800707c2030c6a2807d15be2d74208911901960082007c01302ca06c44998049053201a2005c003018600044848013057a0f844a48011001605940d88933009200b4034803b129a0c0413482a70a9e256405484450e1625544ae84cd03b1002e484891f000a252415e828b04961e343b4810101ca002c18086d7001e1a1c4ac844512aa03ac219400f80020f840618003001e24cc1538959087a11144a98955099a0254409400f929a004c10e8956801700041f080c301760a8c4ac8445087a110c4aa895312a213349408812800b034c001c0c30002001402383e1078a00c40638f1f02ce09fc001400587c2002c05f8047152a020c03583c5000e002479c903b02822d74031806513023d540a3842b001e059c2cb8251003604bc00284771ec6008a007c1a104a1002e06b83c507c2133406584d9008e020c0038009001e0034005803300ce014a007c00912ae24244a9813101920202005c00901c6203c0064009801e005c37e800107c2002436c83cd001610041fd801d005e13b4113802b007200d400486d9003a1bf400083fb079a0f849cb8401005e13b41139119004e005485b8a6914ad00563388001080200c41f080090db20f34134867f00de00fc044801518aa018417e847908da103c894814a807f09a400083fb272e0f8400486d9079a04cc9bd842b0b5a022a01cc0090db2007437e800107f60f341f08401005e13b4113802704da09f43458687021201a40534035800210041fd801d005e0f842188f29009a0494044402f8dfa000401880090db20f341f181cd00ed007600083fb0dfa00c4004801d005e0f8c052402f8002100400e8ba30dfa0fec1e683e100121b642768396803b00049cb86fd07f6002436c83cd0b6a16dc8fc83bf21be04743eb83968017003c01380170dfa000401883e100121b641e6903b02820104005859105e211cc8fc83e3039a024403f80b9017a31340e8400b801e00d4000903b002e1bf49cb83e100121b641e68055003a059c00a802f061200b40aa800b0166251a017c3e10dfa40ec0208227005e44640968ddc806b00041f086fd079a40ec020939700121b641358a63008a0d741138a69089d00761e6800120761bf49cb80090db20072013c6fd0002)) (q (ReplayFast.packedGroup 4 0x704043805b130210ac27382b08017002407140058016000c06980050002030c004800d01c6003c2e0880f04ae02b481d80fc801f002400280e3001a075c004800501c600340008031000e0f840618d8916da095c9f684191396108481c8297011d002e0028001078a0f84004800f053a002c48582f30cc22d7436d400b920a0004061800b057a0b244878b5d01d1002e007800b000a000c0098009002200547128e230c0e245a00ac0150a9e0044001801305da243c4888017123215fc07d40178006004c00080070186002448b87211b1636c48da8f84802b004406192d912320054176890f002e36b43908916802f000c02b8907007605ec48a855d122d005671286791af1003e48280050002246c04b800f12160b3c5ae8001078a0f8406180030082247400b890f002a03a200bc68f050e1c1404c400f8002025c48d800b120a00141e283e10186004400782bd059a03a4487400f8082446448e89190dfe1a3c3208e250d6e0b94414890f1efe0a44906400b800a000c0098001078a0f84061801100160af40078913099a010448e8015121e0cdc00d891b0d1e005c16e9119121a24643208190802f004400083c507c2003c48984cd0082247400b801b81860014008800b001e244c17984770161005e48d868f0006004c06180050016) (q (ReplayFast.packedGroup 3 0x2c00280f700020f14003800f065e034c7498a6d2046007c09f81391d523a846ec84b7022e1e9475380590be206b4001802506da115c2c5800c801f3a4c745400d806e000c7f5875f0fee00242d18fdd09e61aac05581568017030c000800b000e355a005c0030052001407b800100e603743ab80cd0f664c0400140058016001400180c300020f8405f90b7054a01ec001801313ca2532005c0050006030c00083e1017e42dc14d826904de01ec004800b001a106401b800f002a08f404780b4802b0f1401883e1084240e40c4842b08de0062007c003018600041f080bf216e0a94134826b04de0f1400480f502ce) (ReplayFast.packedGroup 2 0x1408a800b000600240088007000a03dc00083c507c205240698fa5244210443ad875d1f1a40249b38a6d204604e401e8e4f022e0db40c7808925660a742eb8f428013004c00140078016000c00280f70002001c0048025001a42ec3ad8f8d1d263a92006c005022a01b40018feb0eba40243ad8f8d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29962 : (runProg 6 (evenMask 217) (s29962,get4 s29962 0) p29962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h22 h36 h38 h44 h71 h72 h74 h85 h99 h108 h110 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s29962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨(R (R Z2062 u72 72) u120 120),Z6566,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,⟨Z2871,Z7562,Z2871,Z2871⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z4292,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u91 Z1392 91),(R Z5497 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2375 110),(R (R Z6806 u21 21) u85 85),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3096,Z7679,Z3096,Z3096⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4728,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1552,(R Z5857 u120 120),Z1552,Z1552⟩,⟨Z2560,Z7333,Z2560,Z2560⟩,⟨Z3266,Z7847,Z3266,Z3266⟩⟩,⟨⟨Z927,(R (R (R Z4862 u8 8) u36 36) u72 72),Z927,Z927⟩,⟨Z1761,Z6346,Z1761,Z1761⟩,⟨(R Z2694 u120 120),Z7445,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3546⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5192,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u110 (R u74 Z2162 74) 110),Z6611,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R u121 Z2930 121),(R (R Z7584 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4408 u120 120),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1426 91),(R Z5710 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z6829,Z2406,Z2406⟩,⟨(R u121 Z3143 121),(R Z7736 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u71 Z755 71),(R (R Z4754 u8 8) u72 72),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1591 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2583,Z7359,Z2583,Z2583⟩,Z3282⟩,⟨⟨(R u91 Z973 91),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1870 u108 108),(R (R Z6402 u21 21) u85 85),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2764,Z7467,Z2764,Z2764⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4000 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5392,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),Z6696,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2947 57),(R (R Z7607 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4552,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1503,Z5750,Z1503,Z1503⟩,⟨Z2444,Z6861,Z2444,Z2444⟩,⟨(R u110 Z3192 110),Z7766,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z804,(R (R Z4796 u8 8) u72 72),Z804,Z804⟩,⟨Z1635,Z6022,Z1635,Z1635⟩,⟨Z2621,(R (R Z7398 u21 21) u85 85),Z2621,Z2621⟩,(R Z3315 u120 120)⟩,⟨⟨Z1015,Z5011,Z1015,Z1015⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6440 u21 21) u85 85),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2806,(R (R Z7498 u21 21) u85 85),Z2806,Z2806⟩,Z3663⟩⟩,⟨⟨⟨Z181,Z4104,Z181,Z181⟩,⟨(R u27 Z1364 27),(R (R Z5460 u22 22) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),Z6779,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2979 121),Z7647,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z608,Z4664,Z608,Z608⟩,⟨Z1534,(R Z5807 u120 120),Z1534,Z1534⟩,⟨(R Z2486 u108 108),Z7303,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3233,(R Z7795 u99 99),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4818 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1656,Z6296,Z1656,Z1656⟩,⟨Z2662,(R (R Z7420 u21 21) u85 85),Z2662,Z2662⟩,Z3380⟩,⟨⟨Z1035,Z5077,Z1035,Z1035⟩,⟨(R u101 (R u71 Z1988 71) 101),Z6494,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨(R Z2854 u120 120),Z7529,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1182 71),Z5159,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2093 121),(R Z6582 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2875,(R (R Z7568 u21 21) u85 85),Z2875,Z2875⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4308,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u27 Z1396 27),(R (R Z5505 u22 22) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2379 110),(R (R Z6810 u21 21) u85 85),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨(R Z3102 u108 108),Z7684,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 Z703 74),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1559 27),Z5866,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2565,Z7339,Z2565,Z2565⟩,⟨Z3270,Z7852,Z3270,Z3270⟩⟩,⟨⟨Z932,(R (R (R Z4866 u8 8) u36 36) u72 72),Z932,Z932⟩,⟨(R Z1787 u36 36),Z6362,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2699 u120 120),Z7451,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1229,(R Z5324 u22 22),Z1229,Z1229⟩,⟨(R u44 Z2175 44),Z6622,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2934 121),(R (R Z7589 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4464,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1430 91),Z5727,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,(R Z6839 u99 99),Z2418,Z2418⟩,⟨Z3155,(R Z7740 u99 99),Z3155,Z3155⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4761 u8 8) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1598 91),Z5992,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2587,(R Z7367 u99 99),Z2587,Z2587⟩,Z3293⟩,⟨⟨(R u91 Z982 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7483,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4016 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R Z5404 u120 120),Z1307,Z1307⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6704,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2951 57),(R (R Z7611 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4576 u36 36) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1512,(R Z5765 u36 36),Z1512,Z1512⟩,⟨(R u44 Z2454 44),Z6876,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u110 Z3196 110),(R Z7772 u99 99),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z813,(R (R (R Z4800 u8 8) u22 22) u72 72),Z813,Z813⟩,⟨Z1642,Z6238,Z1642,Z1642⟩,⟨(R Z2644 u99 99),Z7403,(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3339⟩,⟨⟨Z1021,Z5021,Z1021,Z1021⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z6444 u21 21) u85 85),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨Z2813,(R Z7503 u99 99),Z2813,Z2813⟩,Z3691⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4156,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1379 91),(R (R Z5467 u22 22) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2356 110),Z6790,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7651,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4680 u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1539,(R Z5824 u120 120),Z1539,Z1539⟩,⟨(R u121 Z2523 121),Z7312,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3241,Z7810,Z3241,Z3241⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4838 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6304,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2671 u36 36),Z7426,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3456⟩,⟨⟨Z1039,Z5085,Z1039,Z1039⟩,⟨Z2011,Z6526,Z2011,Z2011⟩,⟨Z2858,(R Z7535 u99 99),Z2858,Z2858⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1194 71),Z5180,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2117,(R Z6590 u99 99),Z2117,Z2117⟩,⟨Z2879,(R (R Z7574 u21 21) u85 85),Z2879,Z2879⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4328 u22 22),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1401 27),Z5600,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2383,(R (R Z6816 u21 21) u85 85),Z2383,Z2383⟩,⟨(R u57 Z3111 57),(R Z7701 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨(R u27 Z1566 27),Z5872,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2571,Z7348,Z2571,Z2571⟩,Z3274⟩,⟨⟨Z936,(R (R Z4882 u8 8) u72 72),Z936,Z936⟩,⟨Z1857,Z6370,Z1857,Z1857⟩,⟨(R u101 Z2729 101),(R Z7457 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3572⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3883,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1249 u120 120),Z5365,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6676,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7595 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4504,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1483,Z5731,Z1483,Z1483⟩,⟨Z2432,Z6846,Z2432,Z2432⟩,⟨Z3173,Z7746,Z3173,Z3173⟩⟩,⟨⟨(R u71 Z770 71),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1621,Z5998,Z1621,Z1621⟩,⟨Z2591,Z7375,Z2591,Z2591⟩,Z3300⟩,⟨⟨Z1001,(R Z4957 u22 22),Z1001,Z1001⟩,⟨(R u101 Z1891 101),(R (R Z6417 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2796,Z7487,Z2796,Z2796⟩,Z3641⟩⟩,⟨⟨⟨Z141,(R (R Z4032 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1331 u10 10),(R Z5412 u120 120),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u37 Z2290 37),Z6768,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),(R (R Z7627 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z582,Z4616,Z582,Z582⟩,⟨(R Z1521 u22 22),(R (R Z5779 u36 36) u120 120),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u110 Z2465 110),Z6880,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨(R u110 Z3200 110),(R Z7787 u99 99),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z822,(R (R (R Z4804 u8 8) u22 22) u72 72),Z822,Z822⟩,⟨Z1648,Z6254,Z1648,Z1648⟩,⟨Z2648,Z7410,Z2648,Z2648⟩,Z3353⟩,⟨⟨Z1027,(R Z5032 u120 120),Z1027,Z1027⟩,⟨(R u37 Z1959 37),Z6456,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2827,Z7510,Z2827,Z2827⟩,Z3726⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4180,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u91 Z1383 91),(R Z5474 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2362 110),Z6794,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7657 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4696 u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1543,(R Z5834 u120 120),Z1543,Z1543⟩,⟨Z2537,(R (R Z7321 u21 21) u85 85),Z2537,Z2537⟩,⟨Z3252,Z7814,Z3252,Z3252⟩⟩,⟨⟨Z914,(R (R Z4852 u8 8) u72 72),Z914,Z914⟩,⟨Z1712,(R Z6316 u99 99),Z1712,Z1712⟩,⟨Z2677,Z7432,Z2677,Z2677⟩,Z3472⟩,⟨⟨Z1134,(R Z5091 u22 22),Z1134,Z1134⟩,⟨(R (R Z2035 u8 8) u38 38),Z6538,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2863,Z7541,Z2863,Z2863⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1208,Z5184,Z1208,Z1208⟩,⟨(R u110 (R u74 Z2150 74) 110),(R Z6598 u99 99),(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R u57 Z2915 57),(R (R Z7578 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4356 u22 22) u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1422 91),Z5655,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2394,Z6824,Z2394,Z2394⟩,⟨(R u121 Z3136 121),Z7724,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z728,(R (R Z4748 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1584 91),Z5970,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2578,(R Z7353 u99 99),Z2578,Z2578⟩,Z3278⟩,⟨⟨(R u91 Z964 91),(R (R Z4888 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6392,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u101 Z2740 101),Z7463,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3603⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z3984 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5377 u36 36),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2229 44),Z6684,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2943 121),(R (R (R Z7601 u21 21) u85 85) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4528,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1498 u85 85),Z5744,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2440 44),(R Z6854 u99 99),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3184 u46 46),Z7761,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1627,Z6014,Z1627,Z1627⟩,⟨Z2600,Z7392,Z2600,Z2600⟩,Z3309⟩,⟨⟨Z1011,(R Z4963 u22 22),Z1011,Z1011⟩,⟨(R u101 Z1896 101),(R (R Z6430 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2802 u120 120),(R (R (R Z7492 u21 21) u85 85) u99 99),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4048 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1351,(R Z5441 u22 22),Z1351,Z1351⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6775,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u121 Z2975 121),(R (R Z7632 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z596,Z4640,Z596,Z596⟩,⟨Z1529,Z5789,Z1529,Z1529⟩,⟨(R u110 Z2475 110),Z7293,(R u110 Z2475 110),(R u110 Z2475 110)⟩,⟨(R u110 Z3204 110),(R Z7791 u99 99),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1652,Z6280,Z1652,Z1652⟩,⟨Z2654,(R (R (R Z7414 u21 21) u85 85) u99 99),Z2654,Z2654⟩,Z3373⟩,⟨⟨Z1031,(R Z5043 u120 120),Z1031,Z1031⟩,⟨(R u37 Z1970 37),Z6474,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2849,(R Z7522 u99 99),Z2849,Z2849⟩,Z3753⟩⟩,⟨⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R Z4256 u22 22),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u91 Z1388 91),(R Z5485 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2368 110),Z6798,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R u44 Z3069 44),Z7663,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u6 Z673 6),(R Z4712 u120 120),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1547,Z5851,Z1547,Z1547⟩,⟨Z2553,(R (R Z7327 u21 21) u85 85),Z2553,Z2553⟩,⟨Z3262,Z7843,Z3262,Z3262⟩⟩,⟨⟨Z921,(R (R Z4856 u8 8) u72 72),Z921,Z921⟩,⟨Z1752,Z6334,Z1752,Z1752⟩,⟨Z2687,Z7440,Z2687,Z2687⟩,Z3508⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5113,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R Z2058 u120 120),Z6556,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2867,Z7545,Z2867,Z2867⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1157,(R Z5144 u120 120),Z1157,Z1157⟩,⟨(R (R Z2063 u72 72) u120 120),Z6568,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,⟨Z2872,Z7564,Z2872,Z2872⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u72 72),Z4296,(R (R u71 (R Z348 u69 69) 71) u72 72),(R (R u71 (R Z348 u69 69) 71) u72 72)⟩,⟨(R u91 Z1393 91),(R Z5498 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2376 110),(R (R Z6807 u21 21) u85 85),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3099 u108 108),Z7680,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u74 Z698 74),Z4732,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1553,(R Z5859 u120 120),Z1553,Z1553⟩,⟨Z2562,(R Z7334 u99 99),Z2562,Z2562⟩,⟨Z3267,Z7848,Z3267,Z3267⟩⟩,⟨⟨Z929,(R (R (R Z4863 u8 8) u36 36) u72 72),Z929,Z929⟩,⟨Z1762,Z6348,Z1762,Z1762⟩,⟨(R Z2695 u120 120),Z7448,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3550⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5318 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u74 Z2163 74),Z6614,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2931 121),(R (R Z7585 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4444,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1427 91),(R (R Z5713 u36 36) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2407,Z6834,Z2407,Z2407⟩,⟨(R u121 Z3144 121),(R Z7737 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u71 Z758 71),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1592 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,(R Z7362 u99 99),Z2584,Z2584⟩,Z3283⟩,⟨⟨(R u91 Z977 91),(R (R Z4895 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1878 37),(R (R Z6406 u21 21) u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7479,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4004 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5393 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),Z6698,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2948 57),(R (R Z7608 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4564 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1504,(R Z5761 u36 36),Z1504,Z1504⟩,⟨Z2445,Z6862,Z2445,Z2445⟩,⟨Z3193,Z7767,Z3193,Z3193⟩⟩,⟨⟨Z807,(R (R Z4797 u8 8) u72 72),Z807,Z807⟩,⟨Z1636,Z6024,Z1636,Z1636⟩,⟨Z2627,Z7399,Z2627,Z2627⟩,(R Z3316 u120 120)⟩,⟨⟨Z1016,(R Z5013 u36 36),Z1016,Z1016⟩,⟨(R u101 Z1932 101),(R (R Z6441 u21 21) u85 85),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2807,(R (R Z7499 u21 21) u85 85),Z2807,Z2807⟩,Z3665⟩⟩,⟨⟨⟨Z182,(R Z4108 u120 120),Z182,Z182⟩,⟨(R u27 Z1371 27),(R Z5462 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2317 101),(R (R Z6780 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2980 121),Z7648,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4668,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1535,(R Z5811 u120 120),Z1535,Z1535⟩,⟨(R u57 Z2490 57),Z7304,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3234,(R Z7796 u99 99),Z3234,Z3234⟩⟩,⟨⟨(R Z878 u85 85),(R (R (R Z4822 u8 8) u72 72) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1657,(R (R Z6298 u21 21) u85 85),Z1657,Z1657⟩,⟨Z2665,(R (R Z7421 u21 21) u85 85),Z2665,Z2665⟩,Z3441⟩,⟨⟨Z1036,Z5082,Z1036,Z1036⟩,⟨(R u101 Z1998 101),Z6496,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2855 u120 120),Z7530,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1183,Z5163,Z1183,Z1183⟩,⟨(R u121 Z2096 121),(R Z6584 u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2876,(R (R (R Z7569 u21 21) u85 85) u99 99),Z2876,Z2876⟩⟩,⟨⟨Z406,Z4312,Z406,Z406⟩,⟨(R u27 Z1397 27),(R Z5507 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2380 110),(R (R Z6813 u21 21) u85 85),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R Z3103 u108 108),(R Z7688 u99 99),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z4738 u8 8) u72 72),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u27 Z1560 27),(R Z5869 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2567,Z7341,Z2567,Z2567⟩,Z3271⟩,⟨⟨Z933,(R (R (R Z4867 u8 8) u36 36) u72 72),Z933,Z933⟩,⟨(R Z1788 u36 36),Z6364,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,Z7452,Z2700,Z2700⟩,Z3568⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3880,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1232,(R Z5330 u36 36),Z1232,Z1232⟩,⟨(R (R Z2217 u99 99) u108 108),Z6624,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7592 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4468,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1469 u21 21),(R Z5728 u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2429,Z6843,Z2429,Z2429⟩,⟨Z3158,Z7743,Z3158,Z3158⟩⟩,⟨⟨(R u71 Z764 71),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1606,(R Z5994 u99 99),Z1606,Z1606⟩,⟨Z2588,Z7372,Z2588,Z2588⟩,Z3294⟩,⟨⟨Z985,(R (R Z4901 u8 8) u72 72),Z985,Z985⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z6414 u21 21) u85 85) u99 99),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2784,Z7484,Z2784,Z2784⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4020 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1328 u10 10),Z5405,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6708,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2952 57),(R (R Z7623 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4584 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1513,(R Z5771 u36 36),Z1513,Z1513⟩,⟨Z2455,Z6877,Z2455,Z2455⟩,⟨Z3197,(R Z7773 u99 99),Z3197,Z3197⟩⟩,⟨⟨Z815,(R (R (R Z4801 u8 8) u22 22) u72 72),Z815,Z815⟩,⟨Z1643,(R (R Z6242 u21 21) u85 85),Z1643,Z1643⟩,⟨(R Z2645 u99 99),Z7406,(R Z2645 u99 99),(R Z2645 u99 99)⟩,Z3341⟩,⟨⟨Z1022,Z5022,Z1022,Z1022⟩,⟨(R u101 Z1937 101),(R (R Z6446 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2815,Z7504,Z2815,Z2815⟩,Z3692⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4160,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1380 91),(R (R (R Z5469 u22 22) u36 36) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2358 110),Z6791,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7652 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z647,Z4684,Z647,Z647⟩,⟨Z1540,(R Z5828 u120 120),Z1540,Z1540⟩,⟨(R u121 Z2525 121),Z7318,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3245,Z7811,Z3245,Z3245⟩⟩,⟨⟨(R Z908 u22 22),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6310,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2672 u36 36),Z7429,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3469⟩,⟨⟨Z1040,Z5086,Z1040,Z1040⟩,⟨(R (R Z2032 u36 36) u38 38),Z6528,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2860,(R Z7536 u99 99),Z2860,Z2860⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1196 u85 85),Z5181,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2119 44),(R Z6592 u99 99),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2881,(R (R Z7575 u21 21) u85 85),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z443 65),(R Z4344 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1402 27),(R Z5604 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,(R (R Z6817 u21 21) u85 85),Z2388,Z2388⟩,⟨(R u57 Z3112 57),(R Z7702 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4744 u8 8) u72 72),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u27 Z1570 27),Z5951,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2573,Z7349,Z2573,Z2573⟩,Z3275⟩,⟨⟨(R u27 Z941 27),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1860,Z6372,Z1860,Z1860⟩,⟨(R u101 Z2732 101),(R Z7458 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5370,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2224 44),Z6678,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2940 121),(R (R Z7596 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4512,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1494 u85 85),(R Z5734 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2433,Z6847,Z2433,Z2433⟩,⟨(R Z3179 u46 46),Z7747,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z773,(R (R (R Z4784 u8 8) u22 22) u72 72),Z773,Z773⟩,⟨Z1622,Z5999,Z1622,Z1622⟩,⟨Z2592,Z7376,Z2592,Z2592⟩,Z3302⟩,⟨⟨Z1002,(R Z4958 u22 22),Z1002,Z1002⟩,⟨(R u101 Z1892 101),(R (R Z6418 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,Z7488,Z2797,Z2797⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R Z4036 u8 8) u72 72) u120 120),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1344,(R Z5414 u120 120),Z1344,Z1344⟩,⟨(R u37 Z2291 37),(R Z6770 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),(R (R Z7628 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4624,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1526 u22 22),(R Z5780 u36 36),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2469,Z6881,Z2469,Z2469⟩,⟨(R u110 Z3201 110),(R Z7788 u99 99),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4805 u8 8) u22 22) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1649,Z6255,Z1649,Z1649⟩,⟨Z2649,(R (R Z7411 u21 21) u85 85),Z2649,Z2649⟩,Z3355⟩,⟨⟨Z1028,Z5033,Z1028,Z1028⟩,⟨(R u37 Z1960 37),(R Z6458 u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2829,Z7511,Z2829,Z2829⟩,Z3729⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4184,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R (R Z5477 u22 22) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2365 110),Z6795,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7658 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4700,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1544,(R Z5847 u120 120),Z1544,Z1544⟩,⟨Z2541,(R (R Z7322 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3258,Z7815,Z3258,Z3258⟩⟩,⟨⟨Z916,(R (R Z4853 u8 8) u72 72),Z916,Z916⟩,⟨(R (R Z1734 u36 36) u38 38),Z6318,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2681,Z7433,Z2681,Z2681⟩,Z3475⟩,⟨⟨Z1136,(R Z5095 u22 22),Z1136,Z1136⟩,⟨(R (R Z2036 u8 8) u36 36),Z6540,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2864,Z7542,Z2864,Z2864⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,(R Z5187 u120 120),Z1210,Z1210⟩,⟨(R u74 Z2152 74),(R Z6600 u99 99),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2916 57),(R (R (R Z7579 u21 21) u85 85) u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4360 u22 22),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1423 91),(R Z5659 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,Z6825,Z2401,Z2401⟩,⟨(R u121 Z3137 121),Z7728,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z737,(R (R Z4749 u8 8) u72 72),Z737,Z737⟩,⟨(R u91 Z1585 91),Z5972,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2579,Z7354,Z2579,Z2579⟩,Z3279⟩,⟨⟨(R u91 Z967 91),(R (R Z4889 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1867 u99 99),Z6394,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R Z2748 u85 85),Z7464,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3988 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R (R Z5378 u36 36) u120 120),Z1254,Z1254⟩,⟨(R u44 Z2230 44),Z6686,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2944 121),(R (R (R Z7602 u21 21) u85 85) u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4540 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1499 u85 85),(R Z5747 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2441 44),(R Z6855 u99 99),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3186,Z7763,Z3186,Z3186⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4793 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1628,Z6016,Z1628,Z1628⟩,⟨Z2606,Z7394,Z2606,Z2606⟩,(R Z3311 u120 120)⟩,⟨⟨Z1012,Z5004,Z1012,Z1012⟩,⟨(R u101 Z1898 101),(R (R Z6434 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2803 u120 120),(R (R Z7493 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4080,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u74 Z1352 74),(R Z5443 u22 22),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6776,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u121 Z2976 121),Z7633,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4648,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1530,(R Z5792 u120 120),Z1530,Z1530⟩,⟨(R u110 Z2476 110),(R (R Z7294 u21 21) u85 85),(R u110 Z2476 110),(R u110 Z2476 110)⟩,⟨Z3206,(R Z7792 u99 99),Z3206,Z3206⟩⟩,⟨⟨Z830,(R (R (R Z4811 u8 8) u22 22) u72 72),Z830,Z830⟩,⟨Z1653,Z6284,Z1653,Z1653⟩,⟨Z2656,(R (R Z7415 u21 21) u85 85),Z2656,Z2656⟩,Z3375⟩,⟨⟨Z1032,(R Z5051 u120 120),Z1032,Z1032⟩,⟨(R u37 Z1972 37),Z6478,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z7523,Z2850,Z2850⟩,Z3754⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4260,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u91 Z1389 91),(R (R Z5490 u22 22) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2369 110),Z6801,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨Z3074,Z7664,Z3074,Z3074⟩⟩,⟨⟨Z674,(R Z4716 u120 120),Z674,Z674⟩,⟨Z1548,Z5852,Z1548,Z1548⟩,⟨Z2554,(R (R Z7328 u21 21) u85 85),Z2554,Z2554⟩,⟨Z3263,Z7844,Z3263,Z3263⟩⟩,⟨⟨Z922,(R (R Z4857 u8 8) u72 72),Z922,Z922⟩,⟨Z1754,Z6336,Z1754,Z1754⟩,⟨Z2688,Z7441,Z2688,Z2688⟩,Z3509⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5132,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z2059 u72 72),Z6558,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2868,Z7557,Z2868,Z2868⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1180 71),(R Z5151 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u57 Z2067 57),(R Z6570 u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2873,Z7566,Z2873,Z2873⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u72 72),(R Z4300 u120 120),(R (R u71 (R Z349 u69 69) 71) u72 72),(R (R u71 (R Z349 u69 69) 71) u72 72)⟩,⟨Z1394,(R (R Z5503 u22 22) u120 120),Z1394,Z1394⟩,⟨(R u110 Z2377 110),(R (R Z6808 u21 21) u85 85),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3100,Z7682,Z3100,Z3100⟩⟩,⟨⟨Z700,(R (R Z4733 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1554 27),(R Z5863 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2563,Z7335,Z2563,Z2563⟩,⟨Z3268,Z7849,Z3268,Z3268⟩⟩,⟨⟨Z930,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z930,Z930⟩,⟨Z1763,Z6354,Z1763,Z1763⟩,⟨(R Z2696 u120 120),Z7449,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3875,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5320 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2170,Z6616,Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R (R Z7587 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4456 u120 120),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1428 91),Z5717,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,Z6835,Z2414,Z2414⟩,⟨(R u121 Z3149 121),(R Z7738 u99 99),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u71 Z759 71),(R (R Z4759 u8 8) u72 72),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1596 91),Z5982,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,(R Z7365 u99 99),Z2585,Z2585⟩,Z3284⟩,⟨⟨(R u91 Z979 91),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1879 37),(R (R Z6410 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7480,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4008 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5394,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2242 44),Z6700,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2949 57),(R (R Z7609 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4568 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,(R Z5763 u36 36),Z1506,Z1506⟩,⟨(R u44 Z2452 44),Z6874,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R u110 Z3194 110),Z7768,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z809,(R (R Z4798 u8 8) u72 72),Z809,Z809⟩,⟨Z1640,Z6026,Z1640,Z1640⟩,⟨(R Z2641 u99 99),Z7401,(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3322⟩,⟨⟨Z1018,(R Z5014 u36 36),Z1018,Z1018⟩,⟨(R u110 (R u101 Z1933 101) 110),(R (R Z6442 u21 21) u85 85),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2808,(R (R Z7500 u21 21) u85 85),Z2808,Z2808⟩,Z3689⟩⟩,⟨⟨⟨Z187,Z4112,Z187,Z187⟩,⟨(R u27 Z1377 27),(R (R Z5464 u22 22) u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),Z6781,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2981 121),Z7649,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨Z1537,Z5820,Z1537,Z1537⟩,⟨(R u121 Z2516 121),Z7305,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3239,Z7808,Z3239,Z3239⟩⟩,⟨⟨Z883,(R (R Z4827 u8 8) u72 72),Z883,Z883⟩,⟨Z1658,(R (R Z6300 u21 21) u85 85),Z1658,Z1658⟩,⟨(R Z2668 u36 36),(R (R Z7422 u21 21) u85 85),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3443⟩,⟨⟨Z1037,Z5083,Z1037,Z1037⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6498 u99 99),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R Z2856 u120 120),(R Z7531 u99 99),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1184 71),(R Z5168 u120 120),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u121 Z2106 121),(R Z6586 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2877,(R (R Z7570 u21 21) u85 85),Z2877,Z2877⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4316 u22 22),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1398 27),(R Z5532 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u110 Z2381 110),(R (R Z6814 u21 21) u85 85),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3105,Z7693,Z3105,Z3105⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4739 u8 8) u72 72),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u27 Z1564 27),(R Z5870 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2568,Z7343,Z2568,Z2568⟩,Z3272⟩,⟨⟨Z934,(R (R Z4878 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1789 u36 36),(R Z6366 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u37 Z2703 37),(R Z7453 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3881,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1238,(R Z5363 u36 36),Z1238,Z1238⟩,⟨(R Z2219 u108 108),Z6626,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2936 121),(R (R Z7593 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4488,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1470,Z5729,Z1470,Z1470⟩,⟨Z2430,Z6844,Z2430,Z2430⟩,⟨Z3160,Z7744,Z3160,Z3160⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4765 u8 8) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1609,(R Z5996 u99 99),Z1609,Z1609⟩,⟨Z2589,Z7373,Z2589,Z2589⟩,Z3296⟩,⟨⟨Z989,(R (R Z4902 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 Z1889 101),(R (R (R Z6415 u21 21) u85 85) u99 99),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2786,Z7485,Z2786,Z2786⟩,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4024 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1329,(R Z5408 u120 120),Z1329,Z1329⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6710,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2953 57),(R (R Z7625 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z560,(R Z4588 u36 36),Z560,Z560⟩,⟨Z1516,(R (R Z5775 u36 36) u120 120),Z1516,Z1516⟩,⟨(R u110 Z2463 110),Z6878,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨(R u110 Z3198 110),(R Z7774 u99 99),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z816,(R (R (R Z4802 u8 8) u22 22) u72 72),Z816,Z816⟩,⟨Z1646,(R (R Z6244 u21 21) u85 85),Z1646,Z1646⟩,⟨(R Z2646 u99 99),Z7408,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3351⟩,⟨⟨Z1025,Z5026,Z1025,Z1025⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z6448 u21 21) u85 85),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z2817,Z7507,Z2817,Z2817⟩,Z3694⟩⟩,⟨⟨⟨Z191,Z4164,Z191,Z191⟩,⟨(R u91 Z1381 91),(R (R Z5470 u22 22) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2359 110),Z6792,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7655 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z660,Z4688,Z660,Z660⟩,⟨Z1541,Z5829,Z1541,Z1541⟩,⟨(R u121 Z2529 121),Z7319,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3247,Z7812,Z3247,Z3247⟩⟩,⟨⟨Z910,(R (R Z4850 u8 8) u72 72),Z910,Z910⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6312,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2675,Z7430,Z2675,Z2675⟩,Z3470⟩,⟨⟨Z1041,(R Z5089 u22 22),Z1041,Z1041⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6534 u99 99),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2861,(R Z7537 u99 99),Z2861,Z2861⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,Z5182,Z1201,Z1201⟩,⟨(R u44 Z2131 44),(R Z6594 u99 99),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2884,(R (R Z7576 u21 21) u85 85),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z450 65),(R Z4348 u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),(R (R Z5613 u36 36) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,Z6819,Z2389,Z2389⟩,⟨(R u57 Z3118 57),(R Z7703 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R (R Z4745 u8 8) u72 72),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u27 Z1571 27),Z5966,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z7350,Z2574,Z2574⟩,Z3276⟩,⟨⟨(R u27 Z945 27),(R (R Z4886 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1863,Z6382,Z1863,Z1863⟩,⟨(R u101 Z2734 101),(R Z7459 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3976 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5374 u36 36),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2226 44),Z6680,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2941 121),(R (R (R Z7597 u21 21) u85 85) u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4520,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1495 u85 85),Z5737,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2434,(R Z6848 u99 99),Z2434,Z2434⟩,⟨Z3180,Z7759,Z3180,Z3180⟩⟩,⟨⟨Z777,(R (R Z4785 u8 8) u72 72),Z777,Z777⟩,⟨Z1623,Z6010,Z1623,Z1623⟩,⟨Z2593,Z7388,Z2593,Z2593⟩,Z3303⟩,⟨⟨Z1005,(R Z4959 u22 22),Z1005,Z1005⟩,⟨(R u101 Z1894 101),(R (R Z6419 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2800 u120 120),(R (R Z7489 u21 21) u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4040 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u74 Z1347 74),(R Z5431 u22 22),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u37 Z2296 37),Z6771,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2973 121),(R (R Z7629 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4632,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1527,(R (R Z5783 u36 36) u120 120),Z1527,Z1527⟩,⟨Z2470,Z6882,Z2470,Z2470⟩,⟨Z3202,(R Z7789 u99 99),Z3202,Z3202⟩⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4806 u8 8) u22 22) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1650,(R Z6260 u99 99),Z1650,Z1650⟩,⟨Z2651,(R (R Z7412 u21 21) u85 85),Z2651,Z2651⟩,Z3359⟩,⟨⟨Z1029,Z5035,Z1029,Z1029⟩,⟨(R u37 Z1961 37),(R Z6460 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2832,Z7512,Z2832,Z2832⟩,Z3750⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R Z4240 u120 120),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1385 91),(R Z5478 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2366 110),Z6796,(R u110 Z2366 110),(R u110 Z2366 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7659 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4704,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1545,(R Z5848 u120 120),Z1545,Z1545⟩,⟨Z2547,(R (R (R Z7323 u21 21) u85 85) u99 99),Z2547,Z2547⟩,⟨Z3259,Z7816,Z3259,Z3259⟩⟩,⟨⟨Z918,(R (R Z4854 u8 8) u72 72),Z918,Z918⟩,⟨(R (R Z1735 u36 36) u38 38),Z6320,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2682,Z7434,Z2682,Z2682⟩,Z3491⟩,⟨⟨Z1139,Z5104,Z1139,Z1139⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6552,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2865,Z7543,Z2865,Z2865⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1219,(R Z5188 u120 120),Z1219,Z1219⟩,⟨(R u110 Z2160 110),Z6609,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u57 Z2923 57),(R (R Z7580 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4364 u22 22),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1424 91),(R (R Z5668 u36 36) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,Z6826,Z2403,Z2403⟩,⟨(R u121 Z3138 121),Z7730,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u71 Z752 71),(R (R Z4750 u8 8) u72 72),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1586 91),Z5973,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2580,Z7357,Z2580,Z2580⟩,Z3280⟩,⟨⟨(R u91 Z970 91),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6396,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2753,Z7465,Z2753,Z2753⟩,Z3614⟩⟩,⟨⟨⟨Z88,(R (R (R Z3992 u8 8) u22 22) u72 72),Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5379 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2233 44),Z6692,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2945 121),(R (R (R Z7603 u21 21) u85 85) u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4544,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,(R Z5748 u120 120),Z1500,Z1500⟩,⟨(R u44 Z2442 44),Z6858,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u110 Z3187 110),Z7764,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4794 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1629,Z6018,Z1629,Z1629⟩,⟨Z2613,Z7395,Z2613,Z2613⟩,(R Z3312 u120 120)⟩,⟨⟨Z1013,(R Z5008 u120 120),Z1013,Z1013⟩,⟨(R u101 Z1899 101),(R (R Z6436 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,(R (R Z7496 u21 21) u85 85),Z2804,Z2804⟩,Z3651⟩⟩,⟨⟨⟨Z175,Z4092,Z175,Z175⟩,⟨(R u74 Z1353 74),(R Z5452 u22 22),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6777,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u121 Z2977 121),(R Z7643 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4652,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1531,Z5793,Z1531,Z1531⟩,⟨(R u110 Z2477 110),Z7297,(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3211,(R Z7793 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1654,Z6286,Z1654,Z1654⟩,⟨Z2658,(R (R Z7418 u21 21) u85 85),Z2658,Z2658⟩,Z3376⟩,⟨⟨Z1033,Z5067,Z1033,Z1033⟩,⟨(R u101 Z1986 101),Z6480,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2852,Z7526,Z2852,Z2852⟩,Z3756⟩⟩,⟨⟨⟨(R u71 Z345 71),Z4272,(R u71 Z345 71),(R u71 Z345 71)⟩,⟨(R u91 Z1390 91),(R Z5491 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2371 110),Z6803,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3089,Z7665,Z3089,Z3089⟩⟩,⟨⟨(R u6 Z679 6),(R Z4720 u120 120),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1549,(R Z5853 u120 120),Z1549,Z1549⟩,⟨Z2557,(R (R Z7330 u21 21) u85 85),Z2557,Z2557⟩,⟨Z3264,Z7845,Z3264,Z3264⟩⟩,⟨⟨Z924,(R (R Z4858 u8 8) u72 72),Z924,Z924⟩,⟨Z1759,Z6338,Z1759,Z1759⟩,⟨Z2689,Z7442,Z2689,Z2689⟩,Z3512⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5136,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R (R Z2060 u72 72) u120 120),Z6562,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨Z2869,Z7558,Z2869,Z2869⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3832,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1181,(R Z5155 u36 36),Z1181,Z1181⟩,⟨(R u57 Z2070 57),(R Z6572 u99 99),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2874,(R (R Z7567 u21 21) u85 85),Z2874,Z2874⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z4304,(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨(R u27 Z1395 27),(R (R Z5504 u22 22) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 Z2378 110),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R Z3101 u108 108),Z7683,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u110 Z701 110),(R (R Z4735 u8 8) u72 72),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u27 Z1558 27),(R Z5865 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2564,Z7338,Z2564,Z2564⟩,⟨Z3269,Z7851,Z3269,Z3269⟩⟩,⟨⟨Z931,(R (R (R Z4865 u8 8) u36 36) u72 72),Z931,Z931⟩,⟨(R Z1786 u36 36),Z6356,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2698 u120 120),Z7450,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1228,(R (R Z5323 u22 22) u120 120),Z1228,Z1228⟩,⟨(R u44 Z2172 44),Z6620,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2933 121),(R (R (R Z7588 u21 21) u85 85) u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4460,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1429 91),(R Z5721 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,Z6837,Z2415,Z2415⟩,⟨(R u121 Z3150 121),(R Z7739 u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z760,(R (R Z4760 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1597 91),Z5990,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2586,(R Z7366 u99 99),Z2586,Z2586⟩,Z3291⟩,⟨⟨(R u91 Z980 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),(R (R Z6412 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7481,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5403,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6702,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2950 57),(R (R Z7610 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4572 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,(R (R Z5764 u36 36) u120 120),Z1507,Z1507⟩,⟨(R u44 Z2453 44),Z6875,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3195,(R Z7771 u99 99),Z3195,Z3195⟩⟩,⟨⟨Z810,(R (R (R Z4799 u8 8) u22 22) u72 72),Z810,Z810⟩,⟨Z1641,Z6028,Z1641,Z1641⟩,⟨Z2642,(R Z7402 u99 99),Z2642,Z2642⟩,Z3326⟩,⟨⟨Z1019,(R Z5018 u36 36),Z1019,Z1019⟩,⟨(R u101 Z1934 101),(R (R Z6443 u21 21) u85 85),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2811,Z7502,Z2811,Z2811⟩,Z3690⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4152 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1378 91),(R (R Z5465 u22 22) u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),Z6789,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),Z7650,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,Z4676,Z621,Z621⟩,⟨Z1538,Z5822,Z1538,Z1538⟩,⟨(R u121 Z2519 121),(R Z7311 u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3240,Z7809,Z3240,Z3240⟩⟩,⟨⟨Z898,(R (R (R Z4834 u8 8) u72 72) u120 120),Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6302,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2670 u36 36),(R Z7425 u99 99),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3446⟩,⟨⟨Z1038,(R Z5084 u120 120),Z1038,Z1038⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6520,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R Z2857 u120 120),(R Z7534 u99 99),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1193 71),Z5178,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2112,(R Z6588 u99 99),Z2112,Z2112⟩,⟨Z2878,(R (R Z7573 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4320 u22 22),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1399 27),(R (R Z5547 u36 36) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R (R Z6815 u21 21) u85 85),Z2382,Z2382⟩,⟨(R u57 Z3106 57),Z7695,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4740 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1565 27),(R Z5871 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2570,(R Z7344 u99 99),Z2570,Z2570⟩,Z3273⟩,⟨⟨Z935,(R (R (R Z4879 u8 8) u72 72) u120 120),Z935,Z935⟩,⟨Z1856,(R Z6368 u99 99),Z1856,Z1856⟩,⟨(R u37 Z2708 37),(R Z7456 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1248 u72 72),Z5364,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6628,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7594 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4500 u120 120),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1473 u21 21),Z5730,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2431,Z6845,Z2431,Z2431⟩,⟨Z3167,Z7745,Z3167,Z3167⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4767 u8 8) u72 72),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1620,Z5997,Z1620,Z1620⟩,⟨Z2590,Z7374,Z2590,Z2590⟩,Z3297⟩,⟨⟨Z995,(R (R Z4903 u8 8) u72 72),Z995,Z995⟩,⟨(R u101 Z1890 101),(R (R (R Z6416 u21 21) u85 85) u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2788,Z7486,Z2788,Z2788⟩,Z3639⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4028 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1330 u10 10),Z5409,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2276,(R (R Z6766 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u57 Z2954 57),(R (R Z7626 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z565,(R Z4608 u120 120),Z565,Z565⟩,⟨Z1519,(R Z5776 u36 36),Z1519,Z1519⟩,⟨(R u110 Z2464 110),Z6879,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3199,(R Z7775 u99 99),Z3199,Z3199⟩⟩,⟨⟨Z819,(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),Z819,Z819⟩,⟨Z1647,Z6252,Z1647,Z1647⟩,⟨Z2647,Z7409,Z2647,Z2647⟩,Z3352⟩,⟨⟨Z1026,Z5029,Z1026,Z1026⟩,⟨Z1958,Z6454,Z1958,Z1958⟩,⟨Z2824,Z7509,Z2824,Z2824⟩,Z3696⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4176 u120 120),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1382 91),(R Z5473 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2361 110),(R (R Z6793 u21 21) u85 85),(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7656 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4692,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1542,(R Z5832 u120 120),Z1542,Z1542⟩,⟨(R u121 Z2532 121),(R (R Z7320 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3251,Z7813,Z3251,Z3251⟩⟩,⟨⟨Z911,(R (R Z4851 u8 8) u72 72),Z911,Z911⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6314 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2676,Z7431,Z2676,Z2676⟩,Z3471⟩,⟨⟨Z1132,(R Z5090 u22 22),Z1132,Z1132⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6536 u99 99),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2862,(R Z7538 u99 99),Z2862,Z2862⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1206,(R Z5183 u120 120),Z1206,Z1206⟩,⟨(R u110 Z2148 110),(R Z6596 u99 99),(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨Z2885,(R (R Z7577 u21 21) u85 85),Z2885,Z2885⟩⟩,⟨⟨(R u74 Z486 74),(R Z4352 u22 22),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1421 91),(R Z5649 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z6821,Z2392,Z2392⟩,⟨(R u121 Z3132 121),Z7723,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z724,(R (R (R Z4747 u8 8) u72 72) u120 120),Z724,Z724⟩,⟨(R u91 Z1580 91),Z5968,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2577,Z7351,Z2577,Z2577⟩,Z3277⟩,⟨⟨(R u27 Z954 27),(R (R Z4887 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6386,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u101 Z2738 101),(R Z7460 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3596⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z3980 u8 8) u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5376 u36 36),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2227 44),Z6682,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2942 121),(R (R (R Z7600 u21 21) u85 85) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4524,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1496,(R Z5743 u120 120),Z1496,Z1496⟩,⟨Z2435,(R Z6851 u99 99),Z2435,Z2435⟩,⟨(R Z3181 u46 46),Z7760,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z783,(R (R Z4788 u8 8) u72 72),Z783,Z783⟩,⟨Z1626,Z6012,Z1626,Z1626⟩,⟨Z2594,Z7389,Z2594,Z2594⟩,Z3306⟩,⟨⟨Z1008,(R (R Z4962 u22 22) u120 120),Z1008,Z1008⟩,⟨(R u101 Z1895 101),(R (R Z6420 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2801 u120 120),(R (R Z7491 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4044 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u74 Z1350 74),(R Z5432 u22 22),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6774,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u121 Z2974 121),(R (R Z7630 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4636 u120 120),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1528,(R (R Z5784 u36 36) u120 120),Z1528,Z1528⟩,⟨Z2471,Z6883,Z2471,Z2471⟩,⟨(R u110 Z3203 110),(R Z7790 u99 99),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R Z828 u72 72),(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1651,Z6264,Z1651,Z1651⟩,⟨Z2652,(R (R Z7413 u21 21) u85 85),Z2652,Z2652⟩,Z3372⟩,⟨⟨Z1030,Z5039,Z1030,Z1030⟩,⟨(R u37 Z1969 37),Z6464,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,(R Z7513 u99 99),Z2847,Z2847⟩,Z3752⟩⟩,⟨⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4252,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1387 91),(R (R Z5484 u22 22) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2367 110),(R Z6797 u99 99),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7662,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨Z1546,(R Z5849 u120 120),Z1546,Z1546⟩,⟨Z2552,(R (R Z7324 u21 21) u85 85),Z2552,Z2552⟩,⟨Z3260,Z7817,Z3260,Z3260⟩⟩,⟨⟨Z920,(R (R (R Z4855 u8 8) u72 72) u120 120),Z920,Z920⟩,⟨(R Z1737 u38 38),Z6330,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2683,(R Z7435 u99 99),Z2683,Z2683⟩,Z3495⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z5111 u120 120),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2042,Z6554,Z2042,Z2042⟩,⟨Z2866,Z7544,Z2866,Z2866⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5190,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u110 (R u74 Z2161 74) 110),Z6610,(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,⟨(R u57 Z2929 57),(R (R Z7583 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4368 u22 22),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1425 91),(R Z5709 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,Z6827,Z2404,Z2404⟩,⟨(R u121 Z3142 121),(R Z7733 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z754,(R (R (R Z4753 u8 8) u22 22) u72 72),Z754,Z754⟩,⟨(R u91 Z1590 91),Z5974,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,Z7358,Z2581,Z2581⟩,Z3281⟩,⟨⟨(R u91 Z971 91),(R (R Z4891 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6400,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2754,Z7466,Z2754,Z2754⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3996 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5385,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2235 44),Z6694,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2946,(R (R (R Z7604 u21 21) u85 85) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z546 91),Z4548,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1501,(R Z5749 u120 120),Z1501,Z1501⟩,⟨Z2443,Z6859,Z2443,Z2443⟩,⟨Z3188,Z7765,Z3188,Z3188⟩⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4795 u8 8) u72 72) u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1634,Z6020,Z1634,Z1634⟩,⟨Z2616,Z7396,Z2616,Z2616⟩,(R Z3314 u120 120)⟩,⟨⟨Z1014,Z5009,Z1014,Z1014⟩,⟨(R u101 Z1901 101),(R (R Z6438 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2805 u120 120),(R (R Z7497 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3661⟩⟩,⟨⟨⟨Z176,Z4096,Z176,Z176⟩,⟨Z1355,(R Z5458 u22 22),Z1355,Z1355⟩,⟨(R u101 Z2313 101),Z6778,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2978 121),Z7644,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4660 u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1533,Z5799,Z1533,Z1533⟩,⟨Z2481,Z7299,Z2481,Z2481⟩,⟨Z3219,(R Z7794 u99 99),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4815 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1655,Z6294,Z1655,Z1655⟩,⟨Z2660,(R (R Z7419 u21 21) u85 85),Z2660,Z2660⟩,Z3378⟩,⟨⟨Z1034,Z5074,Z1034,Z1034⟩,⟨(R u101 Z1987 101),Z6488,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2853 u120 120),Z7528,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4288,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u91 Z1391 91),(R Z5493 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2374 110),Z6804,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3093,Z7678,Z3093,Z3093⟩⟩,⟨⟨(R u6 Z685 6),Z4724,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1551,Z5854,Z1551,Z1551⟩,⟨Z2558,(R (R Z7331 u21 21) u85 85),Z2558,Z2558⟩,⟨Z3265,Z7846,Z3265,Z3265⟩⟩,⟨⟨Z926,(R (R (R Z4860 u8 8) u36 36) u72 72),Z926,Z926⟩,⟨Z1760,Z6340,Z1760,Z1760⟩,⟨Z2693,(R Z7444 u99 99),Z2693,Z2693⟩,Z3515⟩,⟨⟨(R Z1147 u70 70),Z5137,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R (R Z2061 u72 72) u120 120),Z6564,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,⟨Z2870,Z7559,Z2870,Z2870⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29962 ok29962)
