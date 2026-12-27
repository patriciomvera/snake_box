import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 1035923581135798318) (lf 15235080355) (lf 15235080355)) (node (lf 12953575599) (lf 7822176177757792567324) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 7674737324360576057356) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740205152082650513412) (lf 3506535) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716705222793) (lf 1026930675532202056) (lf 101716705222793) (lf 101716705222793)) (node (lf 1477224663142137864) (lf 9371810772940340330536) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 140203907735783) (lf 129752707727386) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429708439) (lf 16107724912) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333678124) (lf 1135043458626453624) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 9372026976508780085344) (lf 1761367) (lf 1761367)) (node (lf 206716307144760) (lf 130852890460196) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 52229017165851) (lf 1144021518205829148) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751533025091610) (lf 123157382692916) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 69825498701911) (lf 8781532959386884407304) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 114361021104176) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 1026919680415924276) (lf 125905424130211) (lf 125905424130211)) (node (lf 96716463925156082222497824) (lf 9297942725255005323292) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449960547) (lf 90169483231246) (lf 7449960547) (lf 7449960547))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 1026937272601968724) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 8265006130714777223212) (lf 876635) (lf 876635)) (node (lf 62129856716849) (lf 8191246166121964421146) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393353) (lf 878300893584719896) (lf 12416393353) (lf 12416393353)) (node (lf 1080969475564880044) (lf 95667980976156) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150809) (lf 76974940848136) (lf 14430150809) (lf 14430150809)) (node (lf 9372081034554964132026) (lf 108862657576996) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014166282383) (lf 1144021518340046878) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 125357748158536) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 78074720927756) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293453) (lf 8781541999571487998020) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1008908580441292858) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 8265042150715703230492) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314407980) (lf 8191147080333092323342) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 96217938911367) (lf 10201686040) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 1144031962425442390) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 8265006131814288850990) (lf 6375989263) (lf 6375989263)) (node (lf 1007699) (lf 114359947362336) (lf 1007699) (lf 1007699))) (node (node (lf 8043618171440365453450) (lf 1116999920173121560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 319511) (lf 123155906297886) (lf 319511) (lf 319511)) (node (lf 16711753881) (lf 7305631303900850290696) (lf 16711753881) (lf 16711753881)) (node (lf 8523735135) (lf 108864268189756) (lf 8523735135) (lf 8523735135))) (node (node (lf 35736342749213) (lf 1080971124227833896) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187741) (lf 126458870415456) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510223393) (lf 6936696424625011425292) (lf 6510223393) (lf 6510223393)) (node (lf 3490073) (lf 8781713137456840015942) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543626759) (lf 3293533) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 1026926277485690944) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 9298239962830412316700) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135039063399366828) (lf 8781587005880947834894) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5704687645) (lf 12886040640) (lf 5704687645) (lf 5704687645)) (node (lf 1071961176731410598) (lf 1117018065000661092) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6107619411) (lf 9298167925027583557696) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 108862389141536) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878285) (lf 900805696709787676) (lf 4093878285) (lf 4093878285)) (node (lf 8120705081) (lf 98967589650476) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 129751499767816) (lf 14698569883) (lf 14698569883)) (node (lf 8523817025) (lf 129756331606096) (lf 8523817025) (lf 8523817025))) (node (node (lf 123705863954585) (lf 1035922481624170540) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084401006900703232156) (lf 9371648634557661675544) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (lf 3195173)))) (node (node (node (node (lf 286727) (lf 3473719) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 1116988374428614702) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 9297915703657241051164) (lf 12819325087) (lf 12819325087)) (node (lf 1612349146651181094) (lf 8191291194421656813580) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 756688309476966532) (lf 3244397) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 828759099802173576) (lf 1080973871060746312) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399367) (lf 8412724196293774934056) (lf 14027399367) (lf 14027399367)) (node (lf 140203773452463) (lf 8191147086930162090010) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910025) (lf 16913031292) (lf 1677910025) (lf 1677910025)) (node (lf 106114751783085) (lf 1144052856904466556) (lf 106114751783085) (lf 106114751783085)) (node (lf 1540278906820018198) (lf 9298240002412830916708) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8389615723) (lf 96768029491236) (lf 8389615723) (lf 8389615723))) (node (node (lf 34636696870927) (lf 864777999202385950) (lf 34636696870927) (lf 34636696870927)) (node (lf 104466222637210) (lf 105565599039546) (lf 104466222637210) (lf 104466222637210)) (node (lf 105785658228184424664186958) (lf 8781541966586139164680) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3449251) (lf 129754184122416) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 1080971125033140276) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557171377) (lf 8855247889082935050268) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846266603) (lf 7305649321597894688782) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915728511117) (lf 1080980468130512980) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925339) (lf 9371810775139363586092) (lf 1925339) (lf 1925339)) (node (lf 7583965233) (lf 8781587012478017601562) (lf 7583965233) (lf 7583965233))) (node (node (lf 85232590831888008332066826) (lf 900827138058944536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7852204085) (lf 109961632350236) (lf 7852204085) (lf 7852204085)) (node (lf 16711868617) (lf 8781289765007005958152) (lf 16711868617) (lf 16711868617)) (node (lf 8389500989) (lf 8781650068370359042084) (lf 8389500989) (lf 8389500989))) (node (node (lf 105014032031887) (lf 878300894658461736) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977645) (lf 139651399532616) (lf 35738221977645) (lf 35738221977645)) (node (lf 1144037465621446814) (lf 8190993956846249820172) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3244303) (lf 8781650085962545086532) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 6912548903) (lf 1080971125435793466) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 8855392004271011168284) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 103363622961166) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206178758790) (lf 10604339230) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049777679) (lf 1035951068926492768) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791076936) (lf 9297996781644673400884) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007267) (lf 130852622024736) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 1144021517937393688) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 139648580960286) (lf 1515671) (lf 1515671)) (node (lf 1117010369560772760) (lf 8707583853505326350344) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 140203773386943) (lf 108864805060676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293663) (lf 783720902490964012) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021037) (lf 139653010145376) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101206689) (lf 8707583855704349605900) (lf 15101206689) (lf 15101206689)) (node (lf 3326235) (lf 130855843250256) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10134560903) (lf 3277151) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061861) (lf 1080971125838446656) (lf 31339370061861) (lf 31339370061861)) (node (lf 127007083520135) (lf 9372080982320913285148) (lf 127007083520135) (lf 127007083520135)) (node (lf 69826572574823) (lf 129751902421006) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182981059645553131524) (lf 14228217940) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1071961176664227982) (lf 1144039662764933220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 9298239982621621616704) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 8707863089876363362336) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521223397517) (lf 963856091493089308) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 116559775957036) (lf 12953526453) (lf 12953526453)) (node (lf 8389353557) (lf 8191147077034557440008) (lf 8389353557) (lf 8389353557)) (node (lf 8389599345) (lf 130856782774366) (lf 8389599345) (lf 8389599345))) (node (node (lf 123708011454621) (lf 1135001673426501676) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298010295745849426076) (lf 9150341748868272947224) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134604253569890156580) (lf 130851279847436) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 864790093830291508) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 7379472334386467536924) (lf 17114325151) (lf 17114325151)) (node (lf 130857387704518) (lf 8781650055176219508748) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 900812294652502150) (lf 3162479) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941055082509) (lf 1135017066589290568) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 9298275998224501112872) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144046262788341934) (lf 7231970438291049119770) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3825410057) (lf 878287699444989976) (lf 3825410057) (lf 3825410057)) (node (lf 132504104607919) (lf 105563317338136) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038151) (lf 9372081021903331885156) (lf 14967038151) (lf 14967038151)) (node (lf 16980599019) (lf 103365099356196) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614550798358) (lf 963857191004717086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 137451705688218) (lf 138550948364346) (lf 137451705688218) (lf 137451705688218)) (node (lf 140202833862875) (lf 122054918258696) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178761) (lf 108864268189756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 1135014320561684532) (lf 99517413499013) (lf 99517413499013)) (node (lf 7121298999747529801888) (lf 7822257242551085383708) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1941613) (lf 103363622961166) (lf 1941613) (lf 1941613))) (node (node (lf 94567463469188) (lf 3539321) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304812884133) (lf 1135023667417153620) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465223) (lf 9371954890327439704108) (lf 5436465223) (lf 5436465223)) (node (lf 132507057660081) (lf 129752707727386) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120407194837147) (lf 1008889888743620632) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 125354795368476) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950549) (lf 7674539163777948139528) (lf 16711950549) (lf 16711950549)) (node (lf 139104664527037) (lf 107763951239216) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7010483411371519295630) (lf 954855489308098600) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311917) (lf 138552693194836) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 6936669403027247153164) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 8191291226307494019142) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 11342766215) (lf 1144021520219095098) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910645915652) (lf 9298122869240100470812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 107761669537806) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 97318524477583) (lf 1135030260728823904) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 9298167918430513791028) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 8191147090228696973344) (lf 1859795) (lf 1859795))) (node (node (lf 237595) (lf 878296495806578716) (lf 237595) (lf 237595)) (node (lf 104465954029718) (lf 105564391079976) (lf 104465954029718) (lf 104465954029718)) (node (lf 778331) (lf 90169080578056) (lf 778331) (lf 778331)) (node (lf 140203706269886) (lf 129755526299716) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10625756950164884652056) (lf 878304193461829676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 138554572243056) (lf 139101174472885) (lf 139101174472885)) (node (lf 7181475939) (lf 7231862344203410636812) (lf 7181475939) (lf 7181475939)) (node (lf 3490079) (lf 130857722298476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3375461) (lf 11208351879) (lf 11208351879)) (node (lf 10920724719606218145828) (lf 1144019867797536832) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1035937878814244998) (lf 8412490009113151242280) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438291503) (lf 6936714446720102334490) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838675991) (lf 15033524320) (lf 5838675991) (lf 5838675991)) (node (lf 62125695688749) (lf 1144040758518464614) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 9372081002112122585152) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 96768029491236) (lf 16980549861) (lf 16980549861))) (node (node (lf 846764701413228684) (lf 1026927927893983260) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526441) (lf 136350985551916) (lf 12953526441) (lf 12953526441)) (node (lf 8389402653) (lf 7231970428395444469768) (lf 8389402653) (lf 8389402653)) (node (lf 8389533761) (lf 103365904662576) (lf 8389533761) (lf 8389533761))) (node (node (lf 8265006124671624773784) (lf 878300895061114926) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 9371756720948718764056) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079493) (lf 96766418878476) (lf 134706081079493) (lf 134706081079493)) (lf 3506479)))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 954870335466537012) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 9297933718055750565916) (lf 35738221944865) (lf 35738221944865)) (node (lf 1071983720075411622) (lf 84671925010446) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 963886877818667092) (lf 59926672416781) (lf 59926672416781)) (node (lf 647235) (lf 8264952087519248678956) (lf 647235) (lf 647235)) (node (lf 62129856946257) (lf 7305793443383040573466) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893321) (lf 878296495538143256) (lf 10268893321) (lf 10268893321)) (node (lf 132504104607913) (lf 139648178307096) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 9372081032898448162936) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114816731) (lf 8191237164420267802660) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014166282395) (lf 1080950781316562974) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 136352327729216) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 130851011411976) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178765) (lf 129754989428796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 900822189384204346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194036617376) (lf 9150449837458353291292) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129722662957) (lf 122055320911886) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9961448981879698046982) (lf 3383707) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1062952877965025444) (lf 1026938375871692886) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989319) (lf 9372026947921477763116) (lf 6375989319) (lf 6375989319)) (node (lf 132507124760752) (lf 8191093047033168429088) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 120409073901723) (lf 1035911486507892760) (lf 120409073901723) (lf 120409073901723)) (node (lf 134153036562613) (lf 138548935098396) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711852185) (lf 6051252706886319079432) (lf 16711852185) (lf 16711852185)) (node (lf 139105000063164) (lf 1441840) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 8191210140627843072142) (lf 1026913083346157608) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570745373) (lf 136353804124246) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338081) (lf 8191048000041778364428) (lf 6510338081) (lf 6510338081)) (node (lf 3293461) (lf 8707863110767084290118) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006706695) (lf 3178845) (lf 1006706695) (lf 1006706695)) (node (lf 11745419399) (lf 954870336271843392) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 9371954881531346681884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135039063399416036) (lf 108861181181966) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5704458259) (lf 12080734260) (lf 5704458259) (lf 5704458259)) (node (lf 131403519221903) (lf 1035953271707844708) (lf 131403519221903) (lf 131403519221903)) (node (lf 16107962577) (lf 9298023806540972556346) (lf 16107962577) (lf 16107962577)) (node (lf 8121131109) (lf 103364830920736) (lf 8121131109) (lf 8121131109))) (node (node (lf 4093911069) (lf 878300893853155356) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 136350717116456) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 108860778528776) (lf 6376087579) (lf 6376087579)) (node (lf 8523849825) (lf 129755660517446) (lf 8523849825) (lf 8523849825))) (node (node (lf 88521357631641) (lf 1008900883859898412) (lf 88521357631641) (lf 88521357631641)) (node (lf 103915996946589) (lf 139654889193596) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772475619) (lf 90169349013516) (lf 15772475619) (lf 15772475619)) (lf 3277089))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 963880280748900424) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 7084387486198430908456) (lf 44535120453701) (lf 44535120453701)) (node (lf 110621361578709332299202606) (lf 108861986488346) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268893319) (lf 15436177510) (lf 10268893319) (lf 10268893319)) (node (lf 35737416605737) (lf 1135039060579942512) (lf 35737416605737) (lf 35737416605737)) (node (lf 958549) (lf 9150612004428334268512) (lf 958549) (lf 958549)) (node (lf 16443547829) (lf 114360215797796) (lf 16443547829) (lf 16443547829))) (node (node (lf 103364630364300) (lf 1116978478823964700) (lf 103364630364300) (lf 103364630364300)) (node (lf 16711622825) (lf 131953073193006) (lf 16711622825) (lf 16711622825)) (node (lf 1567320846489042972) (lf 7674728314962298044424) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 8120967233) (lf 8781532981377116962864) (lf 8120967233) (lf 8120967233))) (node (node (lf 2617548835) (lf 954858787842981934) (lf 2617548835) (lf 2617548835)) (node (lf 4228341791) (lf 8855148809891132719132) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260036) (lf 8191237151226128269324) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 124255955353763) (lf 1035935128356700206) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953575583) (lf 8264898035527627112476) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820014244) (lf 108861046964236) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 92919001325703) (lf 3539303) (lf 92919001325703) (lf 92919001325703)) (node (lf 828759099802173604) (lf 1026930679290298440) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614661) (lf 8265042157312772997160) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192058031) (lf 130852219371546) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642887) (lf 16644137080) (lf 14429642887) (lf 14429642887)) (node (lf 11216124835161333678120) (lf 1144050654123114616) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 52232641470535) (lf 9298276029010826690656) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114361) (lf 7231916400593078714404) (lf 16712114361) (lf 16712114361))) (node (node (lf 18144022421519) (lf 756691608145297438) (lf 18144022421519) (lf 18144022421519)) (node (lf 138001528627387) (lf 131953475846196) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690001951) (lf 7674737322161552801800) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195139) (lf 122057602613296) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 1026927929504596020) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691421873) (lf 9371729701549977747484) (lf 106115691421873) (lf 106115691421873)) (node (lf 8255299691) (lf 6493992582353198022670) (lf 8255299691) (lf 8255299691))) (node (node (lf 1206980094170578948) (lf 3252619) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915728511141) (lf 1026937276360065108) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175328519692063621130) (lf 8855301941074556616748) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7584194641) (lf 108861986488346) (lf 7584194641) (lf 7584194641))) (node (node (lf 828750302635278472) (lf 837753102903230488) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080969475564880040) (lf 98966515908636) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15101255881) (lf 8707493781512778776584) (lf 15101255881) (lf 15101255881)) (node (lf 2072701) (lf 114360215797796) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326799) (lf 774711504212951080) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064438813) (lf 131954818023496) (lf 33539064438813) (lf 33539064438813)) (node (lf 1144037465621479638) (lf 6936615359831718608908) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326221) (lf 8191291225207982391364) (lf 3326221) (lf 3326221)))) (node (node (node (lf 303109) (lf 3211601) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 1026922978950807610) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630403) (lf 8855337961075482624028) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590572) (lf 96766553096206) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86871016292486) (lf 13087473688) (lf 86871016292486) (lf 86871016292486)) (node (lf 26941189316623) (lf 1144031966183538774) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731087) (lf 8855301942174068244526) (lf 7449731087) (lf 7449731087)) (node (lf 811091) (lf 122056528871456) (lf 811091) (lf 811091))) (node (node (lf 8043618172539877081226) (lf 1134990678310223896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1396149973103722518) (lf 131951999451166) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1117015867253227720) (lf 7674566185375712411656) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 14093884496544365527102) (lf 1540156) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53328528793629) (lf 1134999474403246120) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472891) (lf 131956428636256) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321425) (lf 7231844329804901122060) (lf 15101321425) (lf 15101321425)) (node (lf 3162395) (lf 122059750096976) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2617368583) (lf 3342685) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 1026927930309902400) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 9372026939125384740892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 122055320911886) (lf 1957999) (lf 1957999))) (node (node (lf 10182836931263069306884) (lf 13087801408) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1071953480082833550) (lf 1135032459752079460) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150867) (lf 9371954901322555981888) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 8191291205416773091360) (lf 7852564565) (lf 7852564565))) (node (node (lf 237581) (lf 900827138327379996) (lf 237581) (lf 237581)) (node (lf 3825541145) (lf 102266124582956) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 130851011411976) (lf 16846119067) (lf 16846119067)) (node (lf 8523751521) (lf 130855843250256) (lf 8523751521) (lf 8523751521))) (node (node (lf 123708011454623) (lf 1080958477897957420) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697964) (lf 8264898033328603856920) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 59930162520133) (lf 114358605185036) (lf 59930162520133) (lf 59930162520133)) (lf 3227941)))) (node (node (node (node (lf 548871) (lf 3506487) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 1135002772938129454) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 6641602571436743295004) (lf 17114325179) (lf 17114325179)) (node (lf 1612345298024710182) (lf 114358605185036) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 900803497552822404) (lf 3260781) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 828759099802157192) (lf 1080973874818842696) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912455614601) (lf 9150593959243499175976) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144046262788374758) (lf 96767358402586) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 18143619768329) (lf 17046790270) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849709) (lf 85772107743256) (lf 132503030849709) (lf 132503030849709)) (node (lf 1540282755446259734) (lf 9372026978707803340900) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 8389615675) (lf 8781442902787499622436) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915343) (lf 900827138461597726) (lf 52228882915343) (lf 52228882915343)) (node (lf 137451705696443) (lf 123157785346106) (lf 137451705696443) (lf 137451705696443)) (node (lf 105784551419033653416149022) (lf 8191291192222633558024) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3514795) (lf 130853695766576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 1116991672963498036) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171361) (lf 9297969746852769595420) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943843) (lf 90169483231246) (lf 16040943843) (lf 16040943843))) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812916909) (lf 1080980471888609364) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794187) (lf 8412724198492798189612) (lf 1794187) (lf 1794187)) (node (lf 132507192107217) (lf 122056126218266) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85232590957988797898440714) (lf 954846693215076376) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094074917) (lf 116558702215196) (lf 4094074917) (lf 4094074917)) (node (lf 14430052505) (lf 5903651732698609958920) (lf 14430052505) (lf 14430052505)) (node (lf 1024061) (lf 129753378816036) (lf 1024061) (lf 1024061))) (node (node (lf 122606218076303) (lf 837761898996252712) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977629) (lf 123159530176596) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144036915530088606) (lf 78074720927756) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260687) (lf 129755526299716) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 6912598055) (lf 1116994971498381370) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 9150539909450900865052) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507057873069) (lf 7305793436785970806798) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (node (lf 61027123585039) (lf 1080987065200279648) (lf 61027123585039) (lf 61027123585039)) (node (lf 1513271052884099144) (lf 8265006135112823734324) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007251) (lf 7231916398394055458848) (lf 2007251) (lf 2007251))) (node (node (lf 2214830107) (lf 711654512359882780) (lf 2214830107) (lf 2214830107)) (node (lf 1564839) (lf 94569274638376) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 90169080578056) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140204511707358) (lf 114362363281476) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 35736342732825) (lf 878297596391964716) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021021) (lf 131956697071716) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709957996704) (lf 90169349013516) (lf 123709957996704) (lf 123709957996704)) (node (lf 3359007) (lf 129757271130206) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 1116998270033264704) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023044231) (lf 9297969747952281223198) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856897071) (lf 130851414065166) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981059645553180676) (lf 14228676692) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1450033) (lf 1080990363735162982) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 9372026958916594040896) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 8781650066171335786528) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914654638235) (lf 1008892087766876188) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622761) (lf 123156845821996) (lf 12416622761) (lf 12416622761)) (node (lf 6107602973) (lf 96766150443016) (lf 6107602973) (lf 6107602973)) (node (lf 8389599329) (lf 1933420) (lf 8389599329) (lf 8389599329))) (node (node (lf 123708011454617) (lf 1144008872681259052) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808193998979228) (lf 9297915701458217795608) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497681093) (lf 7231916387398939181068) (lf 130307497681093) (lf 130307497681093)) (lf 3457321)))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 900818890849321012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 7822194192156302082076) (lf 1581121) (lf 1581121)) (node (lf 130857387704486) (lf 129751768203276) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 900812294652502148) (lf 3211631) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926672416805) (lf 1135017070347386952) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 9372080988917983051816) (lf 13490495625) (lf 13490495625)) (node (lf 1144045712696983726) (lf 8191201130125690634266) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10330428900450345598984) (lf 711652313336627224) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766697) (lf 131951596797976) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967038103) (lf 9298276037806919712880) (lf 14967038103) (lf 14967038103)) (node (lf 16980599003) (lf 8707709969688055742500) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614550765582) (lf 1026907585788018718) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (node (lf 123710025195679) (lf 8707863076682223829000) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211529) (lf 8781541995173441486908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 1144013270727770164) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 8412553052910864777244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 68727060930667) (lf 107761669537806) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 94568470126730) (lf 3187075) (lf 94568470126730) (lf 94568470126730)) (node (lf 130303739076749) (lf 1144030862913814612) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 9371972904725949218860) (lf 6376005711) (lf 6376005711)) (node (lf 132507124990160) (lf 130852219371546) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 120407060603027) (lf 1008913529116033048) (lf 120407060603027) (lf 120407060603027)) (node (lf 134702859460773) (lf 126454307012636) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239449) (lf 8191047997842755108872) (lf 15101239449) (lf 15101239449)) (node (lf 139105000128748) (lf 108863462883376) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8191075032088930599054) (lf 954870334661230632) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33538661785629) (lf 139652204838996) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338081) (lf 7231817308207136849932) (lf 6510338081) (lf 6510338081)) (node (lf 3195157) (lf 114362497499206) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 900825487919087680) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276696404162) (lf 8855446047466539712540) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132507057823917) (lf 8707745986390446866446) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161207443) (lf 13087637548) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221927) (lf 1135030264486920288) (lf 131403519221927) (lf 131403519221927)) (node (lf 131956429430984) (lf 9372026952319524274228) (lf 131956429430984) (lf 131956429430984)) (node (lf 137455329886418) (lf 96767761055776) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 1946378253) (lf 783712106397941788) (lf 1946378253) (lf 1946378253)) (node (lf 1515577) (lf 123156577386536) (lf 1515577) (lf 1515577)) (node (lf 745555) (lf 96766150443016) (lf 745555) (lf 745555)) (node (lf 1148555359906676926) (lf 130855037943876) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 87046201075363972919820312) (lf 864785695783780396) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557073053) (lf 139654083887216) (lf 106115557073053) (lf 106115557073053)) (node (lf 7181492323) (lf 7305649320498383061004) (lf 7181492323) (lf 7181492323)) (lf 3178785))) (node (node (node (lf 13355835527) (lf 3391845) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606218145800) (lf 1144021520621748288) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466154191170060422) (lf 8264925063722461151272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110621361578709332567834702) (lf 8191093043734633545754) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5838725143) (lf 15033983072) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622121) (lf 1144040762276560998) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933445) (lf 9298167929425630068808) (lf 5704933445) (lf 5704933445)) (node (lf 16980549845) (lf 103365099356196) (lf 16980549845) (lf 16980549845))) (node (node (lf 87971467575436) (lf 1035913685531148316) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526425) (lf 138550008840236) (lf 12953526425) (lf 12953526425)) (node (lf 8389304349) (lf 103363220307976) (lf 8389304349) (lf 8389304349)) (node (lf 8389402689) (lf 7674728336952530599984) (lf 8389402689) (lf 8389402689))) (node (node (lf 1008911880453079196) (lf 864786795295408174) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 9150620972045170425880) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079461) (lf 7231970430594467725324) (lf 134706081079461) (lf 134706081079461)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 963869285632622644) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362575921) (lf 6862972507520915324956) (lf 4362575921) (lf 4362575921)) (node (lf 1925227) (lf 6936696425724523053070) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 33538124849165) (lf 963886881576763476) (lf 33538124849165) (lf 33538124849165)) (node (lf 745551) (lf 9297969755648862617644) (lf 745551) (lf 745551)) (node (lf 62129856946225) (lf 7674728324857902694426) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715631349897) (lf 783709907374686232) (lf 101715631349897) (lf 101715631349897)) (node (lf 864788446912544936) (lf 86871887822876) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 999917328870719638) (lf 5682227753418909384712) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114816699) (lf 107763145932836) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326811) (lf 1080971123556745246) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311931) (lf 138551351017536) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 5682236762817187397644) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195149) (lf 130854501072956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 900827140340645946) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869298094524989600) (lf 9298023790048298139676) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 68726792429613) (lf 1163278) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961593097067773902854) (lf 3408255) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1062946280693858444) (lf 1080981567642140758) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 9298276000423524368428) (lf 7449731143) (lf 7449731143)) (node (lf 132506990543024) (lf 90170691190816) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 6862900449933387776138) (lf 1080947482781679640) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 134152768102564) (lf 139648446742556) (lf 134152768102564) (lf 134152768102564)) (node (lf 16711950537) (lf 87970057289736) (lf 16711950537) (lf 16711950537)) (node (lf 1139548161054703804) (lf 129754184122416) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8191210140077751713934) (lf 1026927928699289640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899516968988) (lf 138552827412566) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 794705) (lf 84671790792716) (lf 794705) (lf 794705)) (node (lf 3326229) (lf 8781650087062056714310) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1543577607) (lf 3195229) (lf 1543577607) (lf 1543577607)) (node (lf 15503581351) (lf 963875882702389312) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 8855464061865049227292) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080994218402152620) (lf 8707754993589701623822) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3557007385) (lf 13087703092) (lf 3557007385) (lf 3557007385)) (node (lf 131403384938639) (lf 1080989264223535204) (lf 131403384938639) (lf 131403384938639)) (node (lf 131956429430984) (lf 8855337977568157040698) (lf 131956429430984) (lf 131956429430984)) (node (lf 8121131093) (lf 8781496943784004911136) (lf 8121131093) (lf 8121131093))) (node (node (lf 270365) (lf 837755301926486044) (lf 270365) (lf 270365)) (node (lf 8120639541) (lf 138549740404776) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 114358336749576) (lf 14967070931) (lf 14967070931)) (node (lf 8523849793) (lf 130855172161606) (lf 8523849793) (lf 8523849793))) (node (node (lf 106113677910173) (lf 1008913530458210348) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905971885) (lf 6346382606463792283672) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007331) (lf 96766418878476) (lf 15504007331) (lf 15504007331)) (lf 3326241))) (node (node (node (lf 40134926082057) (lf 3408231) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 963880284506996808) (lf 101716705222821) (lf 101716705222821)) (node (lf 40136939708425) (lf 8265006128515753967656) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090855) (lf 114359544709146) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671546515) (lf 15436636262) (lf 10671546515) (lf 10671546515)) (node (lf 62125695672361) (lf 1144046256076603504) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916741) (lf 9298185957018279116896) (lf 14295916741) (lf 14295916741)) (node (lf 16443416757) (lf 122056797306916) (lf 16443416757) (lf 16443416757))) (node (node (lf 103364831715468) (lf 1116999920441557020) (lf 103364831715468) (lf 103364831715468)) (node (lf 16711622809) (lf 102266661453876) (lf 16711622809) (lf 16711622809)) (node (lf 1567320846086340636) (lf 8191237149027105013768) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 7584096321) (lf 8191246178216592326704) (lf 7584096321) (lf 7584096321))) (node (node (lf 1306097770557636643) (lf 954870335063883822) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 4228243487) (lf 9297870667660967264284) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820260004) (lf 107761535320076) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1080959577409585198) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 8412471988117571960860) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 8707754992490189996044) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111941) (lf 3178861) (lf 110512261111941) (lf 110512261111941)) (node (lf 792726454291169416) (lf 1035937874786959432) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512069) (lf 8265096200508301541416) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735727) (lf 7231916395095520575514) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7895918115861830975622) (lf 16644595832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124835161333661736) (lf 1144050657881211000) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1540282755446358086) (lf 9372063005305799114848) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 16712106168) (lf 7305703376888051138596) (lf 16712106168) (lf 16712106168))) (node (node (lf 52229017165839) (lf 783713205909569566) (lf 52229017165839) (lf 52229017165839)) (node (lf 138001394393243) (lf 138550545711156) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 8191246156226359771144) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326211) (lf 8707863098672456384560) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 1035926879670681652) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691421857) (lf 6862999529118679597084) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040960235) (lf 6936714440123032567822) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206988890263601156) (lf 3375481) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318390243469) (lf 1035944471856726100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794243) (lf 9150449846254446313516) (lf 1794243) (lf 1794243)) (node (lf 7584194609) (lf 8191291202118238208026) (lf 7584194609) (lf 7584194609))) (node (node (lf 1269787) (lf 864774700667502616) (lf 1269787) (lf 1269787)) (node (lf 1080969475564863656) (lf 102265050841116) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711950551) (lf 78074452492296) (lf 16711950551) (lf 16711950551)) (node (lf 8389615725) (lf 122056797306916) (lf 8389615725) (lf 8389615725))) (node (node (lf 122608365609119) (lf 783718703467708456) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860077) (lf 136352864600136) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008928926708973726) (lf 7231763265011608305676) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162383) (lf 114362363281476) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3244369) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 1035930178205564986) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9298059818845317169180) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314358828) (lf 8781442890692871716878) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95667109314694) (lf 10470121500) (lf 95667109314694) (lf 95667109314694)) (node (lf 34637904994319) (lf 1026943869671735392) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 9372026949020989390894) (lf 1712209) (lf 1712209)) (node (lf 1666398940121808978) (lf 1310752) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1286173) (lf 1135014318682636312) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 136350046027806) (lf 1564857) (lf 1564857)) (node (lf 1008923978503880856) (lf 8191075019440519381000) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 140204578824415) (lf 129754989428796) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 35736342749209) (lf 1135014319756378152) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021045) (lf 136354475212896) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321377) (lf 8191075021639542636556) (lf 15101321377) (lf 15101321377)) (node (lf 3195163) (lf 8781650092559614853200) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764852231) (lf 3162463) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 1035933476740448320) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768159698950) (lf 9298275991627431346204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 8707863079980758712334) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182981046451145162756) (lf 13422911560) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1071961176731410574) (lf 1135032463510175844) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698586323) (lf 9298185939426093072448) (lf 14698586323) (lf 14698586323)) (node (lf 7852564533) (lf 114359947362336) (lf 7852564533) (lf 7852564533))) (node (node (lf 499741) (lf 954848892238331932) (lf 499741) (lf 499741)) (node (lf 8120639529) (lf 105564659515436) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331868826) (lf 7231916385199915925512) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523751489) (lf 1818718) (lf 8523751489) (lf 8523751489))) (node (node (lf 106113677893785) (lf 1080971124496269356) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697948) (lf 8486258962213521129496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162274341) (lf 122055186694156) (lf 59930162274341) (lf 59930162274341)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 1144021519413788718) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 6862963500321660567580) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 122055186694156) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900812293645844612) (lf 3309933) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1417261) (lf 1117002668079775816) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 9298167911833444024360) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317913796782) (lf 8707655920994969059354) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2214797321) (lf 17047249022) (lf 2214797321) (lf 2214797321)) (node (lf 106114751783081) (lf 92369177608216) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038163) (lf 9298276031209849946212) (lf 14967038163) (lf 14967038163)) (node (lf 8523833403) (lf 7231970443788607258660) (lf 8523833403) (lf 8523833403))) (node (node (lf 52228882882575) (lf 954849991749959710) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004373065261210) (lf 131953878499386) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 105785658228184424664121374) (lf 114358336749576) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 107764756545596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 1116999922052169780) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557105825) (lf 7084387479601361141788) (lf 106115557105825) (lf 106115557105825)) (node (lf 16846282987) (lf 8707601871202370748430) (lf 16846282987) (lf 16846282987))) (node (node (lf 774704907278172292) (lf 3473785) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577741) (lf 1117009265149542484) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925259) (lf 8855446056262632734764) (lf 1925259) (lf 1925259)) (node (lf 132507192107185) (lf 8707863086577828479002) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421711769747) (lf 954870333587488792) (lf 87421711769747) (lf 87421711769747)) (node (lf 7852171301) (lf 117658213859356) (lf 7852171301) (lf 7852171301)) (node (lf 16711868569) (lf 84671522357256) (lf 16711868569) (lf 16711868569)) (node (lf 8389500989) (lf 130852890460196) (lf 8389500989) (lf 8389500989))) (node (node (lf 122606218043535) (lf 864783496760524840) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311925) (lf 125358553464916) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 8707502790911056789516) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 130855037943876) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 11342766243) (lf 1135009370007896122) (lf 11342766243) (lf 11342766243)) (node (lf 11953868501719538221060) (lf 9298113862040845713436) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104127639781) (lf 7674728318260832927758) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 221203) (lf 11275427880) (lf 221203) (lf 221203)) (node (lf 11142328850567662002214) (lf 1080987068958376032) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1513271053890756686) (lf 8855301945472603127860) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056419) (lf 7305703374689027883040) (lf 2056419) (lf 2056419))) (node (node (lf 1946378253) (lf 756690508633669660) (lf 1946378253) (lf 1946378253)) (node (lf 1564823) (lf 95668786282536) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 7231862342004387381256) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 140204511707326) (lf 122058944790596) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 53328528777241) (lf 810742500255236140) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138605) (lf 138553766936676) (lf 106115557138605) (lf 106115557138605)) (node (lf 1859683) (lf 6493992581253686394892) (lf 1859683) (lf 1859683)) (node (lf 3408159) (lf 130856782774366) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3342687) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 1135012668542779456) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 8855337962174994251806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 61030076833839) (lf 6936696432321592819738) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1237015) (lf 14362435670) (lf 1237015) (lf 1237015)) (node (lf 26941189365801) (lf 1117019160754192486) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 9298276011418640646208) (lf 14698569875) (lf 14698569875)) (node (lf 16712114389) (lf 129753110380576) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386186381) (lf 1008913529384468508) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622745) (lf 125355869110316) (lf 12416622745) (lf 12416622745)) (node (lf 8389402709) (lf 8707655911099364409352) (lf 8389402709) (lf 8389402709)) (node (lf 8389599297) (lf 1949806) (lf 8389599297) (lf 8389599297))) (node (node (lf 864779649745649816) (lf 1144021519279570988) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1564735) (lf 9371702677753190219800) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 7305703363693911605260) (lf 130307497681061) (lf 130307497681061)) (lf 3359023)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 900827139937992756) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738356260897) (lf 8264916049926136627228) (lf 35738356260897) (lf 35738356260897)) (node (lf 127008761233574) (lf 130851279847436) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 1144024265844047944) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399305) (lf 6862999537914772619308) (lf 14027399305) (lf 14027399305)) (node (lf 1974385) (lf 103364428267546) (lf 1974385) (lf 1974385))) (node (node (lf 88520954929289) (lf 756688309610414104) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 136349643374616) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430036119) (lf 9372063014101892137072) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 8781496945983028166692) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357615255) (lf 1026927928028200990) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 123158187999296) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862871) (lf 8781650052977196253192) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227913) (lf 114361826410556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1144021519816441908) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118368) (lf 9297996768450533867548) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68726792478821) (lf 108861181181966) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 1144030866671910996) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 9150666019036560490540) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990128) (lf 8781713113267584204826) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120409073885339) (lf 1026904287253135384) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366442524836) (lf 131951865233436) (lf 103366442524836) (lf 103366442524836)) (node (lf 16711852233) (lf 84671522357256) (lf 16711852233) (lf 16711852233)) (node (lf 1139548161054703804) (lf 114361021104176) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8191210140627843104918) (lf 1008898684836642856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 123159664394326) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 7305604284502109274124) (lf 6510338129) (lf 6510338129)) (node (lf 3227925) (lf 8707800060372300988486) (lf 3227925) (lf 3227925)))) (node (node (node (lf 882795696314450053) (lf 3490135) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11745419427) (lf 900827140743299136) (lf 11745419427) (lf 11745419427)) (node (lf 954873085387358340) (lf 9150593952646429409308) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139104396091565) (lf 8781532962685419290638) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161240211) (lf 11678081070) (lf 14161240211) (lf 14161240211)) (node (lf 105015240155279) (lf 1144037459983581280) (lf 105015240155279) (lf 105015240155279)) (node (lf 15034097864) (lf 9372080995515052818484) (lf 15034097864) (lf 15034097864)) (node (lf 2007157) (lf 7231970441589584003104) (lf 2007157) (lf 2007157))) (node (node (lf 4093878299) (lf 878297595318222876) (lf 4093878299) (lf 4093878299)) (node (lf 4362543157) (lf 125355600674856) (lf 4362543157) (lf 4362543157)) (node (lf 1007707) (lf 103363220307976) (lf 1007707) (lf 1007707)) (node (lf 8523849849) (lf 122059079008326) (lf 8523849849) (lf 8523849849))) (node (node (lf 10625756967207516225564) (lf 954857688331354156) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 138555109113976) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504023779) (lf 7674584201973245181964) (lf 15504023779) (lf 15504023779)) (lf 3211553))) (node (node (node (lf 13355901063) (lf 3424613) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824421) (lf 954873081494143048) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575395639430) (lf 7084360464600666636328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110620845065368920025317422) (lf 8781388854094412939290) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893331) (lf 15301959780) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 1117024658312331376) (lf 62125695688745) (lf 62125695688745)) (node (lf 696403) (lf 9298276015816687157320) (lf 696403) (lf 696403)) (node (lf 16980549813) (lf 107763145932836) (lf 16980549813) (lf 16980549813))) (node (node (lf 103364831715482) (lf 1080949681804935196) (lf 103364831715482) (lf 103364831715482)) (node (lf 16711688377) (lf 139649520484396) (lf 16711688377) (lf 16711688377)) (node (lf 1567320846489043028) (lf 8781496930589865377800) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 8121098337) (lf 8191237171017337569328) (lf 8121098337) (lf 8121098337))) (node (node (lf 1008911880453079192) (lf 900815592314437678) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 9372026936926361485336) (lf 8523358271) (lf 8523358271)) (node (lf 130307497435301) (lf 103363488743436) (lf 130307497435301) (lf 130307497435301)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 95119098552483) (lf 1008905281906409524) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362575905) (lf 8264925057125391384604) (lf 4362575905) (lf 4362575905)) (node (lf 7449976939) (lf 8191075022739054264334) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171595) (lf 3391859) (lf 1171595) (lf 1171595)) (node (lf 59927477723173) (lf 1008922874092453972) (lf 59927477723173) (lf 59927477723173)) (node (lf 876623) (lf 7084387488397454164012) (lf 876623) (lf 876623)) (node (lf 7584211025) (lf 107762474844186) (lf 7584211025) (lf 7584211025))) (node (node (lf 10805780617) (lf 878297595049787416) (lf 10805780617) (lf 10805780617)) (node (lf 8855301943827497320616) (lf 92369446043676) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255893) (lf 76974940848136) (lf 15101255893) (lf 15101255893)) (node (lf 16846250171) (lf 8781532974780047196196) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357582479) (lf 1116979578335592478) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 139650862661696) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 5903597691702104670220) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244301) (lf 8191246189211708604484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3260747) (lf 106501) (lf 106501)) (node (lf 8412490009117514285188) (lf 954865384912748602) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 9371810766343270563868) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 7231916388498450808846) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593105863866925062) (lf 3277185) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1062952877965025420) (lf 1117010364661170262) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302181903) (lf 9372062976718496792620) (lf 5302181903) (lf 5302181903)) (node (lf 958563) (lf 103364830920736) (lf 958563) (lf 958563))) (node (node (lf 8043492070650799079562) (lf 1080971123154092056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 134153036538020) (lf 105563719991326) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101141145) (lf 6936696422425988169736) (lf 15101141145) (lf 15101141145)) (node (lf 139104597409980) (lf 130853695766576) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1318945) (lf 1035920282600914984) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 139652339056726) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510223393) (lf 8707556834106585333772) (lf 6510223393) (lf 6510223393)) (node (lf 3375385) (lf 129755660517446) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3244381) (lf 2617319431) (lf 2617319431)) (node (lf 15503515783) (lf 1008911878976176192) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 9298185919634883772444) (lf 1630279) (lf 1630279)) (node (lf 1135039063399415980) (lf 8781541969884674048014) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5704491033) (lf 12483387450) (lf 5704491033) (lf 5704491033)) (node (lf 131404458745999) (lf 1080989267981631588) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 9298059838636526469184) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 7674728328156437577760) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214830093) (lf 878304192388087836) (lf 2214830093) (lf 2214830093)) (node (lf 4362543145) (lf 139649252048936) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 122054918258696) (lf 16846151899) (lf 16846151899)) (node (lf 8523817073) (lf 122059750096976) (lf 8523817073) (lf 8523817073))) (node (node (lf 123705863954589) (lf 1026915282369413164) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971869) (lf 9150287705672744402968) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772442787) (lf 103363488743436) (lf 15772442787) (lf 15772442787)) (lf 3457315))) (node (node (node (lf 9740061028098481635332) (lf 3424615) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121808009) (lf 1008916277022687304) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453641) (lf 9150449844055423057960) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735787) (lf 122056126218266) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642899) (lf 16107044875) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446953) (lf 1144046259834699888) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443416773) (lf 9150666047623862812768) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040562678857908) (lf 1343524) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 1134992877333479452) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 105565196386356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1567320846488993820) (lf 107761266884616) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 14167666970339222224960) (lf 108863462883376) (lf 14167666970339222224960) (lf 14167666970339222224960))) (node (node (lf 11208532131) (lf 963865987097739310) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 6346436651858344083484) (lf 8523341871) (lf 8523341871)) (node (lf 1062975421309026468) (lf 8707745985290935238668) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 1080971124630487086) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819325103) (lf 8855193845887406506012) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 8781541968785162420236) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 110512261243017) (lf 3195245) (lf 110512261243017) (lf 110512261243017)) (node (lf 828755251310133384) (lf 1035937878545055816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 9298113868637915480104) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485231) (lf 7305703371390492999706) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 16912572540) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 1144052853146370172) (lf 97318524526761) (lf 97318524526761)) (node (lf 1540282755446358038) (lf 9372081019704308629600) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 2056315) (lf 8191147092427720228900) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 810734803673841694) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001528610971) (lf 139650057355316) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 108860778528776) (lf 69825364418591) (lf 69825364418591)) (node (lf 3416479) (lf 8781650074967428808752) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 1080962875944468532) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691323553) (lf 7084360458003596869660) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906726115) (lf 7231862345302922264590) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206988891270258698) (lf 3408249) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304007577765) (lf 1035944475614822484) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925315) (lf 9298023798844391161900) (lf 1925315) (lf 1925315)) (node (lf 62129722499121) (lf 114359544709146) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 32437673631771) (lf 900803497686532120) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 105563585773596) (lf 1482805) (lf 1482805)) (node (lf 15101255833) (lf 78074452492296) (lf 15101255833) (lf 15101255833)) (node (lf 1024109) (lf 8707863092075386617892) (lf 1024109) (lf 1024109))) (node (node (lf 87421577519247) (lf 810740301231980584) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860061) (lf 138551887888456) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465621479582) (lf 7305550241306580729868) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211535) (lf 122058944790596) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 4630814725) (lf 4630814725)) (node (lf 3154452519) (lf 1080966174479351866) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 8265096193911231774748) (lf 1859779) (lf 1859779)) (node (lf 132507057873125) (lf 7231970431693979353102) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 95668115988618) (lf 13087506460) (lf 95668115988618) (lf 95668115988618)) (node (lf 61026184060943) (lf 1026943873429831776) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716473473078771784) (lf 7084387492795500675124) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056437) (lf 129753110380576) (lf 2056437) (lf 2056437))) (node (node (lf 2214830107) (lf 1143997877564981272) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 138549069316126) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227672) (lf 87970057289736) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140204578824383) (lf 130854501072956) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 53328528793625) (lf 1144006673658003496) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399599773) (lf 138553498501216) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025113761) (lf 87970325725196) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277083) (lf 129756331606096) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9597689991) (lf 3211615) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 1080969473014235200) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023060679) (lf 9372062967922403770396) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929839) (lf 8781650056275731136526) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10182981059645553180690) (lf 13423370312) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8781505959783715618958) (lf 1144039659006836836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 9150666030031676768320) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 122056528871456) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093878285) (lf 954870333855924252) (lf 4093878285) (lf 4093878285)) (node (lf 8120639513) (lf 109962706092076) (lf 8120639513) (lf 8120639513)) (node (lf 6510305365) (lf 7305703361494888349704) (lf 6510305365) (lf 6510305365)) (node (lf 8523620417) (lf 129757271130206) (lf 8523620417) (lf 8523620417))) (node (node (lf 123705863938201) (lf 1116987274916986924) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401632412) (lf 8855193843688383250456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418382426148) (lf 1146892) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375401)))) (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 837768496066019380) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 7084324429206577840156) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 8707863078881247084556) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793297612932) (lf 3342701) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538393350181) (lf 1117002671837872200) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399365) (lf 9371954888128416448552) (lf 14027399365) (lf 14027399365)) (node (lf 1144046262788374702) (lf 8781442897289941483546) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3825475609) (lf 702645114081869848) (lf 3825475609) (lf 3825475609)) (node (lf 132503030849705) (lf 94568200896536) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134471) (lf 9372063007504822370404) (lf 14430134471) (lf 14430134471)) (node (lf 17114833147) (lf 8191201135623248773156) (lf 17114833147) (lf 17114833147))) (node (node (lf 52231030431759) (lf 954870333990141982) (lf 52231030431759) (lf 52231030431759)) (node (lf 137451571470490) (lf 136351925076026) (lf 137451571470490) (lf 137451571470490)) (node (lf 105785658228184424395685918) (lf 8707800026287440527368) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3383707) (lf 8781532987974186729532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 125905424130181) (lf 1135006071473012788) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115288670369) (lf 7379535384781250838556) (lf 106115288670369) (lf 106115288670369)) (node (lf 1126030764565946594) (lf 96766553096206) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 85771370446980) (lf 3506553) (lf 85771370446980) (lf 85771370446980)) (node (lf 103915460010125) (lf 1135023663659057236) (lf 103915460010125) (lf 103915460010125)) (node (lf 128657491771530) (lf 9298167914032467279916) (lf 128657491771530) (lf 128657491771530)) (node (lf 132507191877809) (lf 8781650062872800903194) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102815008792731) (lf 963853892469833752) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363716799950966136868) (lf 123155772080156) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 15101239497) (lf 7231817306008113594376) (lf 15101239497) (lf 15101239497)) (node (lf 139105067180221) (lf 103365904662576) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122608365592719) (lf 900827139132686376) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221912093) (lf 131955623329876) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510338129) (lf 5903651734897633214476) (lf 6510338129) (lf 6510338129)) (node (lf 3326223) (lf 8781713136357328388164) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (node (lf 11745435815) (lf 1144016569262653498) (lf 11745435815) (lf 11745435815)) (node (lf 11953940559313576148996) (lf 8855401011470265925660) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127639725) (lf 8191237152325639897102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 679955) (lf 13087604776) (lf 679955) (lf 679955)) (node (lf 91277957943850287122137102) (lf 1117015862219309152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271053890756680) (lf 9298023803242437673012) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056403) (lf 7674638256163890004000) (lf 2056403) (lf 2056403))) (node (node (lf 4093878299) (lf 774704907143184412) (lf 4093878299) (lf 4093878299)) (node (lf 1368215) (lf 102265856147496) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 8191093033839028895752) (lf 1794139) (lf 1794139)) (node (lf 140204511576254) (lf 1605700) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 53330676293657) (lf 878300894926897196) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138589) (lf 136355548954736) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 6936714439023520940044) (lf 6913040483) (lf 6913040483)) (node (lf 3440927) (lf 8781713150650979549278) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061833) (lf 1135014321366990912) (lf 31339370061833) (lf 31339370061833)) (node (lf 963880284776317062) (lf 8264916056523206393896) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 69826438324271) (lf 87971265249306) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2080579607) (lf 14362894422) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622125) (lf 1135033559263707238) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 9372062987713613070400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114357) (lf 130852622024736) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914654638221) (lf 1026906486276390940) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 131952938975276) (lf 16711622837) (lf 16711622837)) (node (lf 6510256157) (lf 8781442887394336833544) (lf 6510256157) (lf 6510256157)) (node (lf 8389533793) (lf 7231970450385677025328) (lf 8389533793) (lf 8389533793))) (node (node (lf 1008894837821505688) (lf 810743599766863918) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592315) (lf 9371720692151699734552) (lf 4362592315) (lf 4362592315)) (node (lf 125909316706469) (lf 7674638245168773726220) (lf 125909316706469) (lf 125909316706469)) (lf 3440943)))) (node (node (node (node (lf 1204357) (lf 3195197) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 954862086377865268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592305) (lf 8412490002516081475612) (lf 4362592305) (lf 4362592305)) (node (lf 130857387475110) (lf 6936669404126758780942) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 122891) (lf 3309935) (lf 122891) (lf 122891)) (node (lf 59927477755949) (lf 1144024269602144328) (lf 59927477755949) (lf 59927477755949)) (node (lf 936859236700815496) (lf 7084360466799689891884) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584211053) (lf 8781496940485470027802) (lf 7584211053) (lf 7584211053))) (node (node (lf 10805780631) (lf 774702708119928856) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607917) (lf 138548666662936) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 9372081028500401651824) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816747) (lf 7305793448880598712356) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 1035914785042776094) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026797) (lf 131954281152576) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025162911) (lf 129751499767816) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326217) (lf 122058407919676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73733) (lf 3375433) (lf 73733) (lf 73733)) (node (lf 125906229436549) (lf 864793392365174842) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305052832) (lf 8265006121918684200988) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 68727060930661) (lf 114358739402766) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 25840603750407) (lf 3416479) (lf 25840603750407) (lf 25840603750407)) (node (lf 846773498580074636) (lf 1008923973604081750) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465167) (lf 9298239971626505338924) (lf 5436465167) (lf 5436465167)) (node (lf 1085498367919390896) (lf 90170691190816) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 102815008776339) (lf 1026927927625547800) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098981675520925860) (lf 136349911810076) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14295834777) (lf 8707556831907562078216) (lf 14295834777) (lf 14295834777)) (node (lf 139105000128700) (lf 122057602613296) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 8191210140627843104910) (lf 1008913530189774888) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810909) (lf 125358687682646) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689952801) (lf 7674539165976971395084) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277077) (lf 122059079008326) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 954868683447631936) (lf 15503515811) (lf 15503515811)) (node (lf 1026930679425286276) (lf 9298167905236374257692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104127590573) (lf 8191246159524894654478) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 115459056910483) (lf 13087653934) (lf 115459056910483) (lf 115459056910483)) (node (lf 131404458762415) (lf 1144037463741677664) (lf 131404458762415) (lf 131404458762415)) (node (lf 16107839688) (lf 8855301948771138011194) (lf 16107839688) (lf 16107839688)) (node (lf 8389599349) (lf 8191201133424225517600) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214830093) (lf 810733704162213916) (lf 2214830093) (lf 2214830093)) (node (lf 3825639465) (lf 131952670539816) (lf 3825639465) (lf 3825639465)) (node (lf 745499) (lf 107761266884616) (lf 745499) (lf 745499)) (node (lf 8523849841) (lf 1622086) (lf 8523849841) (lf 8523849841))) (node (node (lf 10625756967207516209176) (lf 954870334929666092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472861) (lf 139654620758136) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772459235) (lf 8191093036038052151308) (lf 15772459235) (lf 15772459235)) (lf 3244321))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 954873085252239432) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 8264952085320225423400) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332567638062) (lf 96767358402586) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671562903) (lf 15302418532) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446959) (lf 1135039056821846128) (lf 62126769446959) (lf 62126769446959)) (node (lf 696389) (lf 9372026969911710318676) (lf 696389) (lf 696389)) (node (lf 16443547861) (lf 108862657576996) (lf 16443547861) (lf 16443547861))) (node (node (lf 846764701413228684) (lf 1080971123422527516) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416524441) (lf 105564793733166) (lf 12416524441) (lf 12416524441)) (node (lf 1567305452923551772) (lf 7305793433487435923464) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 8121098305) (lf 107763951239216) (lf 8121098305) (lf 8121098305))) (node (node (lf 1008911880453062808) (lf 900827139535339566) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341807) (lf 9372062965723380514840) (lf 4228341807) (lf 4228341807)) (node (lf 134705543946405) (lf 7674728317161321299980) (lf 134705543946405) (lf 134705543946405)) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 1008913530995081268) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362477601) (lf 9150368772665060474908) (lf 4362477601) (lf 4362477601)) (node (lf 7315742819) (lf 87970459942926) (lf 7315742819) (lf 7315742819))) (node (node (lf 1269899) (lf 3473779) (lf 1269899) (lf 1269899)) (node (lf 59926403915789) (lf 1008922877850550356) (lf 59926403915789) (lf 59926403915789)) (node (lf 647179) (lf 9297996777246626889772) (lf 647179) (lf 647179)) (node (lf 7584210993) (lf 8781532969282489057306) (lf 7584210993) (lf 7584210993))) (node (node (lf 12416458905) (lf 810731505138958360) (lf 12416458905) (lf 12416458905)) (node (lf 1080961229026328744) (lf 94568469331996) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711868629) (lf 7674476113383164837896) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 8191246171619522560036) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606352326807) (lf 1144001176099864606) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064504349) (lf 123158724870216) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612319) (lf 6051171644292049518604) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260685) (lf 108864805060676) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 963872584167505978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 7822320292945868685340) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 7305703364793423233038) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961593105864873598986) (lf 3309953) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1062952877763625100) (lf 1135024763170685014) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449862223) (lf 9372080991117006307372) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 107762877497376) (lf 958547) (lf 958547))) (node (node (lf 8043618172539944263818) (lf 1116976279800709144) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516119) (lf 117658348077086) (lf 516119) (lf 516119)) (node (lf 16711950489) (lf 7231844327605877866504) (lf 16711950489) (lf 16711950489)) (node (lf 2089087) (lf 107764756545596) (lf 2089087) (lf 2089087))) (node (node (lf 18144022470681) (lf 1080956278874701864) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187757) (lf 125359358771296) (lf 106115557187757) (lf 106115557187757)) (node (lf 794657) (lf 87970325725196) (lf 794657) (lf 794657)) (node (lf 3424537) (lf 130855172161606) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1008913531800387648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 9150666010240467468316) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135037413930598572) (lf 114358739402766) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5704687641) (lf 13087752250) (lf 5704687641) (lf 5704687641)) (node (lf 855780697969049742) (lf 1117018061242564708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167571) (lf 9150593972437638709312) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 107762877497376) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093911069) (lf 864776899690758172) (lf 4093911069) (lf 4093911069)) (node (lf 4362543129) (lf 95669054717996) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 1114120) (lf 14967070875) (lf 14967070875)) (node (lf 8523817057) (lf 1704016) (lf 8523817057) (lf 8523817057))) (node (node (lf 106113677910169) (lf 1026927928967725100) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905906333) (lf 9297861658262689251352) (lf 139100905906333) (lf 139100905906333)) (node (lf 8634112179769926238370) (lf 107761535320076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522851))) (node (node (node (lf 9740205143286557491204) (lf 3457383) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716168319113) (lf 1008916280780783688) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 9298023796645367906344) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192090799) (lf 1261594) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546503) (lf 16107266160) (lf 10671546503) (lf 10671546503)) (node (lf 11216124826914795126824) (lf 1135043454868357240) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134154714497220) (lf 9298240000213807661152) (lf 134154714497220) (lf 134154714497220)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 18144022454287) (lf 1144000076588236828) (lf 18144022454287) (lf 18144022454287)) (node (lf 1414197357364871227) (lf 109963242962996) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1826911) (lf 8707745983091911983112) (lf 1826911) (lf 1826911)) (node (lf 14167657960940944228416) (lf 8191291214212866113584) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 15235063971) (lf 1026927929101942830) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 6420223628153316507676) (lf 12953575611) (lf 12953575611)) (node (lf 1099004218327990436) (lf 8781532961585907662860) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p33721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c3c783910e9a200c522868507de426c50049fd8d02185a4fcc45f1b0d27d61ab809f14a629f43b9877b0ece073c5488a89152a1c3c1c8874d14721a0434283ef072a2a144fa824905e60d0c68a84208ffb140400e802908de24948358931124e1dec3b3893b128e1c3c3a686811272117c8348d8687eb0724280837b06ea23342a283f511811fa645b87fc8c070d241a2809f013a06c42e281ba87eb00a4280801d08de0d1c1a2835701e2037c53a8a5700f60cfc1a081130f7a1e3c401834307ea0fbc1f98ab3147a26342cc83538e361d3a1a0c349068a027c04e81bd038a06c44c6433f8492091c55289f90c2e424c3448aa90eca2aca172c78f10060d0a0e4c2e50e0a0dec1b781c90a62149419f41c985ca1c141b7837b039214d4294833f9532427450d41c985ca1c143018341067e0dbc1bd837506a60d1446681c90a3e286c52d892f156e29e484c87730ef61d9c0e7807b072a2afc55d8ac10e1e1d3434289fd05e61084139881f11561fa20e4c70506de0dec0e48a1d153a425e06f893083931c141bd854506de0dd41a48345013e027485481c91422247c3b380ef146641cc4c341c98e0a0dec1ba81c9103b1b9c52b41c98e0a0d0419f8349068a027c04e8767039203bc06f898d20e62aca0e4c7670ef60dec1a98345013e425c49d89470e1e0e443a6874f1246198c342850d0b42246c3698913072a0bcc2e681c90842182440e90ab917221e2854d06b213e037c853caaf0ee6295a84fca2f0ee62842172c6e90dda1bbc1728a17143628bc292856d14390b9601386ef002a1bac11f86ed0dd2233400e909f0a521494296808f05ca4284852c92b154229d4107807b1aa1428e06f8934a143037c2b68942a0ef009c00e874d0e9e1a14340851320ed427e37686e915322afc84f856d156d427e3768a990a7e427606f892e8c0723341a2835306ea0dec84e86030a6a147c2988a7914b624bc84c8ab700f60fbc1ca877b0ee61d9c0e78abb157e2b04089870f0f7e1d343c48685103e427c4fe4603919a42741bd837506a60d1404f860312562a6452b85290a4a29d454e807b0ef61dcc3b381cf15522abc55981130e1e1efc1c8874d0f1228f4342881f07de0e544fc909f85e6108284ec36f06f60dd41a98345013e247c5088a1b0a5214945098a1d00f61dec3b98767039e289c5178a3302261c3c3de83910e9a1e3c507868510060fbc4f7909b848e0d0a301c8cd0c06037c84bc37b06ea0d144928939125e14943fdc93120d61dec3b3893b128e1c3c340874c8c070dec1ba8345013e09243fd8603212e42661a2809f147e0e4438d871515821d6c55f50978a4a037c491906b0e2a0e423fdc37b06ea1b9e06f89248c071b9c1bd870306ea0d4c014801507de0e541a188030f1e1fec19780df040a082c107892f122e24d4294852508aa41ac32b8602a12b40147f0509384b61a0c30b50918f7e22ac40f508f8dd21c12846c4050e1e422e07a874ea1130f5c0bb50879fa61e3444140f58956027c04e8029004e007400a85a501ea077c0d850858df20cea841c81d08414206207875105a60d4283fc11d011d0b9600a802908ae24c454e8ac5143a29f4225820f05c941f683e877b0ede29b283eca5d0ee22b4283dc70f0e660aac39b507994d61dec567507784be0d4283ac773159541ce2d081baa0e31c6c369506fa0de08341058a20a0df277410789cca0db298410689d2a0d724c44a18773124941a603d88c0a0cf3bc479d829f1bb541961fb90638e160dfa57fc77315fd418643c88b90fcd417e45c884c9a9b1c3c3a642e580f63532171c2e306960b9282ec0e520b720ac3dbc8950f6d1cf639e86c70e71416638a838ea0af1bc439d90558d9a17ea829c6f30e7534567fe881c8bfb095c2ed8612887717f43648602886f10ec1a2843698fb320463d875f18f9344e1a2834b050d339e6738d130eb63452828c6f70bf1413e202874ea09b0ddc144504b809e4092824c51108dd02c604d82b3009e02c2823c8891053228c414504586e20a24821c34b086541060288456859f0b3c1a187ef207f22ac4034471888611c281ec09b00a202c281dcb03159e1d9c535503986e20ddc0fa5037854a02c281ac2530c2d0a161428347051503d607b80f50b4a12ac0185033813a0312818c25b205f1754309502d807e0a44052902b85fe1fd63cd88b50fe940a604e80c3018a02340458101081a0ddc7ee50278136110c039846f0062135405780c5018603ec096840d0b2e07740da5025813602c2811c57920431e7c80fc89510bd407621e85e5008e113a80dc6f10da5406631284aea02f1ac426c47e590d61f9280ac55b0da5404e35586250cb5404616380bca01f157c25747e3807e1f8c052c09501494036023826b08f6402e02f8080817b025c05e5009811a022c803c37705054016362884f200722dc44e4831916620c2800c69b0c7d3ffe1a187fb1ffb22e44014ffb85821a5418f4ff984fa02327fbc10d03a13fd6017801908ad3fce03280bc9fe31aac26b4fef88221c3c7ef4fed8f323fae45987a49fd304541a84fe791661f0a7f2c7c5116a1e9a7f1c88d10d61e823f1c2170f3a228c3f14fe189be141a7efc5990e9d3f7612983509fb7088411780308c33096c30c4fd984a6184a7ebc5cf0bcd3f561aa821107520cba7e9c5cf0c11) (ReplayFast.packedGroup 6 0xc44577508b813e026c1768e7702a6376a788c027003a1a04342825e95ef3c44565876b15ed3c463b4877515a12abe544894d07262a12512c0f5129a0e4c1eb83d107862abc7888a2514fa283a788cf091e221d7c49880db14393c464a380db14653c264b5875f12fd2896202870f0e9a1af653e866306ca28743ba8a270d021a1451289ef04920bb41fb82cd0fda1fbc3c78789114a21f438086bd0c112abe07a894d149b0f5c1e88aae929b0a3404f809b004e00544fa88f10eea1dac3af908b149a270c4d589c70e7a1c3c328873702f208f44dc86f5129a269c1d18ae384222baa526c28d11e21dd43b5875f211627d45718a4d149e10147844ae3851a23c43ba876b0ebe422c8488ae3080a241c784c28d0136009c00a873d0e1e194439b874d047a1bd4356906f1e123c4414a8dd895c70a3404f809b004e00544bf8b0707461cf4328823d15ce083457150918136027c0bc508b895a2bec57b873d0e1e421e32d907d8de21cda83acacb0eba2b52839c8f10ebe242a835c7750ebe2bec18b89ea952b0f5c1ef8a94a0d3108440f878911521c02738c9a701be26c26e7c8d911ba0e7453e4d158ebe1d8452e4af181b6245a577c68505c527d604f89f495d7027c04d8ae39ce205346e74ac984e62b0638087eb113222b255fc09b15f62afc4f54abb86d20ce24f4cabb13d12afe32a82bc95771dd43af877914e2274c533870f0caa1cd255bc3b3073a256a557c9151553253406d89a6954b0f544a7891701b6273254eca11124a036c4af4a9987a20f6c54ac9d30ef22762548ceb71d8e0a7c6df4a89936a1dac4e14a8594fa28be50e876b145d29f61b286dd041629e6380832f0fd2229a536c9e915a21db452e49e98ed61de453641b793b21dac4f441b383660d340db4a5382c605446d74a3d83a228e63cd8a1b916a1f52509c6f10ca217e436687328ff710443fd48218dea1cda3c6c85708421e3441049fd8842424408947bf91561efa4fac3ff0711249e04f809b1a6a054c690489b8df60f4439b47fb813e027408090728e070da437d870281eb03d4481470387a20ce20e4c089092d03d64668029003a00540e4850101ea073c38185350a721bb4298846f1426247c0478705143a01ec1a3837513f22844512877b0ece185c513868114651c0e0e780f5039223343818a1d0ff61bac38283751422427c3bd8767144e28cc328887f8e1e1cca3fdc1cf143a285c2808029004a12ac27784ad004e28843fd8541123e03c443f8705068a0dd4508909f0ef61d9c5138a330e1e1b4c3a686810bbd21fe36386e9213e28bc3b78759144e28cc202874d0e9e198c340857f144a214e7f082491fa620764298801913221fa3fdc1cf143a285c2a2837b0e0a1ba42b68a2e8e07073c50b85010052007400a853f0a76023c2378455123e284c03d89f9144a0fd419f8a2087eb1bac53a83470e090cfe2258d7c839f1bbc1b7870481eb23340148027003a005419381cf0e0a1bac376845b047e03d429f853b011e4294851820f0e06037c49340f5804e0c9c00a81cf0e0a1bac11f86ed0dd21b5436388cd06ae027c19f83f501ea2abc550876f0eb2083c5548ab3080a0e443a68a3d0cc61a041d08aa5065e0924843880081eb23340e481cf0e0a1bac37486ed004e0c9c00a823f07ea0cfc014845b0d8e14043fd8ae30eb22b9c202874f01ea428a3fdc501041e1c0c850854115221d6454a840521150fd6014801508b62a74562820f0e0629f42a09096867f00a400a845b07ea2a74562820f0e060cfc53e43f587ea00a400a845b0ee6429c571820f01be41ac2a08a910e07112c78d43f594ae29742b68a6c867f150406f906a839f07241ba870306f6073c29d8535067e2074280834507ea1fec4fa47fd8f1e226c36247fb8a021dec3b387fb01be2aa4559868114351fee3b387fb01be429c3878ab28ff700a400e8475004a12ac27784ad004e1b4c2ef877300f2241c39985eb0ca2136424b43f58052009425584ef095a009c83589310ff61ff219fc1c90a0200a401284ab039e14d4277853b06f61c0c1ba88cd095a009c00e83f508ea207419f906b12621ff63bd87671276251c38787bd8da6177c1a0c6510e650cfe1a3834506ae027c07880df153a0cfc1a090a70ece044c55987bd0e1e1e3c1c88803147a0fbc1a143f5839e14d429d837b0e060dd41a38345119a0c9c0e48a3907ea123440e87fb14a627f43fe4a5393ea1dec06f8aa89473009c00a8a750baa12142ff85f90472195c329907d15ee41d453343f58a0200a401284ab09de00541938345004e08fc40e83f50ff61ff450d860d0d021b4c387907d20ea2bda50dc347068a1d3436686128ffb1ff43b389f581be2a723fec0df15650fd61a383f512621dec3b3893b13fa251a1faca1b01be2a820e7c37b06ea0d1c1a28327039214044668029004e007400a808f08de0fd429887fd01e227d403d89f9039e299453a823f143629820e7c07b003a00a42378349068e0d14255809f013a28e40e785a30376294c53a8ac90ece2bc253ac5d50c29294e1938027002a08fc04f809d1a4e34d46c88d510316083c4c94a39805200542698a390ef62b246c38d8d0c2a11e42ea84571af928e61938027002a2bac30a85d5047e2b6c50dc20f1aa1073e1a3834506ae027c4fe8ac9039e1dcc0898aef0f7a)) (q (ReplayFast.packedGroup 6 0x3d444d8a6d03262a2404f809b03ca05dc1c983cf07a628bc53e81b6924f12ac363874f20ee169244dc193013e026c44d891f83ce05ca48dca7d11a1245e20589f4922b10143a849138e1e1d2a487c5871dcd22a6387874b1fe21cca44dc193118a200c014853d0a4e007423785c9023a249c04f809b02a2058c6da8db708fa239240fc1511a35200e04f809b059f056c529419383260b3c48545cd94fa27aa167c0f5059e1d5448342cf9182173416787cb87ee1ce44da43f783d20fda3c4c6db0e011ce61e8836908431bd419c43f7813e026c844433f8eba242a167c8e1032603d415ec7611215072e04d809f02e61d844a3897f0396294a0c9c0f50b9a0af40c9809f01360b3c2e283f7067e24544d68405149a10d40bb836915510cfe07a85cd057a064c16785c50b3215fc2ca83f708420cfc49286bf813e026c0b9895f037e294a210c70f0d7e268c21046bf8e1e101404f809b0d7e10d40bb873706d2243c379891f01c224aa35fc39307a20f5448f8a7d122d108621086f311361cdc1c983d707aa236406d8a7d129d108638784050e9a198c4fa83650e720f5c1e884210d7e1b7406d8689141e25ca39cc4050e1e027c04d843502ee1cdc1b486d50e0222943c7884d0842036c4b28fe112d11afe04d809f02e60f444ad8421942e03744ab43f78eee23fa167c70f209e1d3c3a583ed0822103c331833f07ee0b3c492877712750fde4d68777137d0b3e0778367013e0fdc37887370e66195c18e84210eee281412382f3059e39dc0c58f3688430e4c4f989d3211629f44af83dd14210fde210877713e60fdc5304421940a2b6c1fbc2470db2273219fc9890eee26620c9c70f032606f42e2904f0e9e1d2c1f6840b0822103c33186810d7e108419f83f70dea263406f898688432454492891b125624e41b2824705e61b6c38088a511521e3c3c48879103e3f4c21089350726194439e43f78d7e03bc19f86f51ce21bd436a836713de0fdc39c81ed07be373c46843f78daa027c04d873102f2036c1fb433f8d7e12b42558029004e009400e80150e66194422d85df0da613bc291808f11ca233447488f500f60cfa35fc029003a0054297851d011e11bc47288ed119a230447c807b13f1064e387809f003a00545058a0103261b5436c86db0dba1cdc399865114c226e44c98935154228840e2852f07ba0f140478a8112de290c03d81271a55070609381c11cdd0fde1b28953048e27320c9ca0114161c3c37f83f707da103c4d5874b0afe165435f8915135a26944c18367134607144e187cb1006064c1a182c91d911afe38786ff07ee26ac3a58595081e0fb450583650e0222943c788030d7e244c48d892f048e03cc1a146bf8e1e1d2c2ca8a0b13461afa4d5c34d0e1e00743a486810b96134435584710e661b2c379851b0a911afe1b2840f07da1c04452878f10060d0c12388d487ef2804505870f13ea1d343a786630d021a142bf85950d7e0d9c4d183f7013e026c4d689ab134a260c4de83ef038a092c1a188070f121f3c0c8812702e62312500ca0b0e1e248c466904f0b2a2bbc20289f50afe1d3434086bf13460d9c33183f7941e28041fb8a44941f092438088a50f1e200c4268879068618243618507147e0fe44c849ef93de283c1fbc24707ee2732512c8b91149248e36a86d90dba1cdc39983d10ca2288235fc9151226246c491892f06ca091c1fb80f30686200c405878f0f16229442a87010d7e141a15ec2bd14492a561b28ac8944b03d43f5c9070eda2382381c8990fd50af615e88d101ea1c0c5128aef11a92a1621c834705bd289607a88c1080a27d41b3890711ba1b5c1d2870b07ee0dfc4e1880e9417027c04e8599036527d604f89d58e360e4215ec8c1057a0f341e989b492b70d9c36e80db12a6256c4a5824707ee03bc4e6c3431006270e3c788a50e0126d646280db11b10af607a8405057a0da421983170e05268e07880ef13210af638182b781360c5c15b82bc92631b743804703920e1da447f42b78136009c00a83170ca608fc15b45cd91e2173407a87750ed61d7c49889a30e0641ac50589eb07aa2afa4d1c9c3134626fc1ea89438caa1cf2381c0f50ed6241c49880f50eea173404f809b004e0054387870313c60f544fa873d0e6e05e452386570dea25d411f8adb144e0e7c1078aea8e0724c438785cd01ea1bfc4a185470de61c0c39b8a951549250e498870f0b9a03d44da89430de61cdc1ea88d0936b10141b490769287027c04d89b50e7a05e432a8942936b2a541ea894393aa253c07089cc926303d43bc875f0eea173453689d314ce29c432a870f0e720f7c54c8a9c8b9b03d44a18d150b9a1e1e538877915a9173607a894314da1c3c2e689b5126229743bb8acb05f20d943c38a1d0dea1cdc3998393078a0f743288a4112d62b141f781cb0db241a24a6c8ab11511e1e1d48a7c8b9b03d4536828d013e1dd43bc8a67135a17345088a7d07260e7482c8a368b9b0d9438784ab0dea1ccc318865120da298436c8701114e1e1c43985e70b9a173c3698a650d021d343a584110a1a16924a1c0f5129a28945688a850ed62abc1e7894312f92a1607a8a25151225341c98a8515a20f3c4a1896a95a3282c56a875515a1282e3b5875f160d250e57b8a89013e026c478876b128607345778a0b211610b45294aef813a) (ReplayFast.packedGroup 6 0xf5432d868d1247094c53a46bf8382064c1fb86bf0e1e413c2e286e79006231235fc0f50382064c4ad873907ee1afc373875d12691b9e55680e114550cfe19f89028d7f25e43ae897e85170d3409141c18382064c07a895b14d61d74538870f1fde262414586c90daa1bcc37a8a5714220d6c38088a50f1e213435f874f12760d2c30a845d0f1a296c29386e68f1b03cc26f85088d7f15fc2ca892b14b50a2e7f78989122e28dc387828b068a1afc3a7428b922e28dc38784ad05161afc3a7893b0696261a35fc09f0136171435f817312bd1afe04f809b024e39bc0ae8dba851714f4492828b0b8a1afa145c52f00520094255852309de1c3c256874f12de24ea0e0c19301ea12ac01480250eee0a2c387891712b6292c1f781c10a5e14f42918aad127e2af4277835f01e2137c491874f12760d2c208840f133a28240e2898305ee1b2437a8615145611741ca878d0a11248e04f809b0b8a248a4c1c70f095a1d3c49d834512df0d2c36985d50e1e1cdc4d687328383256c38784ad12de094c0e085c50e9e0d14208899d1306261e39b8733130e26b632d82b120f60a0a4c3c029003a175453a86d30a1e11ba4c1ca8d013e027401480150de61bc4556845515be112c74e8e5103163e9a0e0c96f122e292c3878029003a282c4ce81c1209211bc489851d0a4e143c3068aad127e1b4c37a80df1455070604f861514ea1b244c181c112f1260e256809f013605dc39983df0cb525be49d85c50b2a166400e8471013e02745468aed157a267422f8ee11d4605fc72c49239006248a49dc70f095a24ea4a7c5950e9e0d3428d492382e625e2145c7650eee03d44ad8b02832703d40c9828b12b6226a46cc24f061a0b7a145c193051603d235ec01d002a173608e808a85170dc447f908f0b9a240a0c9c19301ea009c00a86bd06e20c641ea83d111b21ad435c86510482269c14548d983261af41e883d707aa03d418c8371130e0e4c0138015135a1cbc328892304820a0c145834b087204744c1894f11b223d41088af0929f255c4a7821112dd260e4c188d8935b064c35e83d107aa03d418c8371095a009c00a86bb134e0a141448241049e094c378887f0d251b7636e8982934f125426a49a58a22169235ec6bd130d2666360850686831bc41a04987930e03d24c6c4030871261e4ad890293070d6c53c497d881e1a1412782e892d71b3c39b419381ea064c1b58420832703d40c9895b86f2423a49dc74f1226246e207868c8327240c07a819311360dc401380151236256c20284330626090449d489b91362b2c57a877914cd226e83c889b0eea297249dc193013e416449d890312b71bc448d870f0e6d24ee4ad84ad0cb6292c5158adf13ce24ec57a495b92b61dd45138a4715b6278c108839d1de5256e256865b148228745658ac513b224ee108839d0c723c4a44dc7770ef22b2a3fdc34b068a0a220c9c19301ea06dc48186bd927623c20dbc371080a0c642194193832603d401380150f0e0dc418c843708660d2c0db81e50a9a411414184950d76194432a8240836f1e1c04f90590d7a06dc39e47878f0e40ea0c9c0f5013e026c01380150de6064c39b873d02ee1c3c44d87fb0f0e0dc448d86510caa0c641208433128f0d2c141491ba0ea1dd43af8afa91371cd407a47fb813e41642558027002a2b3c5258a2b160640ec3b181db15ea26742d386510caa161456f89e7048208441ce8f0e83271bcc07a819312061cd61bc87048d7b0dc4255809f159e292c515897916060e7c3b18af5063210cc201899d0b4e16140938e9283271bcc0c980f50e6e1cf438781b79e1206dc50e875f146506de04f9059004e00540db87750ebe2bec52783190ca219541cf8abf04822b8c57341b7813e4164013801514822b541cf875d036d17363ba88f08327064c50e87791421064e3c3870f0e6a027c82c8027002a064c520896b14ba0e543bb81b79596194432a8241158a2b8c4ec4193813e416401380150eea1de44f48a6712be0a3455b865114c2090457140f581ea064c49d8946832703d44a3875f0eea246c0db889b03260dcc2e689bf15f6101438789f50e9a10d4523839307aa0f4435e89e28b9b03d44a3891b036e226c0c987fb0e721d7c4e3895b14660e4c1ea85cc924f1b6c7f08701144a21323fdc373211a101438787fb0e9a10e449389758d5a1cca4adc09f20b21d7c3ba8027002a0dcc21b8435080a271c57d8a33149e41ac15b839d041608e4779495386863ff43f3491b9236251e44d88f0923703d448d893b8ef2238249cc191068640fc3e7492b81e63f823c3cd150f0d246e0c981b7113603d439c81e512560e4c1ea88c5123624e249aca3301c22aca48dc521126a246c46c492b8326077c0f2811f036e226c07a892b12d63c243ba84050e1e25d449387369257064c0db889b01ea24ac49cd08d20e524ae0c981b70e72226c07a85210e7a24d449588f10eea23fa49ac9b101c2269a495c027002a194432a823f20de059457541b79136064c07a8a6d15a20dcc20281b7125624d41a8889b01ea2bdc568819314da101449d81df15de12ac013801d127124ee0c980f5113606dc495893514da2bdc568840515de0dcc255809f013a009c00e81b106a224e612f8f110ea21d342d286cd0a22184249ac117100524be2ea8610925725ac3b5897c836f))) (q (q (ReplayFast.packedGroup 6 0x217e42f88951055283e507813c949b059c0aa8db894971c643a74a478e5a1902522c48f09a9267e01a899e94873244646875f1925290627b8faa947f2804091438d88120e3251bc15f02ce05546d749bd893a126c39689bc94672e745ca875f1731031e06386850b4d28be2df8578945710641804a27823e07d243ec8ab10f91fe640d87f8944b07cc0f78373086528860098a10943b138c36949bd937a190244ec89d0d89285e010823c9423008411c4a0f803e030a3e8c86f0fa1282e5cb84d1172528262bb8a05937e210a443c887116a210a3d9c8b50f6528061a6843093fb1e7c3ec81d68f6b228c3da49f98f8622cc4124851915621424fac24f05c127ce3e188b30fa527be033804901191f6e40d87da93d712bc4f4c62d0c561b4a4f3c09d018d278e20c81d493c31104026849308ad27763a485a68e771b24366873a93b310244e9c7150715273622386d2902f22d440b49c986e610c2407c5b10af1127e24f849b101d271e03390328f47206c3d149c3820e01fa3ecc8950fb126fe45a885a900f201c1a149bd9116407c2bc49b1813626c24dcc15f0af126d604e89b180ce030a4d6c035014926ae3fb8848934712744c8499f81461e643cd88b3116a1f0c3c98129000e02024cec4852091266601a80808f1f05244bf80cd0f1d1f1e44a87c6932f0134047499380da121c2384991930a02924c4c2a30635261e4468860930b3f8c32047f790d61fda4c1c84b10c6132424d85768f1701043c5497f812a00f40ab80a292fb06740d0835092f309247e949758b7a133a446c86b111925ce029845892df12a42d249698e3216443a5467d8cfa12ba1a9c40b06a52596026849308b1257e1bc828892af0db419c47a58f4a22cc3c848a9915229b457f8ace92970d241a281ba907f20fc251493f8f96210a49dc041126b0294492c4c9123f1e8c40d884a8f2b228c3ca491792061dac478490f85be096c345490b8f4e23e645a888689bb027c04e84dc91db101421c48e58a4e16aa464c09d08022a12460c127070122be1a48345036122a65368a6a90f315640c58128909b0d3421c482783d210da407c0cd0251200e3c480a48f9722d4413478f82523f9c3cc478b814611343c4c7a3103620ba26ec40d05be0d3c0d8433f906a228c3d441cb90ca22cc42041c19172203a0c9c1cb11ca03d40c981c1067e13743c585c5037a256c2558029004a14f429184ef0f1e0af418a82eb004e00543878fef12261a04454874f0d5a1e2437883ed0e7a09041c98d1300f22304470835f134627f23c7c33f0052009425581930a4613bc0e080f509ba17242e28027002a1ae435d86510caa1e3c38786810e9e1e241a2834b04820a0a3c7c4dd0326070407a878b0f1d1f0612782df068a0a0a3dec40d05bd1e2e2e485c5095a009c00a837106321ce435c86bb0ca2195412082830696093c12984330d261cbc827450581e6249a26ec09f013605cc37343f7845a0f820e5c0f512b6240c07a81c10326072c1b3836106b6137447083f7063210dc1e8880312ad137647081eb1181072e0c985050f96064c26e852701ea07044ad809f01361e2c401817312be072c38785950e9e26ac489478b832613740e080f50f161e3e4ad82bc8f17171423b801d0e1e1d3c489834506960d3434084710a361b2c45486bd051114160c984dd0a4e230226ec4dd037a14143734789895a00a401386f50f79141626e81bd013e026c0b944dd88ee0cfc07a895b0a92064c04f809b123e03d419f81c112b611dc2a48377032612ac26e831903d610e420284030b56200c4b4897f121e252a26ec477003a00a4237833f01ea256c2a4801508aa064c26e8a5b12be295c36d878914ca1c0422f88af0f16215426f809f013a1e3428289890afe07840d94789813e026c1298a7511da298226ec477067e03d40e0895b0a92064c3b08789114a1e3c43c884d09ba25fc4cf81e11005137623b801d005211bc04e870f12fa3fbc26e8985129626443e089970e66117c12586f10c16173c4c9484d909a11dc00e802908de23244b2896912fe1e3426e845f12e51e263c4870f0e021b5436c86db0e66194455047898f122aca464c015005211dc22a809f013623245598a1315ce23b622588dd9d3a054c6fd48c9909a11dc00e802908de137447488ed11f2117c3c647c1802a00a423b84550ca219543e089130b8a200a3e0c6630d5a1aac30187c113c227744e485cf049618223e0c2ef11a9180e7c08f7d08f23dda26ec68120690cfe07a81c112b6064c2568029003a1bcc299852f0a3a11bc30181bd0b920cfc00a802908ae240c47288ed118223d41b380f10db21c0445288af0f1e1e2c42687c1022613fc26e850908fa11ec7d248a98e1e25d44894603832614bc37980f50c06172c454895b1206242c3b088e107ee1b9a301c1930a3a0074014852f08de14cc37980f50382256c256857f0b860cfc301870f122e3fbc39b8393120623d447688c91182237436c80f107f20d9c38088a50f1e203c426899906fd180e07a81c1032614744ad84ab0b56180c4928319057b238415e8902924b240c4858761131a238235fc2530c290cfe32887330d761acc387830f12461a4a0e0c8ff032603d4256809d005200740e086bf0a621bcc297851d08de249419f48d988022362492c70f080a1cdc39988d91a9a) (ReplayFast.packedGroup 6 0x19c5674aaf881a2aba894c04b00ce3fe283ac5b320e9449e2b184aea24b1e4c3cd8a84a24705f40645121844e00c288fc345036944760c085590251430e0ab90c3149d446e28a8350a23301bc038835094d706a45355117a1b212ba546c249151a25e288ac55702fe04a44f9c9f303a11f1e2ab817f0f8e04a2889c021047d444617287e704e5443e4f4900ea21b110c80c510ba20607443ec87aaa213012c045510780ee0d42881c4c12205127e0bf849f0175441606680e4a207061405d510188120e2a286c50d09dd43fe05d8fed014543f6312900f813e403a87dc5f5211943e602c807ea1ef437405150f58b6215d2879c049015d43c6159804f015943be15680b2a1db1e2456f50eb8f6e1e7a874c2910149439e86d8ac8a1cb13040c580bea1c7087c01850e1834626d286fc11d159d43763c4844ea1b71e9c3cd80a4a1b318a486bc6270da5435637c833ca1a7066c09e486f819a053443750d188c60b04302868ca19f110425750cd94ea1a32865c02b047943262fa8a52a17f0a4413590bf10090cfe231833f1591431e148826b135a29944cc487b8ac21b4a435c5cf04921824371887b10d6179a862c40713a5430e53280a2a11b1894153908ca1830a4480690bf94ca26b285ec16309ee1e2a85dc4412173115c22a84af0bd617c4272855d0da542de1bc8282a16b13dc07250b39fda2b2281bc04d206d42c6249808aa15f121c2fa8ac4a15b013408e9036a15313dc22648bf854e22fa853c2ad207942960be841303e9428e3cc80a8a1430d8c84d509f80a617d422d509d9542114a405c5e710ee202a84dc8010fb94266061806f06a1425e312908d8d5a196a57bc4c315ed422e2f0865aa11310f402f847b0f0a20bc226507b823a022283cc62920ef189c550c4fb09fa1b4a45fc04b0d5a09f418f8aa1064a0b4c7f488bea0eb15442bb4fe982363fa2839c82f20df1e8c051506d8a2a0412835c20d089d41a6246808ca0c320cc3cd80a2a0831bcc39b4f139e2640a281fc04f054a02b257fc04515fd40ee27380d6a06f121c036808aa06b121455e5029819a0544094438d8e3e0e3207fc0fb01fe00c2801cfeb01751f1e3e387ab01753ff634a826106453fce37b84fe9fab1c9c35286448c6b18d42bd4f1393f22b7a788c01f01153c3e41285570fbd3c2622a8ec98dee17ea749c49308a939c6021821b01d2373e2f08db189e2116a695c7270d4a190268dc51108d93456559844e992704740484c918026030a583c8590aed2c0e54e808895ff18fc8238ade95f701440574af780b2404257ac87310f52bc62e285a495df07f40184aed82c6029a575c64115cf12842bc4ae38bde17dc3694adf89ee114256dc6eb0baa17ea56ac11511392b46026806d090e0232095c557019a04aa567c04b04fa0222554c42715512a1601a80a295030b648194a2780b202ea45fcaa9011122f614c89ac91730b644f348b780b202f245ac073019122ce38d840b071522ae1638ac89147062c43788a1800e02ea44fc61d058e19da44ec27905020d4244cc073018522562178a269123019c814478b812a1e2a3c7c0990f1d21e62588a8490eb12c4540486f813221e2411c09b206d113621e844c88a310f4228444f887a113a232c43f08c904ae04c812a88c710fc2314129813204a205fc097017d02e604b80b88177025c05d4461887e1182051c0950145029e04a80a681530254054478390461e0a403c8ab100d206e45588748f0b206c3c24819903620623e4c81b0f911eee40d87ba8f5f206c3d74809916a2022008c8b500211f8645a87e090ab21bc42a41fb913207ea43bc89910ed21ce45b889c90d722dc4394811916e20423f6c8b90fd9219643588be907b225445e4835914620d23efc8b30fbd1e064598780907722cc448483991662192362c8a10d89202e44f86c4894720f425148099076128a3efc83909450d0e40583428fbb20241a141fb8fba07ea3c1c7df03f500463c180108f0b1e1400847818f020042565c169015d2b2625e80971fe52b16026845692cb11044b249a78b92269a4b9c44112e504fe04f813e8277027c09d4141813e05020a1c09f028511d6221847488db110c23640c9813a032209ec09f027913be22284ee8167026c05940ad813602b255fc6e51fa911ce221847288df110c23745df888e177a229c44108a5116e220845a88b3110422c44578882115a061c09d018502be04d80ae957b11048204869912a21a255bc48d01152ace3e58792955f0b441a8489790d6225a556c7410ced2aa62178a9c954b025c3c987a700fe02ec083817d03dd2a760348a9c9543109c16b8322950b02545424a9d80d60d4254cc61d0ced2a3683082709513411c31f4a85806a2a123cbc81b0f2d2a1654088430f36028a540c47d099529e67cb85b51f2929c62da84cc81270a7c77940918122004c0494a6d8e5a15e2402c05f1331090e1a186c52006201211dc243003208ea062c09d00e20b6c0624a6b834e0d4250dc73d17351f0e3e188b30fa60752406c343104620323e2c8b50f89216e50d885a88ab110422a4a0f813a157c0d58a0e94cf299c6e0814b1b61299e0ae81531cd929963c9879b916a1e6a530c22b0509297620f87271735296e2e18b9494af170c2694a538882014c22b4a4f821a01fa24cc0450936126427b857b089a)) (q (ReplayFast.packedGroup 6 0x52c0944e9380923a4a960c15f0b66154453652bf807611fc2265223938e45bc91152bd8082113295dc48308a545b62a888391fd616cc881818500ae45b295cc8311fd6019490a80bb0a02490295bc48909a94ad602f8462a5670a6405249a38532268a958c44d255f217c2ba52ad905a223431e52ab89061152954c48b09a941be2bc906f10c54a9e06a84eea54b068c44c499d88862672951c0732093110c82452a188524a7e13d8324a47748ec053510780ea441a94ec34f05114a6e4518798a53322c438052979f8e11e47de445b80a2116a94ac059096e46c68d8807ea527017c23d807ea52312ec230528f958209c2946c47721ed249649280a2a5171aa42675289888612ba943c5cf04854a160a487b0a50701cc237528188fe365a93fc373086949f623f84c8a227004c889428b86e60a2c21a51018282440409e527b805608fa93cc39716f949de2809275897a4852939c0df165549c625b84c8a4df062c513526d96522cac2258b30a4d7166420887509c5738ac72885e51cd10d9e1b380ef100d32565718c94992f2e0c5cb839517193256029845a875f0ebc1d983a3198d303e64a839918160e546074399992a0e641cf8c96993f0a8464f5269854e473a64ecf6b05423d0a64acc0d192a0eac64e4c9f85363bfa64dd269194e326c1ca8c9ea4d349a464e83a1192d49a61cd83ad19293bce14b82931de5499e01d8d1524cb11fc01d807ea4c701040525261896e02f2451cfe71fd6130445150f7808243da92fc0fd006149763068474a4b71bec19d525981f600c292bcdd90bca384a1fec3fd05c9495625b80bea4a712dc2655251927e132a927c4cb008a47e2401c04110061132926c4b10995492e03280591acd492601c8cdb80b20202636c3010fe62b22621ccdb1886049c6364105802e004c08244678a36119c2a652478c3a12d43ef52458d4e1332801c05920061e62921c17d0a02163a920c17d0b4948fe024808aa47b058c8fe923ba04215da91cd1ff08f248de42192358f9642a2919c1ab018545462db8559030245443cc523180da11ba917c55109662022916c51f08dd1fb616687ed0fcd48ae0328462a45310341705137828e44da913c04123654896045808d049e401a911c08b011a093c08c52218092453290fc7410b19487615480b2a437005c0574985930a02a290cc42d0641485e0d2819f113948560328460a42701342439166a42304ac07483a10af5483e396857aa053155c814520d90be15ea905c7c910c548260d281f4a40f1134902c85f0aed480e0cb80c2a403247c26651ff88f246728fec03d02c6028a8fdc05f08c147e649f844ca3ef054c3d8c041014518d631a8450893f04340a380cd01ca1ec47f58fe7093d47d6246808f0a5a11ba8f9c1cf047147c634191ef84b6184a8f6c07b152916563878595209d47ae2af813e822703bc0e38112a3d31c4438984aea3cf004c0108240a3cb0b748f1c1a113cd478623c84c8a3bf07a41e78434a3bb01cc81951db80da11bc293808aa3b31c9c77651d78d021d4233ec67d0e9947561ee8956a3a71a9c43a51d1896e132c8d280bca39f189432e51cd8e1e1d3a407c551101d472e01f91c9853e02928e3c00101454716356868ca38716bc2635195a32a21d28e0c15d232646728dfc5bb0d3a131a8dec4ef21ad208e027882290fb21f442886090d86141a4b7c96f0b4610443a64af595ea25e23ffc7030ffd46ee0d181f4a37312a432d4a4f806e293a8dbd1b5123e46728dac0352367057405151b1a336132208bc11f022e0d428d7d0030f21128e25191ada03e15d286bc6610cb61c4486b50d38abe434a8d5c739047546a60d180c2a34f16f40bf84b7234213228d2c7af1095468e3ef8840a34321047f58a26a33f05fc05d519d8b7a13228cdc797109546664278506a32f017c861c0352185465641a8844a19b189435682d9018a433432d5193923e028a8c8ca050af9463e5408071230d3f8e7f180a4a31b247c052518b8aae20228c4c1a31171461e45c82d912fa10bc13d831a8fe73fac3f951858982061405f49eb888627aa8c1c6250d1d085e227882d105e1f943cb821700120202806c47b00764032891c2c122454606391865ea2ff098418f41ad835a030a806d00d0bca34528bec00700f945ee2ea86d2a2f315742ad9142a2ef011c2f28450a2eb019425e80baa2e714542375171839e151a8b7c9b1081a271a8b6c58b0a0211ba8b5c2c7017d27660a089d9027945a6246916780da11c4448846ea2cb01b4221848d209140462619010a2c713dc854885f20e9458639385bf0af9457e1a782e0a2bb20e442c515b905620bc3db879722b345640725153808a017c23d9152a2b3001c03f511d819a44728abc71b08161d328aac059008a454e5278ab32153011485451519072162a8a7c1ab136145361569024a297184c2365149830a16cc88551478ac615848a151458c562a828a1c5eb0be21b4a8a0d01f094544fe83a9103227b1ebc431513b8cea44e644b87ac893f016424f5137806e016452787930f221f147f5849ea26b095c2ed8202a00318748005127820e023a090c04d08822b1422a85eb20f2449c5504119824204641a851338f3625fa85dd079217544c637885faa25f12fc3ef4aaf81862abc81950dda1ba02a2896c7bb10c544ae203838a959f) (q (ReplayFast.packedGroup 6 0xb4444c844324fe019c8b393e708ea17f492c541ba0923642a0cc15d20e9505e25d91faa6db4f2c9b654159a6244746c554138ab21f7aa08c4771b1a11ec9518fb2a81f09ec9f74ea58aae1544752540d8af215f424d844b0991502e23c84caa81313c491d5407803e030aa02c27f0111500e23b9314a8030e44203903290f7158c43d52dd8b6e4b729ffc44d27fb24fc26753fb8952197a9fcc47720914fde42192dea7eb480405153f38a1e1b4a9f8c1a313cd4fbe198823aa7db0f8c9f5c16b07214fa636386cd0bfd42661c883e092fb25f484c53e782020d429f2c3e3025e0faa9f1c83b10812ab625f8aaca4b3019c04e889d010a49629f0c42f06494f7e2148324a7bb1d045e953db808211e49e5924ca5ab113c49f938a8ccf1274333511585424b52844c03b21111f1e0a587c6912301244484f13808a3c4a736c14b2229031e04e80c6875f244c7364399875e0e628ffc4b123fd499e23f9266a3eb01b48fa51db891a476a44fc69b113d485625e9214893f00dc24f40938542024a8efc36923bd42f621e90bc95bf011456f4ed788063b5a975c04b25d548ae25e922a92630d6c498450d8ab61432095c15102552a26544844ea6af0f449ab53d980a2115292dc36d24b5475637a91d4a7af1bac39a53d597ae2e743b68bd8a7a74f2c26553d1885a0c929e7c33904754f36036848b1ff14f2e49f844ea793171c80b53c7883e0c029e2c40105cd4f0e1b48438a78315442c5466f8cde1632333c5510b5e199c33792df277f072c2c653bd8b62487a9ddc74f0d1d246e48d868aa6ab012c9aa53b98baa3f62876c04121da47f29dbc5bb09991e2e21e878aa76b13dc8bb53b38b7a15da9d8c05101594ebe08680e2a75b121c56253ab89222b12932c05f24c94ea691b919ca74f12c423e92b4a2c7056c8b14ad5a74e022c56a808ca74f01ac0348fe9113a02429d2c19b0abe05ac09e53a3856a40929d0c55124794e7e43187a323f94e7635884d69ff3012c7fc539b8d5e4d929ccc9b52452271a9cbc2c720594e5608c808ea7274c8448f932e8b9b019c2e65391857240f29c7c94d10254e3623c901c954b0164552538b896616bc264536d89664db29c4c05922054e1e2a88578939b11144e65027a04a122403991dd204e226426b847104aa1034185868305c144760a3911ca2b30acc32f4983893613223ddc5bd08fe00ec27b810d02b6260c3cb87bb22b144160a39104a70b120c26b5383891e2af29c0c9bf11f215dc250863ea6ff01cc4ce537d896a1a64265517f858245fa9bdc6af09ad12e621f855109721f7a9bcc68d0d2210443168fdea6ef17842295375a082196285dd0bb08a94dce260916ca6e301342438454a34312dc8d0919ca6df209441788291fd61e5c42280bd01020bd4265438d82720e329b6c5b70991485623d9214a5fb061426085b30aa24bf29b5c17b027d4da62888544a6cf12dc8ce53658b92136a897c551225d4d8e357849109ad49fe0338a80a21706148854ed783be49fa1e4c3c921892bbe221807715dd39b63a88353080a0f9a343c687095d299e736818b1dad28de51b8a669257160c49553618df6255a9afc211065d4d7603c8286921f12b404e890f05c54d6e2e484d8a6b3091c138535786d20cde37a8336a6ab09f411e5353881e1d429a8c40707214d3e203868ea007400c54240b9829602e2982c4c3260943968d290e4a39301048e4878922ed4d3620791cca24b00d402c9125010149a63569268a6970dac37c822d06754d262018434a68f0dbc19c534586de1bbc19b50d1897a43429a1c4ad054e19723f7c8070fde0b329a0c6fb15754cfe3ca807ca67b23cc4788030947f0dcc0f28a3ea677122426d47f586021fd405452fda5fa162a99cc7af10d94cde1bb8350a66b0f4c21b5333899a26ac180477d88361cac3be5331832e26c2997c15d014d4cb6025833104fe08e2995c04925d94ca617f835d06014c9e1478a2aa1d300fc87453258b764b9202dc05b00f94c8e28a860f06a11fce57b82c70fe549be260926e8fe71fcc17f531b809e4c6a990c5bd09994c7e02782af20494c762538692a6370abc056531982b63fda97ac05f08fa4bd298bc073113211bc0be85010b154c562e484d4a627171c26a52f5a5ea21d2988c36d06694b8e039884925c6225c2508672a60b4c1405e530f8a0211d2986ca050af14c2e16c91dca347468c263530980c2060c05d51afa35e01fa983c37b211d285e0098a16a60b1eb444b8676a60700842fe8470a603122c97fc06d08e14bf643687af01754bee08385ad03e94be61958b84a5ef12dc02c84cb25eb466c04052f3809240923eac16f055202b205cc17f03aa1f543e987c51fd602fc05c849b000e04a2978c0d1032a04f2977c36b06694bb60b780aca5d709dc0fe8238a5d309f419252e78be617b436952e5a40247f2971c8491082225c41c858d0b1205f428080c908ea0b043028678a5c3077444c52df8b5e4b7625984cca5b710b435c52d9896a12cc7d452d7809a116296ac72d0c3a26128dfc4b5215224fc8df52d387f22032968c2490b9e182a967c3d50e794b36039860d08e14b2e25a869909994ae625e92b890171874311880aa1a301947f5883121a202f2964c23d047607fc19986d2a58f0ad405952c58b861352954c4950092476c95452c38aae) (ReplayFast.packedGroup 6 0x270e02089c3023a024413092ed23ba0b048168f2b053240ac95952ed84c2019c0208fbd05324acc3d087f705fe0b04819524d88c6200c0208f6b25661e6c421924d28364bb233ac4b50ce94bb69268803257b11e423f8d86a49b3b1423180411ed64acc3cd884325ba4934932d1651ec94936401923588f23d5a402c87927b649344028845257a1e5491a4a8d896a4632402c825105e20c43cb93a7100a49941b1820d1519200e4018f38a46b0374932480388c63dac353804125661e6c42184cf0532200c265856d1345482e1b48350a2cf12cc7e74fc185223bfa789c5571e253c1e02792ec9dcb01cc23891dd04b63b924e1c04b0b9922464e18aca90d712fc8b344639ebe22446f3886b08c53a36998920b205119d630e867490d711fc23b886b112701246af486b8b9a357a281c9870c89118e4488de71126118c2818fc11d1a004c02789c323523c1c25985af10d61a6491b84c690d73a3c785886b20393c1e21e8f071f0e3a2480e924710493a367e0850308c648d42598acb087a5154a238e8ca46b3f0428184631e7a1a6425a9237098e16b479b81a3254a46a49f8807105c2103c2d48501246a20cca0b8f7c9f83516c281c5031f113a06854886b90be4cc2281c463288a21ac4e18463002646a42818fca9387004c901486b88c62b2c43594450a0712cc2658841107216bc28180731385140e2a88e811eb2026428149c391324774772817d04b64c3c9e0486b88c600ec7b3944503464a942e291a927e23f0402b807105c2132c200884503ea1e544e14463a8ea118c00980c302fa065ca3b446390d651d423186a3159616bc8e188431cee26fc99844638d4651e403980570cc6118c79954799596030c0be947793f239daa3ac86b28b71a9c91b85d088c700ec25888751086210442287cb10621e5495f8463089d21ae4358f3aa663155c27b81510aed21ae354886a953348dc9c5486b8cc621ac9988a991f954cc69528f5890d700ec97a887504d621aa6b6c887098d224e4488de71126354c4488de711263e246b690e100922b2c2e6848d2661515e21d8bcaa663515ca23843d28aa3e0c746d1c328b621026b6cd6d1ad6479403390e1023a01244d885cd0112067424694571d1a16bc99888430d46131a998c7cb203a31cc7784e8d936205f499890e113f23a226b6cd6d13624cc40be89f91d194bb615792ec91273dac4498d5ea7c70a5c39686449127224c3538a99a46e470a449c9b102fa012456590e113f23aaa429c5591012224a405d3e3153117462dd84ce88c700ec04091fb08c6499407888528a0712cc01d843d09964bd4421884104d61f2c404883110d64afc22785d123f61b8c281880aa8e7188440551c38966470aa38c04b02365012a37c8870c8951b62008432a8d7100417054698c3a12ec3ef54678c3a12ec404515b8076043485484f702b6456a82dd0a920b642d23bfc6a50b7e1dfaa32d2512039518e38e838ea8c3183c23a486b80be12c401d8843108221143e588310f2a4afc22792b510d6020275ec2971d791dfe20f87270efd491e04c9246a8a701cc28884749faf18743204aeb8e5a35ca3c0c2970e5a057c57540d981b21e02400c801115921c67eb8fd3215621c2448c8911ebd491e2ab924691232244a298f6aa2bf0d348af545f905a2234322545d8da217e275dc5e51d75514ea298ec4a8b7459c73b545981a200c2a2bc4b109663deaa29d4531e71515630e8f3ca8a71a9c2de804528a313dc9ff4fc1896a12c47e053c78d524f1aa27c34b036931ce13f827706a10bbe17c82ef18e5513607b835094570a5c515512784c2449a49fc93f2039512e30e8a88a89312346ec54478d323e2aa22c6a11fa1510e0158238a8830b7445a50b5829600ec08680cd2169291e14b8a46a80f06aca038142a87b155ca1e541b80e611fc23b941b1b2e351c6b586a725b950fe0eb885b0af9206640c888ea87b052c2bb543b85ba06bc0645439883e16e40ea4b078aa216cc0ad84f7160d50de04c85572642491c420541381a2050aa08c73f0ced4cce0b682b8a4532234321458b830215642c5522382b613dc83a51678132504a772c89924524772448c89108ee3b947058dd91f8f3ecc23d8d8c9dcb11dc23f84791b0e380c6ecc0670092488a448c47700e611bc2388dd91dca382c4488205050a112421d8fc71f0236342f2826b16a93b9623b847f1abe01cc238846f1122379a6ecd33322ce11dc03991dd1132103423781011c163c8c6ec804f282202b4772943582da06d28b3c47728623766039847108de459c448804b1bb150c623f8d5ea6670a3423b807311324774160943528623b9423f8d971a8e506c6b98d6b096616dc20c86a726653b960be8f9528223f0c7728fc71f0250ce0af85b32582216c4f15431a86211fca198d20a86350c4705543580e611c423791671122012c15d5433855e3542a18c2af1e45448611b9120a85f08ec39c8324a197005c865459d8b3a11d2a16d021015106b603781aca85710b41f5542989521972a13c34f00e22abaa12c073113206745575423832e04fa902c4f7240a42a2a10d27f1f7e507e246811d0109507616a81a1019102160428090a4b3155c2a88d3293f342a44fc9028a31b01042fed18d099502168ee82d51132019c14085fd010a11c423781011fb917f614091dd05aa))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc4e382d105aa021491a5485801a0862042c11901090f060a1813d07820f1c19254738d9218ba64fd2010149024e0498c9ea83f51cca0f9235a46a3d7aa39c477033a4e747b5545b966a2c9c3b28b3a9e8b01645274c9f993e3d12961c27b04ea0d42450c17f11424b0aa25c29b1e854bee854882b203e1edc27b89f9019a4cc40be92fb01c950c62da8ee6a85b170476254218d3a3e6aa07c06d091611ba8f0c4b123c150362e49016a7fb0c749cdc347273513ce37184f328e54e6e1a282e8a1af0aac330873121ad4da60208167285a4a3a974c5bb0e565032947c72b101d4a062e29368a43f12d473351bd8e5615f28c7d1b9237946360bf92c2839b4ff422741c3838607348d7517fa4a61a5466d917f116d3fee02c8cdb096e494c05e82611ff5461e1608261063944ce26185590316487a7e9c18522e924ae915927522ea2b241258fd3103a24aa88ac4050d1d3f5e16a8118955f0b4c5574d0b9eca45947ab4ca3892a4b12557c2d706a12a369b3891f244d19ae564866b245526b622385d9095d2696052879b10861e647f584b714ca289c0e392709313178450b4975a266210a0dfc4b710862104422879b1fd61e545428a27037e43e2435c729083a0eea429c6a312e918d639f8a330ec21d9c5e245138aca12ba0cec513033a11dc9cd86351ed920ee6af880588f63d5a31ac635033a128c359cf2d1ec915ae34b8804833b144ca3e819c835b10bc4be419d9eda214c359863500821a5c0ce93f113ce065c0d682a3222a010430e843d10d506b631a86b310a606744f381a1206601c4020944b0bc2262450b419d8082512c2f086970c6a144c21e82d5035a1d440ce82a3222a15aa0cec2c10d2e26940618197033a1ca441d49a5942e479c187830d039e328c65c87611969067630e8197033a0304435940f155d06b616a82d1035a262613d897c8ad73e5c25f856a90d73e5c4358e9490771a5c30e8fd7130a221441d8aad029a3aaa429cf6d0d660a8431a88532066279c03881a11e8625f413d898890a70a84146863505a20b547a1897d281e178439389ac901712242384805897e214c55646b3a8363db4020947f2895144e7af86350c621124351880508ee11e4a18806721c249fca0f9129284250743598fb70876144c6854805900a1a8c31a880b05b247749f889a5231a12c47db480b90161a8c31a89a51e5a3f32405c6a31519201631a829f100a04745678efc900b0a7c1468635101620146b1918f1a952016405829f051a1a8c31a82eb0c6211244029281092e2e8c35980c5230e3bda940d1dd05b23db2405c6310cc61acc150828d0d4618d42248ba3092e2264039880b1e8606749508aaea3771ca47eb50478546503a7f1c365251d3cb68d485c527e201c416a811712fa10bc8dd456b8e4e010404a843d0c3a1a5c7eb8985110a22243ef88290ad611324d6c041089e411ca4141ada352068c2e393f1035a004c0108071142e0b5411f835106120db40fa4989885a26224d2c4b32319202e14f92a523ba3be47808efb05821d04405478995da1e2456f49918336269231ad0bd08ee2644a2286350b92136c3578695250201044d68d991e4b187479549ada50226b43d0888d0e4e18d485e84770b92136c35792812909264631a90bd08ee172426d86af0d2a4a0439389910c3a3c947f1864493231c9c4c84f258bca3cb2715c4c10fbd128e25f84a28c6b18d47af4bcb839e08fa31ad0bd08fe18d423b948e96db0a8c18e46358c6a3d7a538c73d179918d694090bd08ee18c4224847908fe10ec31a85131b0e04743518b6d01220c545e54635a502010431a80a50f36210c3d0888d096e42f423f8a710bca1a8c6a8c7270c8929c66a891650d4629c479246358c6211249408e2b0d4618d2685c7410ea2342a940c29f217a18c4974949328b61abc77e8c9d1abe09f4940545ba92611dc7af84791dfa357ca2d8f56a92711dc23f939b1ebd4ba615092e91e85524637c8956a1bf01b486f548fa88a357a974d0bd25d211dc71d8f6d0986128c9628f64a5d310b414f828d0c621acc77e92e91abe42f423f8f5ea91b407c2bd512f80da11ca251c7270c3a025421e85b10aa244bc25188852917112ca414f0f9e1e42a2a44d1070a3211d2a43c5bb1d0152167eb8f6ca907187434b863ca35f01648d754818aa215d2a3fc5e51df951f6357935aa8f716b49385479894215d2a3ac72917a1517e2f2945f2039264602089909faf1a5c7eb544b8d2e512a532c9ad14ca43e2940c42d2501516e0368ff8a8ab3f9c81445138bca144c790c4791e41511613e8c92a8370a7c77e4fe380823f8aa0bd107264711bc9918470a7b7441c82453878c3a1a64320463f8c3a1a6431f530f90f6050a8fcd1f909954bb61a382e8a5030a8c192511582ce4452405d37d096a1a6440546358082058c27b8aff0c6a2bb2928c15d145d18d6250879f203e1e744148634945f1c9c51750a38d3212d4928486b829a21ac851524d8b664e1a907c4f70aa2483a815c3ff0786274a795c1630e4e261206cc0d900fd270e15d8b6c9007107c0eb45138bca3c8a231c4631ebd0416289810488c73ce423186a71ed5118e231880308f211fc23b8041249a270c795902b25661e6c421847700e6412496f8d90a05711dc23c89c325013cae231880308fe11dc23c924d1b0e) (ReplayFast.packedGroup 6 0x402aaaac04d090e01b404755539ae655461358efcaa4751fc7c641478302051aa8fc73f2a4552663b0951e9e5f0a447975447837a526295ec6a7288d3f1e95e8fc6a5430a8c950489f8986227a0ffc5ed03fd553e1ba8704933f02644cf52e3897e4b8a97ec717095d471e135803521d21f8c3ce8009267d45b68b692fd0f32471aa80c4b12a0222aaaa6c067240524ae7f588311255552e2c18f96867f1a3c34582c10c0a0cfaaa4c5c709b1447626080971fd61f7c005910293e703148f2897c828f44742db8147021a27ca33ac6990ce951a621f9468a5471224951554781625332450c843114221029c0d3212702210aaa2c03904d6020249cc44f10be15e20ffc1ff0c1a5392084c3fb06c6091c0848938a49309ac92455438996466c87c5541890a4322866ca8100e64332835c03b0f2a20a48358cdaa36312c423e91b08bf71b442fd490ba002242c455553f92360b7aa9ec68b1236292aa9dc51d250554e627884529e4b0a7c34b8f24a2d7130c8b5553789221352a9ac683206144c63289130a163013485852fb808a4bea788c0171e213f0614c8fc0a047058c8118aecaa673a147ba818b1c7954c6342952f881e1d32a96c017003e0232a95c02100320232a94d4e105c1549e68b8ce72a4b345ca925523aa4e339c68b9522aa4f1d743b2875719d954963b88d189a2f1ddc3b08d16aa471d743aa8ce89a2f1db468b55218eb2337aa8fc7550ebe3382839c04120e611428a4c15b22915476032913eaa37123c98a5519831640a47f29174aa2f50640ae913f10c60004a8ac7a323650bde0ab8a3d12fd02fe0c285af0aa215dc42c8863203e3fac3ed8847017e075417b92deaa27148481b55118a36151aa87c5e108b5483e0b2920e81b300dc06c550d8c1a3b22a85c04d158a115437b95098bae17eaa83c5d5154154161638300a1731104009801d2171540e2af809f251154063508feb10824c82450c7c51fd62282090c09f024153fe020843d012a155c3ef8799134953f60098077205e115aa7dc65309ad53e60b68a0ea9ef187434d8a46a6371abc98d54f58356169a3c0c5bd0d4e4c8442189bf11f21e02a79c299265e1e843cf888d203e34ac2509250a9e34eb47649370a9df122426b54ed8d56136298dc5c309b14a6635084b509993c0e0b6931a8bb7019c064425784ae176c30a4ae782fe45d2321c0a70f421e7c446901f15ce190a629c0ef25a64a6257ac5cf15e930b6616829505223c32616cf6f05363c0a607cc6318be1d7c6294399981e0e646168c25072e309a616c3a9073a30b2a75d4eb29da337c3b28d049e5f0a6c79754ed8ec61dec67754eb8eee1dd43ae8ce281f303dc07c80c2a9d31d545cd54e78c6a2f22a72c6270bbd48b629a922ca07703ec096903aa9c716ec94554e1a066103406154df82b653760b18dc6934b054c05141c3806a11f40e1828d134946de23e84b1236d200e2df880281fb13ac07e80d6a9b72d5c5a882f7169946568ca93a6a9b310141ff8720a9af01cc23854d58f8a04a2a69c16f21e1534625b88b6a99f05bc96354cd810a118aa65cb8b17020e845e354c982d243ca9d0c5af274150262de85572811531e03993f8a753126c99052078b7a01149d484f70936481a91cc4b12471531602493a2a9872f3c36e8b82961b04345864a4f88fa293a5becb7d17120e845cd54c19fda1ec28bfc4792179070e25b803508fa06fc8bf84c903862a12a5fc2a902e952f64df84b7012e16f40a58557264220243198578a97712dc0bf8a271fd621043d389bf00b2025c2de814b0aae1f1c9908579001e18cc40452f98e5a4be28bfc035096e1e643ce879b1fd61e54421917ea97311fc85e54b78e5a2f1a8e2c2d90c4a4712492c03d1249501e2af9406987730ec1d08c2ca96b2e2c5c08395172952ce15a80aca96303343e354af8b6e3e9a98bc15f262d52b606a8ae28bb3176430954ab882222d2923d247108152a630386c4907b20f442354a7855240f243ac47d00be528443a54a589e24f62286c0d50a19528e2de92e4a93f1c8c2be5499a9323d7c762847d00be293c3ca8845293d528642294978f2a293a40cc181223a1564a4b415982b20cac14e87291031527e2e0869d099d52762e0869d0999526e23e8fa4a32f11ec8cb5499810a357aa41c557029628baa25c727290521ae154816d0165206643588190c894f7e1b28270a62f1cb42be527f8dea0cf291ac04d092617328b7c477262d2b56026849315a918be2eb862f0d8e17ea436c7c910d9021604289c700ce0b4416a8f1b809a124c78d4085810a3d3a7ebc29f1bcd3c6e08c808a98b737ec14f8f1a9853316c603820f18513c8e4e7820f13bd32ae64c8c6f041e32aa790cf3f05363bd2567c2ab27bd18fe443863e860f3c847914085810a0c1c77e8acf138e45bc91a4307860e49fc7b64307810a0124033830708ee023413c808b1fae271a183c08528964bcc4e38307092a27baa25d44b21463d7aa25d44b1ed5428e851901ca92f1f14433858ca92b12842c654938b7a16bc6e24085810a379aa47c4b509663842a25c085283f48846f3541b8cba198431385fea76b512c77e496b8d9625aa042c085217948d61688118a253050c09e816b0715021623b941f010a4e748948ec5246a506c7b5523582ae0104054879d10523bf49da8f6a810b)) (q (ReplayFast.packedGroup 6 0xc24b0c96112c600c236dcc470db63152595cb2b0db62cda625cc4b17f623a64748c54989731a462b875f18c9310e59c8b3b0eaa2cda61fc2ed163930c631d8faa985f0bb45324bfb8ed61d646334b3f98ca2fec6048c512b1a3132035c06b167e079421b4c178b6616bc7674c13830a55fa59fc36d06721bbc39c8b3f00d610dc0f58bbd966e2cbc3b58b38967f01ac59f8bab83d610da5a4c63105712cfe9b087390b0f05145d595908b0b32142b98c8c8b03161c2c28b490b022cfa526ca4d1f2d16162c185851779303e20181b484b3100412c920a92e71d7c63448e98eaa316213ac07728c1021e62087690eaa318a035c08704ea4d841b6931106721b2c3638c9500d505c66238c4b0ed63132035c06b08ee3d3c85e8de6810f021c0f288e902e1021e04388e990464c42043cc0f02f60db4607806b0246021c9b083390df21bbc98888e92b2a25cc76b8c1292e70814175830912e5303e1b683390df21bbc3638739262223a4aca81eb084e077c0f292c323d61d3c6098317181d304e09d90cb26212b060fe823c91d305142358275a07e4c42035c06b26c2424446288e904ea15bc478427580d64244462809f013609d2035c36d00d60ce2532c2471fc525ce58e8b2b16422cdc12393df06ca1b6c56049579f2a0b467c68d7308fe55da035c06b0dea1be41684459a76a37ea168c3172b2a4d841b6931114ca25cc81f846b05a230bc22c8f4e85a325cc168446b82ca058c6fa4459982e112c22c406b80d64c4222ccc1318620e9462642d1a4da3e3213ac1eb146d094692b8dfa80d7255c37c936106da25cc532903f00d607ac61f406b92ae1bd437786f906da5654532903f26c225cc36386cb2b36109c0ef92c300d6432c06b82a723d61d3c607827504a2058c6fd427582c6384a128c19d04a237d2035c36d26c256544ab86f50dde1be4acd81df084e482c96184db14ca40fc4b986c7020e04ec0358ff905a209d418482d30cc2303cad6845902c6318222cd0bd188509d67fc81fd09b60c7c118803104ea258cacf8a9285a3136c3a682d3063e08c4168406b86da56544ab86f90dea1bbc53293612b36077c09d842724164b0c26d86c9020e004c035825908d6285c15382d108b1566e532903f12e630fea6f959a94cb0794091827d1ff2285c152817a85a340fcad292c305a209d418f828d046625cc5328dbb1bea055461f44598d2256cc905827584ea2bbc18f949b04661162ad9d03f18863274961920b063e0b44119897314cb42f45328d7c988736ec7098e150d2e310a2c3cbc9176a161c5a055b19f321a8c7ca4c619a4211fc7054c458e561c9c7cc4c4198c231943ae8c68981f303c620876f0eae3162620cc650eea315a61fcc3f188a15b462055afab5e3b640a58e94ab5f057c0aa8e6eab3749b47a7549b9f8e566ca4d8f9eab5b3a740aa8f8c985f311461783a5182156ae577861288d7097430a846b0a8556a622095a78ca217e2ad2c4052415568e3af876b1a215686200825b2415343e1b6812299f325940914c5d8eaa323a619cd0f1a1a1d6467c4c1798ba30cc1d28c16ab3f15cc2b88a9e94cb2994aced0bd1ca1566e7e38d7c94cb00d45324bab8ae615c45d548718ce221c2accc3ff0715565e03880c285a301c416880c8ab2b0db41ff83390d8e0e2aac9d591165e15b4595559196722ec42b78bc6ab1f01c4064558d81e6249e1b2892684a31cb40b284f718990936128824ca94b11dca52558b809e02baac4d2b90f21561e08e849301212ade036811d156d56162a885af25f5470e2a885af09ee42a4412882b105212e480f88450aea18cc8e1523f823a01b4246923e837f00d40df55838d0a0b82ac0c62d095d5456a8a8862aaff488c0ad88630fb60742abec727101d55ee236846f0baa0974369902f0ac618b4944516d898245b2920c0971fd61f7c05d854f248155e67f69102a1b7010486d91028ccb199495a5577a17a37d2abac625018a0b648e28a7513ce1a3c7f78658867f019425e833e93fb46d40ae89fca97b12dc0bf87c70176003c3d38feb108252f2ab9c18522d54cde03380c501160234a7080f9266d55c625b882510523fac418884522ea49d42c184c8866f08a419b424d849a00c2a42c7170e9542e64ce8485217201dc2ec8d1aa5f713dc91e5217a90a03a280cc09d2031464624784d68437054497d42158b7a46448ce41059926485c649811d03ea2aa4213808b020a2272002c21b000a085282ac6c720a93aee36886cd0ac9177675d8eec8a2700bc10186d10d9a1774289556f830a386e0bf8eaa94cf299c70d556d841e3bf288bc44122f2445aab5c4b711424d9a830c03520c248aaab4c625219d559e0a293b0aacb1404ab1c4c102ba45b27f2c4911fe121be4378fe524dd24960b18924932317142af899090db40a443693c0aac3123c962555f8026115231fc63f259546c602f91b082330244046806b0231557616e80c8aab705f481450a1a1421822aacc5a50b521574a9850518dee13fc3689050866f0dac19b506386d60d426eec40303c606e268bc3f920c53326664839d076a0ecc61a4cc99a2e30941dc8cc89a2f0e941d18c2a998f0ed41d28cc6872f0e5c1d883a91991339ea8f8ce71a2e33aa049c0931bb9555e1a3834f024544be0368487009a40dc0468521277244ba805c03904d6) (ReplayFast.packedGroup 6 0x1a6c3f94dc5820e2da26e1c06d091a3fe26ded03d297e2bea6d9c6b1202e0b648ee95749b5f148423a4da5812e38aa6cecb1d166a0bf45934cf987e63ffc67c4d9b880a292a687c40d289933e637083ad065d321e1b786ef279e4d12642c55d0b4531fe1ee882098fb1bbc9a3433b8dde0dbc19d41038206497a63cd4851226197263ac72d270d318e25a869d276d3146278950e989f11ec95a4c49a6e61e62623c61d098620fa61fc173163530ce24a937a985f15442d7906e90331d0440c4c238b92123c26d449fa26e529424f4b3f80b22cfa610d51f2a4e33c260fc1e30185306e17089e6982f31f4521875b0eda1dcc6824c098b664f02603d5a318652ffe24494d697f3120ca6b4bc1837607b25ded4690f312eee63a8c79074231fa5dcc90d176b1d844824b9184fa561a5a3c16f15f52d161608b3f9fd649824a6cb85072a2e42443c8872489161e1fd80ef05c90db62f89116843f016493341c18b7616fc76e40838b36292a035c06b0382020c29085868107020c1b69085040a4d2c03581df037a07040e783cd079e0ef41e88393043e2ce459b8b25163a2cb458d8b1f0dae0d9407983f90e0230bc4528b2105ca56841248b32843f087c7f18b8e843f087c76b8b44843f049c1fc8b3f043e25345e34b3f9776253638581271182204c4a68b3f178a2f1c5a983650dae1c0259fc3f9043e2ee43b58bba9657305c76849479e620a646ef48e5964230fc58f481b888a110427f47cd966e2cbc3ba8b348dcf021464284388bcf15cc47686930d6914de32395088a0b1c844e644efa83610ea0e0c08326960702211c319128e10e2122c75516b907061b681eb038201ac1e683cf077a048c438853d059e09142af952d02810916277952d027507060e0806b079e073c59b41c180d60f3c1b681eb038215cc1e8824518121da4603424580d60f441e781cf03d614cc1b681c10ae6091404381eb080210e42938423210215fc59f424586ca01ac1e883cf039e07ac299836d080210e42b980870a4e108c840857f0ed23124627850517f1070603583cf0bce2ffc03583d1079e30841de8c1b0e16073c60f86d703d60e4c1b68537114a070412282eb08720fb41bf424583d601ac1e781cf183e0f4461086d706da091454a86c180f2048a122c3d1079e308412295a50eaa308a2f3c533039e01ac1e783bd07a20e4c58e8b3916562cdc5928537271e41922c2c75718cd160e45285368ae7100418884388a6f0d9438044e78eaa2dd2211c1eb0b3213bc091417188aa17fa065c16318c5020e06585390196496c102806b079a0f3c1de83d107260db404181230a6614840de81df02e1087e0798583043d05c65de8171178e2e445a38bbb0b06049c1fc80f3043f06443e787cd10a2204428386c1118105c62b88bbf16822dac5da8b8b178a1b6431d812707f203cc38583330702569440982451036201c2f383650b9e2d4c1298bc0810701ac1e783cd0196496c37d83d1023a14cc29b90910dce020c2738ac509fd020e041821f0096108c99e88c70ae22422065c58506da05c4091806b079e0f344388cf9019615cc1e8872711ca318c59c417182e201aa618d0670526372a065c06b019605c60f58586819715cc065806b079a0f3c1de83d108260db40838327024633e40e788711b9237f402284f702b603ac0b887b50b5a1f5c42e81d324464cc40be8e0f23d636f25b4c03d18a115ce1b68c4703d6048c03583d1079e0f342b9858501964b5c0b18b39166249b4618457396e62c7c2b98b68990b100c20085da98d311ec85e4c4780d6161e1e783d10b0d304e13e90908b0b01ac1e783d10a7a161a2b7c4b72a8515b62b785850ae215b4600456f990e32342b78c0892e31dac3ac8cbc8b0b161460144ab8956129401848e597622f342258ba689df100c2778ddc8bb33f0483344238096020c87140cb80d60f3c1e68c8510e2032c2ec842290e3012405645d986da01ac1e883bd079e0f344b895a5190a343c9fd813f08064f9c2d181b909df021421c4423819601ac1e883cf12e256942118b3916761d64597442380d625c46428d0f059d0cce5e38bc50eaa2f22065c06b07a20f34330853f06da0ef41e789712b4a321468785330b5a4fec31881070a7a149c4b28c4708061004211813f11ca26d42d592f30d56197c2ec86270c52032c1418c688197081419986d309de032c609816316622cac5998b3b1642092c4384c139b3a366c6d78db9182636ca6cecd9d1cda052c9368da49b3b36746e28dc324af062c74650eb81fa035c2738542a123012c50b808c9a1f10947f44c8592e201ac68784252415311e4b8920a91cb23942e5497180d60f341b68c47085a25c40fe9355024525c603583cd188e0f3c963842d12e231a2626c2911bf5311e03583d1079e0db4626834b188e161e2c39592989b321403583d1079a0db41a58c4718993f8e5c8876b17153b5e5a0876b168d3b3e3b58b36990b0d2c1b6811d087131a677e94df163a2cc41068b1e98c7056c6e14c61894e197a628c16323fa43ac075497180d60f441e6866106960db418c8c4712e2496c13b8c4d824614dc330865f09aa189496d497180d60f341e7836d07a219841a58319188e25c4ac94c4783d610e24b8c06b07a20f34330831906960db421c806b07a207ac2c348c187f223024b1c97111ea))) (q (q (ReplayFast.packedGroup 6 0x23ac22588f7131f194cae747f1932a112c4c747d18fa21fc27efc4111fbd576e2258ac6abb32b742258aaaabaf287c0708a9ea9ab535450c80db125929ce55580e11451297e76a8a7314de1d6452f55d58dd237aaae9d5d315f21dec56955d38ee21dcc5664b098dea37aa580cb010eda1d8458453a5a74a0d4aae8c41f1dbd573e22384412b9d570e017801b2b860902300c44708821802ae7c6eb0bf11806375860090ff1ba443f55cd8dda206aae5c76f12d9251e4a38f50ab93129c88ac4012229571e00d80ae98b7316c7d54f6f89b214ec26b4611888e110c30849c5938a2b94ab68a30983f008c60f4f238de613fa30cc44708861a0c30c420b9e46082c1068a229dab3b54584876715a53b563b9875b15ad2c06582875b160130c67198c311e613b2e7658f6f083e3b52765c41b083a3b2a8f9d3d723e5410e3b689048c231a043084df3868e410a6f5c70f13993746253957506e215cc3494c2d985a37cc6f5828f1ba1571624b853d011147ce2238441005e006c8f986eb0bfd570e9eb8238ab8311047a754d9894e12941ba94d9086956eeadd8900ab7f29fc549876f151556f6ade87650ee22c22adecafd0eb62be2addc9050ed22422adcc18521fd56de017801b004600b499e55b5a1361822ad9c6a10bf919ae7f588310cd556b600d9024ab4b1bec19e55a3803640941e980aeab4316f49ef48a191424c82a05c6a12815084e2c387e704e100360068212a4df129c155926eab3f09840838088ab371874544d47f151156460b780aeab03053c0229210a51b1bc42fc47ef813a1574ac0423187f603bc12481110fdd088e1118231006121361a4884c987705446db4c3598760e541d68c34a2034a348805579a7ae47caabbc03b08fe4b52a09c06d091a4422958c74723054a3606a92e6832b0654a094983930611dc02780330bea1c8c9468dfb09ee4ac4abc8e0ca51b260c2f08163251a17d4019872301461e7c80f880f2af23e9a958c5510b624ac2704ce090aa216c427b92b0a55f096c53a868a9307006c00a864d2aee260c02780330bea1c8c2f085ad255e43b47d3855102c641ba957cdfb1c1a154427b92af15bd260e02785f50ca217844c1959109b6382aac8c4db2b2156567059591a1da3e924c1c04b009e00cc2fa85e12af21c8cac995911bf6383427b8adf08fe16bc4c15591a1da56447d355939a4243b46be559182c630ba9cfd39f0af556369068adeaaff004c287846eaaf3006c00a864d2aef12bc8f48f1b8ab64b9a65ec55d25cd24be30a825b125d32b66568b6b0ec61dd465e4cad996a32e43af8cac96bf2dbc5a582f516bd140e988845684bb01b412e861484f34f6455e84f10bc2140c2bd411982320a0413c8a9d1e3534aeabc897e8233013424981189a1f23e44df85bb0e4e51e4695437786ee343aabac371063223b217ec4130d2a0bf4a6d5459855e4ec26e0c16502b6058c6e04069813e01a4a2c54f58abe53d2aa1c4030802279a9acc0ef07e60b923ffc401061a10e2197c6e104160cbc3ff935887b70f3c55d433787b60cdaa96c371062610caa95c371062610c29acc2ed26b1549e375954e932f124c4cb550fa20e11d2a84c6ed2a9d0d0e1a188550a1519f697e867c8703049c1c05119a2320322a6ac0e101ba2482a5fc5911b3551863a686c72a9d4b4e07792d2879b0da41e6843284b71a2c12d868ea89b17d432d541b807e0a6c052425784ae18542238030a6734ce42c653df896e2284266511187e2091c1ae911093471a9c39385bb134546f62df91bca2772bdc16384c322754f3e4d38edea733271c127939898630b1c7a94c0b8742302a2ecc5d918614e3e0268454995317646188e12994b329465448878b76221c7ea50e5a1ca4b7a687c24f1a1d327e25b8c9e9347268c48f5387891a183497f5377978e2f143b68b94a403480487452b3896616d448fd2b3123e49129b7cfeb0c3a1f7c00590108c2f185c849825d2065471e0a68e7e9a0b0a448e34ce39a0a341c3b68ce2a6ab1ab48e741b986920d140dc534786ee0de42a553318c9a12ba652d331194e1d5465253318ec21d6c65d4ca9997e32a43b68cbca62345e4ab452db86d20dc411f526f8cba49b639787311399499e250863ca1eb154439390f4842f11fc01d8216a42303342ab84f7215220944158fe70f6e407c908525f896211f48ce51eb82da0aa49d849398cba196c39185e112712056abb8f8c87030fe41c081910fa220528d6c4030371468e12382f304e1445e20d828f0601260e4158829203e21144c185749ff720a4422882f0f2e20947f58ffaa1c713dc21e857710b221743ef88290c36422e8458adea17f0ab40564da58aa23692848c5af0aa2468a833c5c3202d4196009830b20653ffe39385032af904162e281049fc7124c220950b201d304e13e8c132a560244a4882389f8313c49bb493b852224ea76ec5af25c93b5e2c682c10e7e1a3a3f9c29304d61fca736c47d217d38ae02c84b7007611fc9b74559a4de062c2ac80cd29aa1e9a633c4eb08e931662ad84ae987313445e24c3798b230e461e875f186d316662c8c670ece315262cc7610ef2316233cc4c1058e1d0433c4e0fa9c206d268ac03b1a2a336a6fec34505cd183e03b860f08e137762498dd88f4b016466d87a5202137262a88fd50e4e16c48d6888a8fe7) (ReplayFast.packedGroup 6 0x572c4bb432fab8257643b795db153d0c1e2a0853504160c1c0e78a1f0ede28a2183c20b060e0fc454f43078ede18ec555420b838a024c1f7820b060e0cbc5d485410a6a252406f8ab4865f0dd4476957511ce1014220801b0046110c2a080892a9e125c36386af0e990c1e0e283750126263c1f78381060e0cbc1f78366870355d41b3c1cf14690c1e0e789a8841707141ba8093131e11dc10583672aea0c1a1b3c98f038a024c1f795c1094e12944c58a350dda117c282432f84c20c1e0e28093005e006c011802d11da0c5c630823d204a4cf446985bf1521082e23b81c506ea024c2b9898f07de570410584f10896262c4ff840511da55d421a831713760e4c4ef8357065d082e0e2809307de0d9c1938477131e0dd4ae0802f0036110c36386ed1316101447695750e9a0c5c357823f1366082c1834367aa9e0712189c2470492280a15fc18b1cdd024e0e28367057e024a184c3ef12190afe0f4853103d6073c189409386ce0fbc25284450886024c1a6840508060ffc1f9842515ae29444d085a70dde146c51a8ac30742552a049c09306ce0dd421982bf06120f341e983672b9a00b44c795c1005e006c01195b70ae225644b18967089625842a080df12210c4ea6a891112b2037c4b3430986ce024cad6898f18c20c240f283cf2b8632a44e789192b9a037c4eb430987de0d9c049898f18c20c240e783e8861356b401687072b8632a44f693a50dbd0afe0498367057e56b418484a70cba0e04654430993b61dbc4f242bf81260d9c1ba843307a60f34ae682bf0ede29cc4bb42bfabae25b2049c01b085a024c8a68c4481270fbc1d287f1084e0d9ca3083a506ce129c221809306121a341fa865906ce110c1d284a701260c2434683f5005e0c4c216801b17960afa049c70b01251fc657e876f15ad1c2e1b38381839e570a049c4a7074a1974216836707de12940169345012622cc1c081db0e150e0621683ef094e0e9432e8367268a024c4598380874b10b41b383ef094a00bc00d802d131e0c5c18c8c61047a56b464383a503b6024c459870b828605e2049c9ed146a0ed404943a5870222cc4f689810772024a1c0c381012611ac4a84381870225441d389d087030ee41d2895c838b07144714367838a238c482876b07de00bc00d8023005a4cf43b587f1028a06f4252802d03c607ac09e88cb121a230c1b386df11bd0d9e07784050ed2240438583a707f223041c088130afe0d9c48a91d70d0a23ec12588d68fe356dc0f488c68e0f0ffc1b483bd08651b7e20289d489bf165c0da43ef87de24243aa890488bf0da41ff83bd08690fce25384a507fe14121f7c73f08be0fbc1f9853109be186436f8a310a7e037c4a246df8eae0fbc1f9853109be28a429f863b81be24f226fcab10eae2aaa1f9c3f30eae1d6456643f395f21d8c56943ef87e60fbc2a08535128a073c55880df14610fbe4c783f307de2a4a1f9c98f08be1cfc3ac83f3158e186429f898f144614c44e08aa287e71d641f985410a7614d449981cf153e037c50f43f38eb2117c26f83f32a122a7a1f9c45f0e7e186429f85311432006c01183f3040a084410789d713660c5c045828487e714c400d898f005e0fcc4d983191dfa0904a6a896703d24cd21f9ca19005e006c13083f289bf1d64ae0844b09be29fa30cc4a7094a1bbc4e68721077a31f226fd5c1089614fc0e7892901be285222fc73f038a57045378a5f0eae14c45348a59131e14ec531844b14a90716ae08413038a1cfc3ad8a5f160256f429d8531131e2a4c558844b15c907160e2890887e708fcab643ef839e2b94ae0802f0036112c55886ed0e6a08fc4e241c58ee6410c0e283ef1daa574ca9886c70e6a26521f7c1c520865704298863b133614ec30c898b0a4a103c342953124d61d4436387070e3615fc29f873507de1fc41f984df13662a9c496845f1535137e22589bb15b224dc55c845f86ba0924078845f06850fbe4d78a77150624a453d8a3b150e0d7412486df01e2137c1f79286933718ec3b895c12bb2577231dc7710a7e263c555893d01be073c51441c5a08657040e2863b0a62266c4db95bd0a76263c4c549b78ee2570425384430a4a49ac7ef87070a7e14ec4db83f5131e1a324dbc663136e2a2c4d78a77150629ec34086df09be2bd454349b793ee112c4ff89bb126e26dc55c49f793f626cc4968a9b136f0bcc03d80f12221266eae093d70a76262c7ef86c70e69262e54b8ae908962ad231dc7732b8218ec4ca95d2838b410c3b981c52ba6262c4cac995158e263e4c791f2932b17844db802f0036073c11f956d143d262e3b995c10c774f5c0e78735158e287c3768a9f089629fc2a083f181be24ca0e2d043082657042238443038a14ec4ca828d076247cc63085311336073c35f853f07e218ec7cc83e31316112c94b8ab50b860d4a4c5c9f713162a1c50a892904960d5410880ef19f1270606f8936933707144ca828d208647cc63083b10a76104cae0801b0046110c29f81cf0a62023c1f8863b1f320f8c4cd844b1f8e2ad4962835293370ec44d789f7142a0d7419743f1954624dc06f8a22838b410c3b88447088a56f4503899b0a620fc455595df15ba4f5c37589c10a7e41c41ae824705e624f452481c507364d6484155df8ee2570422595dd8a762a2a4cad0430a76239c29895c111a6)) (q (ReplayFast.packedGroup 6 0x234e39585bb261a49c2467c4b10996210c42089bf11f215ec2bc892b0c89232e631872b0b764c32463c8ab234a502a461c01b1362406409890f2871f1c7c1c747e18f661f8473848c189da4b9a404c85d0f6a000a403c4fd06790826391865881b300e44218841108a1f2c3ca844f089a020410480d8829f053c2ac456f812e00e402f84b108fa10fc4218841108a3fac4188795159245d49d391fb0102092c1fd80f304da201c40687cf110618242e98809245e155c0c84213a32a092c23e92f50ade0d8c109485181e606443e788510a0d229e22d84f12762197c0a2949e90a713dc8fc44438036425c9aa809d05b2471480c931123d229d48a1834f068e0d2c2b084429037059c53645d18d461742400c72d0c8226f46b647ff8d9615923f8cf091589062e0c584c102a643fa3c7c09f0ac627aa3a7c4e909d64434ad5470b8dee2872377d40f26024eac1d293b90a425552371c5570f1d1b7e27892d6893b1c9c35186df09e21b8c320849d0942133450285748dc7222c446901f10924ea42ba46df8d464f6422d84770bc251bc42940eb8eb61d845ea40e78c3a1a6c89d400381d6000c07346d7a34a55ca35fc1570b6e4fd21dbd19303910ece1db83b316e50e7e1d0839f167118ee5c68b35073e2e0a300cdf32789129e00d8a4b25fa1d3a223c47d2015111637584fd25ad110e0da91188883120c23794fd08d90e06aa88f8286c31224941435f87b231f2197d5511eed0a8e0ae95b8836f52bc76f40dd849e1a32049c34d2a2100be1a48a00805305b4a5940238082439a00dc029004600bc00d88eb01261bcc6f58bb9094d00be298832e803713c4ae0801b004600bc29f80dd054500be00d8023005e14940db80dd09e2129cae088f71316112c3b08a8e836f008c049844508861c3c4a740dd894e2ed404986f1036d00be00d84f10052008c19785488037129c011853b0a7a006c1af83611281006e049801b005e1bc447b402f894e00a40498447088200bc3b095a715c100be0498deb07022ba200dc6e3094e00a4049801b01c2037c488894107de1c0448c88a70fd22afa00dc5e10052024c017801b0c0228b44a086f501ba25ec1f783dd08420cf41b5823c8c03129c3b0863b094e1d84300463b8126248458489488c03024c06e890d118e236c3878c7e870300a404984472b5100a6014809311c624041c087772baa24121c0c02911c624043b2890c805b1bd436940238052238c017801b004600b499e809307021de430045958e1e1ba439b44a78052238a1c0c02911c6024c3b381b79bd62432014c093005223ac379881a805300a40498447005e006c2228023005a06dc3878381094e4cf42ca89010eea1b4c300c6e91209165633180930e1e111c22286810da623ec37886e90dea23dc48288db12f2200449844a7812606dc7f788cb0b2a23bc0798405239a15fc3878029088e111436986e9124e24120dbc093121a129c480875d036d129e04984470882129c37895a6894f13c425388f32b8200a413084410036008c22182a309a25712197c32f2b81129e049875f036f0f6c482402989e2024c4678029070224340db890101261d744ad8904836f024c1c0890d0632256c31d95c1120a0a8c3af88f309a21ae2014c8cf0126111c22180290d7e256c6e88905094e06dc6f544a7921a4c743af88d9183e23ca014c8cf0052572436b83710126129c22380230886473421c91a911b2180236bc4a7088e110c18c830d0c0118ee32886b4836f024c37a86f1063200bc00d81b72b460f5c1ea926d048232a44e780e112a118665758d9684af010486e4029894e006c0148023005a110c12d82570d15184679a82c71c6d180635f868c8bcf4c7c0ba458386924a72282c24f20651296254896e88bf00ec9494423810a4e621fac44518b10fce1ae91a287e30ec466343078eca0c1a1f7c3df12850f6e374954e874b12449c74381880a35321b3c1dd02e90d6e34c9436862700f4795430986925222090c49302410c1e34a952484bf056c903420b806e4eba0e4c4b52939071621f9466812724241058093005e006c011802d120a1dac99e409384be14f41f7890d038a0c1c049825f2aea1344220801b0046110c0e4425f84be0c1e10595ba84bf082c0e2809307de570425384470886097c1b883192aea1afc3ff8439160a2bcc506840307fe0fcc36b824b13422944184898b0df628d41ad8c53060d0c2618c8371084617cc2f3425f841607140498309119e239c30884052b8200bc011836706e6149c2b988ed04be0bac1a880f7120a1b5c29983130702417c2c14381952a11ec47788cb0f1a23aa1b3c611120a1b5c1b38247070223b421b8369118647b417688db11a60f4c06d88c687030bac8f688c286cf1b5c1b382eb06222474501824923d90d9e476843706d20e4c1b389f1123a29f44e583d301b625521b3c8ed068e1014ac143078a662522105d5c1041614c4183832f931e14ec1514307841614c40e2837501260fbcae0830729b210d420289cd0dd614ec4c54307841614ec1058531038a0fbc1838619156a28d429f80df12910c1e04981c504160dd447695c124de14c4ae782a391ee239c22588ea84170714a84820b060e56fc04981c506ea0fbc3f888ed080a10d4937832f0c020a8cae186eb094a111c222802d20e20f6c0a095c7059e) (q (ReplayFast.packedGroup 6 0x208c02887d5100d00467b588231dfa357c21f88e701c600449c580819c763db48c48f64802300dc02f80cd087e239c04c84b11086210442287c5123a00444188795205204ac30f81f923f64e9c040807f01e60fe485040e380a21f542588d5f006e10fc4738afb028a40f414681bd0ade132c26485ad046224743198f430656038a118c03700be0bac3c987a71066020403f8ac922ea08c49d340e3819a1ecc3e2881701c640a41dd810721491f8613390a71341099e3f0898b014202fc79c8e7f0162099c7a78783a07a124cac3822b1579099e3c18266925b05bca2c47838962013c81e828d1ed61a9c265892d1085099e10280cd013212c421f8d571ea2017c01b91d30d4e239c42192f5232a247400882670ba61e0c44186088fc31f8479c49a982de52ca3f0ce7f1352028405f898b1e9e1f844d7d2351c751f8677e805102a203345a39025051a357c7a1826b088e0cac3f08792919f05943968a470942233a4d5c61f2b6926a673f80a1017e155c0a889a1168e234c7a1493392663bf24d0c98b1e9d266e5a3939090fb01249d187cf82ea02ba125d175159248ac93a83fb049603cc0c8887d0f9d265650b907a931f5544745498ba15220a442285bb23c1260669992211d5925ee0b490d292ef0a4c1478f9892db13b4255493380ca16ec24e8d5e925b23e47ea8dcf1a1d23f63969479148d08562ae84ae83a30bb466040bf817e07446f388231d8a085447e8065297a12c473f8f031e721e047a1492b810a38ea47ecec5042a12c447e847d1256357a47ec4b111fa24ae495878112d924ae7a182af25e523f6258919d108a1e544958d5e8c5b118c71d42159d8a18b425882151ed518b676280b113010d6e2ae862d095d085631290f10bea432484f893322b1074605f81d1042a379c76288fd06b601942de94bd12ee1a649658843137e23e473f8f03125a3d0a4bbc4b11d663c0c7cd878110463e2a1adc4b1087e39ac34c835b0b7a4c8470c88431e0626fc47c8e49125b24b4628931691fb38ec4bb9501104648e47bb4215817e07446f38ec511fa08547e88e692a02208c7c44215896243c42fa90c9213e051423b84f1042a1c8c83c915891fb3b1447e897b130348e47d5497b9d8a25dc4bd922124723944a808f7692f73b1491c8d7c92ef48e47d648fd92623b120e8c0bf03a2379c258843f1d8a16f44bb8823126225ec34c861d06b64b2c4218981245e18c426288fc9303208c7c187811f2e0abc78192f31a6525ee7628977104612c47c5878112f34c7c7cd48fd8d6e23f24bbc0b11ed5229e0588fd090eb00ec9b641d1817e379c0e88ec510ea208c25888a71ad61e04258843f1b3235cc1ad8f031a6921d641192bd10e924b639692671259229e879914f0bcd07460e88ec5114e258c0588ddd1b2d258e0588faa914f3d3c92f8843137e3dac2de909f20f2229a0e8cec50b7a1314aa381d11abd231e2318e688427231c23c90a30076084a40ec24b1fc220743044955883e10747b849418eb62f4a495c05f149d12764a0954485ff436425741d1807624aa05fc0bf1bce3b144aa8f6b05fe074477e8963093a3ce48f58f4312a23f8c7b2449d8b7a0a4c24e49639d8a258c73f41d19ed63b144aa8efd03a225b425887811e8625be0b690f283a307444b6ce3b128b021479c41d1852616f4258924510961f6c42487f70d4e38ec73f814b03a10bfe7b58ec51dfa25147a741d18092019c4e389b1058205f417f959f03a1259e89f8fca92c716f4ab594a515ce44f4a1e49619086212c4df87b30fb615f400183ad03ad2576154816d10e12566258847928c9255677e89551abd2516a3f894492ab3b1492f88430f963dac9c68f4f0b7a40f4146849c92a705b457d49519fa644f4960494f86ba254c1f94949853a31d2496c72d1371084e032937d0d3221048e88feb042645d205fc0bf283e24b2499c14509e211dc499494588f247fc02393ca926311f402f94a124bd24b67628efd1abe16f44964929920224da490c2ad219902fe49089311bce3b1449494c50092026c77e8f4f09263a4c56284f10bc22514281815b017e3e0ca8e8e42817f056c2588f65017e41d4724886110ba0a3c021832b0fca1ed490b49458092019c91289c69283466c945492992523b1249ec72b1ae524de80a84ae92671c8c10a4931924212c47628929126238546f88dfb0d4216f402684932642115442184f1137e50f40908dba92633b1479c8f6d2a023d3c2498dd91c7524a677e85bd125235ac496c039125704348d849299dfa357c92f919b088d249e2a784ae924348e4762491d8132462a48cc6ad05561cbc8e744618d461182428c32b0e5a2ce493f8b2288c316ec9fa41c58c3a1a640328097096210fc9be88e723a242444218841059607147f588310aa645d44288460844724042b2401b8036088a034c01b00d11fbe00d87ee9223006c998467d803619f207fc01b01fd040e00d8102849b006c126490d80364062484c01b21f9241600d91208d0f006c3434901803647a247dc01b221d23de00d900e91e7006c7ed44af803612ba018c01b006123be24990c891d746e44ec48e38d42238a403c32b09263a4c4038b7e91cf491c9be48c7896e231a471c2c723a1237e2da91171356133246dc4791d01229e15985f5114d236627b857691af1a9c14b872d04f1) (ReplayFast.packedGroup 6 0x70e3a38690820b04748584011a1d23cc2002c1c522fe3bf400284b1007e3d3c08281c3053e0a6c0ae85bd23664fd43cf879b0d2a407c42184c908ee1b7c00841c3800a3d3c08284430386357c3dc803f014a1e6c42184b1233a11dc9c9869502ba00143cf901f0cd61b7e02685bd1ed61154278857d0e463d0c15590790cb919ae026803f014a1e6c42184b1233a11dc0ae879f203e115427891bc8b9b1e6c22ec84307f1110e01f80a50f36210c3cf901f020a06f400284b1098a11748db9393233a11dc33586df0b9a349c6cb8d73288e0aac2218d988cd70014082803f014a1e6c42184b1233a11dc8db93930b7a1e7c80f84c507261f142e68d271b2e511c6cc890d0a9e24f481145cd810a013433585cc8f8b00fc05286df8f36210c25883f8820b3b1401f8005020a47f4008c4b10f36210c6af847d0021041624981051eca47f425881630dbd1ee601f85fc8dbf124c649811d0f36210c96f85510b5e124c3cf901f0f3220e461785770eae13c42c489650a024f5c2a442c38f3e407c1614665855648622fec5bb0d46327a2e6c69d1cd5092e21f85cc800b3ce4002824b1bcd11e62d78f6484973bf4258824b08f2010414886a90bf9174691793f68497092c79c45cd8fbe20c4332424b84963d3a2b7cc310179092e0e28efd04960a44258803f2b6611dc35090e90f323fac4558e6d1abe4e4c762804d0b99092e7b6824b1e9d0fe63519320849707141258f391dfa43a43cc879f1fce407c2b783f9009a124c2e88ec50cd6124c02693368cd739a422a85bd02ba13c42bb943d0a9e386404f95688ba3124c02692351cd2115456284f109f64e848a18e630e8a171448491791c32556c2d3456f9dfa00fc258891f285a26bc1fcc3f91df9132e35493b6888f054c23043f99cda357a1ddc6a30b6a327a125c24b1e710b163cc91fc8587059c947424b838a3bf40fcc291007e1aa42dd8c9e838b00146f340f38b76491442188871a1e178436f40bf85ea42ca008c5bb0991001600280a1038a40fc00880f3038a0014152804f014211dc60987d5017d00460088169017d07160e2800503f2092c23c89628497028405f8011299203ca0fcc0a1017e07143dc800501e63c1c0e284b1002222440b48871051a07e412584f7008a47e43538e428497025c09281bd0962092a0fcce331e620eec79f40f381e6071400280a1017e40fc0b487c5002103ce05080bf01e6071400281f908fa11e40588d7e83f307e407981c5000a1314008889102d243c44638e5283f307143e28005002205a487881bd01e6071479d812500ca238c2b78f5081e7028405f80f3038a1f12079c1c5002222440798e2f09621a9c26588430f9642a471940f3912204940de84b1012e01940fc80f31862092e8e190a909ee011441291f90d32092a079c06503f204940de866301e6174442187cb21523cc2079c065012e12c421f86a7058a0b0c2658843108221143e58feb10621e5485480bb245649d46ab80f3006e092c66d83f9212107e635191d0838b02840e280bf0f0600120e2c0051046071400281f908ee11f48648d96838b028400281c50f0602fa0e2c0a1017e00144118005125a026c0fc847708fa2af49ec8d731ad617842f782970cd62a842ab85511a6a3644448835b1a4e242c6cc40058142071405f847908fa11dc22380050fc235f49108faa8fc31f843ea80490f891f8623c84770f8a021477e8f8d0fc205a47288e9d020a54647d347e182ca2142002c633207a429c55e93d9168e2bec14685e109e205143f08d61000a3bf23f0cb470dee0cf48538efd20ae4be47a147c5898a1174a4d4447838a111c3dcc4791e9d1ece2a885af261a4b7a223c7b30142071405f844708ee01442e6c5cd1c751ece79c87b30142071405f8447207a0a3423b93d9157a1bdc879816f067a0514a6484f10bc2026c77e80050ca639fca8c8f4306562e0c7b286a126223db2002c0431f323ac419580cd2b0e03a413087b90fca00123d9c0a1017e111c879816f169240f2335c16511ad111e0e2847d1abd07e600880a1017e224471d8447038a004405080bf02d207e2223c011014202fc0b493b1051a07144968f3907763d0a0e2c7b3088e19ac0e280a1017e00440b490ef11221f144c58e528f8b1f1435189588f8b00444488e328f67111c33581c50022028425880bf112205a471390ef008a13dc71686a323f1111e00880a1017e532477e8011014202fc448866b038a390c7288d2721522acc223466b8022028405f863382d22bea0e2c0a1038a02fa133c1651f31071613381c5002205a457d90ef037a04942588f511dfa011c85484f7104a55c48fc866b049515be3d990a8838b1f840088267037a04940e28efd0ade428c3e2456f802205a457d856f26fa210c47c89491aae257479f456f8022084e0b48afb1f590716008816915f606f40928213037a07140de856e8427025c40382130c65201e0e28f1c8fc33bf433181bd002204943e2801102d22bec7a747c5a71a1ece4129571049518ce85491c3049620922b7c56f0ba10fe613789aa877712c435384cb108623e403288e3119d099e13383bb1e71092e7f5883104950eee03c893284cf0044a648d6b00225324499423188c63cc20fcd0f11ed5038e4f484ae8023028405f89a104ce1f8473f8011104601443ea8f431dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45ba265c085106618947be8e031f6e3e7c14885bd02ba154402688c71b6248ea104c00d2a9a3b12006cf5f1c7627b44ec81f1001a211c26591650892189404d92890a9e012403689250412026c4fd4209aade56bc7b285bd2442082474a8e8b13c612349b987d2841316f445193df10b21a541048578899707c44ec92210c4a026c944854f13da211c4998909140612dc2de89ff1f2e057c2658843137e23624ffc84703e227b44ff936708ee27da4ffc9ff1081280e7c1848d13ed27ee15a89fa9403123423749ff908e07c42469372908f12dc4f6844903e218944ec809b251201b40069165091a3b9c23785af0a0213a44ff8925057e15949e0890110d21964423869525bd27fe2d792211da6153c4998ed90d524b7c42189bf02ca23624f8c48d25fd27b60f889d913e227b472849f193b248840f8800d13da27c47bb85bd13fe3a7435493de93ff16f49108f770c4a0494499890913ca3e340c2815f13c61f4c3ec9373108e11dc9b349fb8c4a4a24492865f1202070a4f8cedf13db189404d9289009227b44f884870a0527c6312809b25120124036848708de183c28a881693db451c9d649df8522327a4ecc1f122ca27644ef800d1c3e27b4913879f203e488c73149ed93be36aa4ecc9df13b239424efc1f122ca27b44ef81f113e2123470689f7a6e62c1a4f8d227151a1e6423b93731ec927b64ef81f113b24594036848d08de14046fd815d22da3e9a4f2cfa713ae3aaa4efc00d1d8927660f8806d091a11bca89937093af231c9d642f7830a0bda450c4b711423a1a4eac9d71bc124ce0248028801b003491f81f0838724cc2b284e904e900360f89165001a070c7058fc30aa216c497d47e195be217c46c41c3801a070c7d2425da6d23f0a052c4f72b1900360f881c31bce003412e80a522ca1f84ac28e62932f154497d47e19c4e38f4727801109661f82052c0a503e109760068de703e20974052899693a33a2c7c18153253647da4cbd1651dfa13dc9d0889d83f23e0a12ecde7001a07c40e1889d014b01b4356825c801b379c0f881c3001a27444ea80a5132e459472493691cc527560e181f11bce003472889d193a202948b28efd1e5e07e47b893691f052746052889d9dfa0a060fc8f76814b01b431286ad023a1234048846f02f20a0428a889d155e109c347841103d900366f381f1014a00348b280411c92398c0b189bb8e5630ba4cbcf2f1c4a0a54711400d896e459400680411dfa058c79780a30f3e1e6c80f88430f1213dc9d092e91f2d1f060b393f4801b01b4246846f0a2a140408e9165008218943568c931e220984140889d155e109c4dd81990d1e07b40fa828d0e7e102c0a285ad24c6050c3d087990f3a153c3f288390f6a3bf42c4800d1f2d02966f381f100da070c8b2848d08de140428a80a51c4e391c727829b0b5e15443959022814b00f43e08c2d014a1e7c80f81631f1a4a3c7d347c1896e047431286ad19263c44140889d1e422abc2138199014a1a3c0fa87990e7e102c2d688390286153c2c48fa684bb0aac9e889bb113a12348b941f190663d5a0e1c25d090e01b482481c304ba4dc4243806d08de4eb42f5860f009a18942909555216e0a0c1a4834506e21474463870b037607c40bc872f1152189440b92888e8b16bc2a88a0925bd09764198fb30386013431289d1023a124c4f084550bd6097455085030e8a007434987c1132d274641981c3009a272c4ea849308aa13c44ec89d113b71f8487449d9a7423dea4ebc2911e6527564198e0293a34e8478f49cf890e40dc568860f200d070e85681c2939b05e423588c4939712cc25b8e56938b0aac21483209383013424987d093770b5c2138320937316c44dbc5512409252e9f6942a9247252c0fa40d3953a034c01841c3809a1ab4249958713c22b5422a89230bd6070c5504965867a1bec2f8896483870b5c0e149b3849a0a0a4d7c2b127dd26ae4808820801b13dc195800d01d1258e4b181429343157c8c188b326d526660aa8db6857f061415f498b834a277249bc35b126d075620f85bf03a9258e459918292b305bc8774949883e0c0489181d489ff1b3c36384fe924b4fa4492493d994a0be4676952119dd24ce2b2851309da00c2124c2492082427a492cebb0aca1b2c2ff490b832603d453091ce91c73aec25748d7aa7e1a32467c6590fff24043ff8736918f027c8a384ae910f554c7b84879883e2d42438c0b11bcd214637989010e6d20ce0e28f5e902f144c403c0310e8f13b406b46098c123632361c01f027517362e68d208c1355447c045cdaaa237c21b1c90d0fde3c6a125c34b14ea246a124c625056251320e2c5cd08fa12c40e285bb124902fea269079213d01fe354869d1e79001623e81c5150a21e400280bf224900160e2803500be11f404a8005040a12c454288790f321e743cd88310f2a210c8fd92b5133201fc9c5824906c603c413887e72156417c28386c30aa6092c30445cd9abe1d1c2e680051722201a2e6cec50f8a071425885cd12fd201e0e281631e721f1425881c50532029c3f0c79b1086132a3e8c4fb08a91f163a38f6b11de00123dcd52920651d1e7a7917f03891b7e864852f213d1a465508745190919ae2d7948084bb248c12e8996870b05ac1c2813e8887005c93d42158c520852166d14308a5064616687d10321) (ReplayFast.packedGroup 6 0x144c40b8103041b121494141c18176026c886820d0b3a0834006886d0176026c886801900e60a143ff87ef038215b48f291dd16b60e243418b4f29ae11d41d385231f2e16d45a9456d8b9615b23f7c0bb0c4a006404d910d00e6249410687ff0cbe1a54006886d050a162c3f789f3018a2c741a480ab102d1fbe0ba8b1c8b3b01cc8ee88990d0616722c5c3810b16221a106c00d10da02ec04d910d0032189410692a50fdd083e5918b31041e2c723f7c7ef126a0a141d58499aaa23ce21d5c28d086e0eac2f082171d962d421d5c6590e6e1ba45ab8b510eee2d62106c09b221a18940dfc925119d006600c80bb037e080681e865320690706aa889a0837f006405d809b221a21b400681bf138a3d3c34a855f038211fc01c82010bc24fec39184f70932493a0e0c2850d2a195423f8039132e09ac5ad92f70e5639220dfc00d10da006414286950176026c88685630abe00e444881c108fe06fc44e847f0b9610dc1428695007215b432a88210b760734655820d075515b60a28437134209ac1d595a50ad907062e58437065e07047658c7a913b1784100c5bb039906fe05d809b221a153c49d4019817621b40df8625013644342af82010032178444e89d90de21974146899f13ad227643680bb0136443431280190bc206fc100855f11222764378865d051a22744eb49d98176026c88686250032157c43d85d51236129c345401990da06fc1008019138b27144ebc1651f1927164d0847f02ca42a47158e488033189405d8659028a026c886855f10da003444880190dea172c1428437134209ac1d5c15b0b763b6463b83ab18f526860b28f708403189405d809b221a158c10089358cb641f4a1442018176026c886855f10da0a3449a82010bc23d3c4cfc2172aa2265a100c9350176189404d910d0abe21b40068659040221ec37986f5050a267c0b485cb134207045c08b53041e2efa4d0c2850b76265c1358b52933f30a44cf86a91eed267e4cb826b09ee30024cbce43024a3e0a100c60d0bbe080446b49358176026c886855f10da153c0068891126a172c14285bb12760cbc601493b88fe16ec902401990f618342ef8019015d24d60988898913b00e423f82172aa20e049b68ed290db02ec04d910d0c4a1ab415694291202421a423c48527b11a3620891cc899321ec886439596c22d8c1ca8b64850332343ad8c8e837f1214312809f118e433c32c845708a6004c37984710c1a21ea05dcf5f01763bf20c8c4b3277e132205dc0bb001a357a0b8cc49236502ee05d85af0966379c423803f001a18940c88285037e1a3402c818b10da11dc140817104d643a414888cd16a61e6464f90cf1fd61a54a6882c1230652fca6d417182e23a2a436d0c71e711a364ed8e42837f00fc23f927d126a2114148906b1c850646a5c803f1c7601640c58f4f0c4a1ab401f8163185e1c8c32c88c71cfd05c69d088c72a7102ee2dd884702e2379c0f881bf0cc602ec0c8899f0a06227205dc1bd089211fcace847f096e24ec05d41bf9bce211c0b894b9032200340f88503050a0e044364191850239420b8c5bb03e2211c6f38171032211fc7a785031ec906460de82eb0cc642f44cf80bb807e12dc02c929524e2210c42088450f363fac3ca89a5017602f466d80ef07f609940c8417183e2379c42381bf08fe05c4160899f096e22dc3d3879b236a3b120b8c1f11bce00fc42381bf08fe276423b89a10c4a1ab4346860d2306140c0b88e6313ae3b9c0bd88b302fa55bc4cb813e93431ab48c184771ca23e9c76f80590e924f6c0ae89c521fe05f40bf89a11d3906fe71d8ec5037e49c24ecc4b7133f39442818e62928b2f0c3b48bc4908f379c0f8899f128a003401f930b0aa216bc2598d6b21d20a443cc8847126925160f88de7261647741608f3904d625124cfc00d1abe07c46f3930b133e3d922d0c5a108e9267e44c817d00e648cca638f391cfe09ac4cf49d7807e3b9c8d9879f0fb24c624cfc1530aae267a4cbc8c70ac642724a4c5010b1121b62e58b52893b16ec24e45eb82ca4a3a281c99d090a004c00e85028b171cac3d941718556246484b91430bd617c427d957f02e10826130807c82930164151412588fe10f402c809701b24e2a006cf5f1dfa00344198125009245a47ab4125801a019c042812503e20824436858b22ca12342378501132e43a414887a10f3e1fdc3ec8e7f02921aa42e08948932f3a2c7c19285096645422c5c20910da06f400681f1024a019c3129165091a11bc30785010a2a265c87482910f3220e42c58fa713ca0b3ca0493708b17019c04e8625096616dc2c58e9d009a205c867499783e200340338125041221b4246846f0a0200fc042809d0c4a265c25985b7238e028c3cc88390b163a2a4cbd1651eea4dc486784f10a9e16f491e486d841200340f8886d132e3b124eace0f0185265e033848d023a40cc04882c104c22516354902c90db251400644cba2de4e2a104c1f122ca07c4092800d00ce26d40be848d08de14047068dbb096616bc4364125801a20cc10481250356279c8b282c1010a27542658e0321d21e843fb93c6824b0494104800d132e379c874879f203e488c7b24997810a37c47c185bd132d132e0428f7c824b2424104800d024a021431284cb13ae37ec4f28f77007e43a425985b70aa21e648e088479072)) (q (ReplayFast.packedGroup 6 0x1bd60d4955c8dcb338ca4c8d030eb6337a2cec63527a90e762ce839d24f116765bd83a91711166e5d187651751162e5cb8b990eba2e7228cc5c12861144e12e8f948a17096c24ec2df0d1d0976705825d1f49109e5be894d07360eb45bd44218c6a2f4a206cdf11eee274472143f1918a2cd458e801b163e0bec79c432f865e3e5206ec58301ba0a221d3d46d080a460a1ccc411081a1a3a06ecfdd01b900ae0158f5e872f076c192432f82ce2662184c87b027903b6a09800c8057003487d802b0bc203b445f8de72b2652e47a742d1a20e11dc99141b1a23611ba0cfc98320fa24040bbc027047103466648c1918163032015c02b02f2003435682a70cc2034437a8abb253e1082068c0d10056003435682a70cc241648dc80ed21f6479c11d93f902ee109c9618519033e2bc20bbc39910290346015800d0d5a0a9c330905901da22fc98590fb02f203440bb842707320b42068c46b0dea2aec210827b063a0b040d88309217a03446be43099c1a26e46fd41b1874e357a0c0c32f1ae505de015846b02f2003435682a70cc2189411d91cd0d1e0c34a2d40ed82ee003407685f3005607fc31289cd126d05de076802b261606cc2f08177146e003487d86ad0b3a2c6c2c58a671f2e06143dd40eda6160e1c0158177146e1ab400682a72372060407681b104f64b0c28c83090b561a2421a83208363003415386ad285e1982076c57f0d5a00341538661070e20cc45781b1084203b428c80f7163e162c5968b0b16622c8c28583590dca213c3f4935e83031ab400682a70cc205dc51b81b3285e09ec2108b1b0b163e5c53382bf0302385a1c3c00d054e1272015c90900550c1e1c3832483330e5c64d83f1199e0e7466c40d1950a567459f879880570034289802b03320342120d51f1842339c183876919dd066615386ad068a15d4210822d0cc10346356859d01a10656234854c81a30a9c33091b90e720344192402b8a261ab400681ff005606642f9887b032a003428981990056027c120838784f6441c4794241801a1ab4289802b070e0a9c12042d385a6166c66883a919c1166e1da83b119950b4e64c8caf075a3282120c325063e10bc0ed81e505a6441c8368350833300ac35682a70cc246e411d80d1032b0b5c0cc896281a34b0c4e9819480571ab415380170056034406a823904824b9c13d92c3155e4ac21c3c513001a189435682a703fe166c2f9887b22024bc40a088b3070e096c1a892c327c11eee72390ed1b45144e356800d02f6144c2ce82a70cc2166c210827b2195167615385f3045a2aec192459b91d61982289c17b1b82144c2c5c00d054e2c7c24e8b23076a0e7459c89d3164915d635682d70ae90e5e2098397193515d68c184050639144e7cb85af1b8205ec2e58b2e893b1ab416b9183080a0c821d5d3e7220e11ba197c47f1f1900360068f5e84230a3c79f41c382b61f820e0c7310cbd02ee38f838a803313c4423400d9dfa07c400680bb0032070c197821103824e8c009803327f235ac6be84f70b761aa49ff41c1856a189404d84af12121ab44ac892126aa1cc4494860d0d16166c23684770381084600c8211065f0cbc05d42118176070c484801904220eac9d1801327f2144c7bb8e5100b21272289d0a910522114a7194871d150eae05d80190386189404d84af0ab60d6c15a94530c1a1b4c398859d0cb9084601c8625013612bc2ad854f06b6242415a86ad12b2248484b93550bc21cc4369860d0d16166c92e846d002611dc85f814504223b7c2dd87e0842316f449c8e51234e3a720e1c00d106608446c3800d017600640e18211065e026c886854f0b760ad43128d6b0d52364496f8843137e1f2c6be8adf09ee17848c08574842f043402c91488423084405d80191066085c02889a900523b147db81471d45085e10880bb00320034419949b092e085c1428f7d04d6533c2e585bb1905085e15a89591242425c76285e1042e21d472581852341084605d801904220cbe02893a2842302ec00c94cf0176006400685cb0b76070c04d910d0c4a0a141d5832f1eee0844492816d1d7e056c6014211856a31bc32f8c89042231dc9ab95d118f50eae01c862508fe0eac2f095771ec90eae15a85bb0cb61a54a2841c38136443415a86250d5a246484b93552a7a1cc430685ff10f61b4c02884e5038611a49ec42178f763e72100c8331f21006600c81f08383349c69a956b1a8d06fe03981be8033003400c8d5e837f535c2918474803306fc28180bb10da00640e082010d2a003404d910d0a9e085c01c8f4f08fe4bdc7248e1902ca4842100c6250176026c886886d003207040df835b126a156c2a7800d0a220a1410b82750402235c2f0860d0cb21b4c82086e9075617142a38117093306943a485a8842f55444c78887065e0554721847f11a5080614682171e9d06fe05d81bf04021262140c28118f5126600680bb10da00640e081bf00a2189404d910d206a17c4142851300ee235c23493d909ca159438c868f05be0d1420089010e0a12642b6cb5b16a21db45ac451383861c64242868b04b611bc89a8103102d06fe0e0801910da00340df86950a26263c44381550b15144e01c8f4f08fe4bdc71d41bf8c4a006405d809b037e44321d3c47f1e9d07060e0937f0176070410080bb0136443400c807300a2070c38c862504b6) (ReplayFast.packedGroup 6 0xbe446793d716390e7e4688f39119a0bb446a438da7ae240a124ca37119d00be017800d003617cc0ff808302f1067e5cb894117a100be312800d003617cc015802f04922aec06e819f001a00bc00d85f304922aec312802b01ba0e341cf83b3170a0ee45b0439f96462c7c1da8b38871b3dc4235838c8737005ca21438d963e2cd417d8b1c84930fc40068625003617cc0ff8249122224a404187fe8493006c015802f03be11ac12440dd8ff60dc406e41df9f2a3dc40ef86a927ae2e5c5b782f916ad00be312800d003617cc2fa802b03fe08ac1128233046a195c04188b308d60fc4886898f005e2bbc018807311ae2c8c5928469073e0604594402f8c4a13b407e80d725ce09d41a4834d005e1c644f9849c83371d546804083813e132200dc08300360034025802b056e0e6c006804b10ea066c1c642b780da1234045852d2461066e55b84368107189432d800d0036012c015808304fe0adc0cd839b956e05ea15bc3a72a59066e2358b35164e1ddc3b8945b166e165459c4083801a006c025806d20d1006e15b802b07e2066c4808821221a195434a8723003641143128083028a05e409a88f7072a258a041c19b0056006c3fd83f1056e443432a800d120220848f3808304b241141c6c46b05bf2c9c59b87611675066e00d862500561fec06e8347056e0e340bd81790336226416f90388733162c1cc87770eca2f5a16fc2df230617148e64399979e1d845e9438d803600ac12c904508cd0ade1c681790056006c12c87fb208a0fc431288f7056d0e36015801b04b241141d642b7894e03aa12cc95f04ea14a43074249964e2ce41d88b1e83bf3e547b886a9005b2f445e7876d172d006e01583f1001a00b41cc801b04b20e341248a3f03be2eac36a8a248493003400d82590c4a092432f425998fa14b42a0911308dd09261248179013e00b488681350c4a23dc015800d051a006c1cc81e7028a1a5415b9361213e0964474839b0ef21dac5cd439b97162e541cd8bc6856f444c2ce86fd0d0236ba124c01b001a00ac016839908d609240f9853f119d09260f08195964e2ce43b98b2e803700b40068249003619548d5401b84920034015802d07321a5431282b7028a05e40ed8827013e0654146801b221a23dc63e954f0dda04d484f8259126a532a12cca790fd106569fd823b21961c1c0a1401b8056003412482b702f2027c4138625051a443447b81350ac6366c1d5801b268201d412c819487570f240bc800d03fe1bf4a658aa112690ade124800d005600b41cc8695056e07bc2d683ab08d627343de823b16460a34886838f164a0e7c36f87e88f7b31f41b484330dab10141b243ab875652fc2b195990276110c63e8364856f0034015802d080610cc1b483750476444c15b910d01060d921e4ca7906650d962358c42849300340168625049205e404f838d0cbe0034015802d073209243de81f50b5a05e404f838d028a1a540ff8625051a23dc886813510f61b7c36a87e9084e31f447488eb01d61a141b283c90e02106c4588b89167a2c445bb824725a523ae4758b5a8fd31fa47ca47bd82f2027c31289728de72d943b68b72849300340168249071a0fc604f89cc8493092463e83ad88d6233a124c00d005600b41cc81f703da08ec235828d0b5a1a540068b27167209247ca95410fd10e6621b8dc102f62c9c46289551db20e3459c83ad164631f43b68b36871b19544d5823a84932314312839b164a0e34944402d805626640168249147e077c0f58373074e2892124c02d005618940068399028a05e404f86f30e46475411d828d11ee4434480813504920f241f88f950d52258a1ccc02d005626641cc81f30a7e119e2358b27166a1ddc59b4399805a00ac4cc862501ee047c1cc402d8056266401687bd02f2076c41386f32056119a3dec02d0de61ce42358b0b16462314480904124e50eae09e813f0e0e110a1ccc39906a20eac2958274805b00b40bc86f30f7a027c4d547bd801a00ac4cc802d02f21bcc0cd81f50dbe171404f814504760a3488681350792255c1f8cc970d5209720cdc6250732066c0cb91cd04b61ef434743c99ee235ac7c08df11f0600dc4dd412f825e109c4ab402d8056266431281f703da0e643798fef04b61a3c487802b133200342e2802d0476432c50b846b07e100b60ff83c905be443401687fe933310dc6e0817b1b3a2c9c4aa8ed2932f01b4006804b20d1263e6ce89211ee10e561ce839492e704c494443a199ae33341d08ce88757183c1d546f38c4a1962233c09f1356003431281ff08864c3c0a189090d961bcc374953d0a8e145423349639f2a1ecc7cb418183023e524a6c015004e08f2099c4e909ca151a016c197284604ec2b08713005a110a00dc09f0c4a006c09992888dfb027c0ff86250dfa21ec944493b81fa00c249cc399288122ce459934f071106fe03990330d0606fa49ac47904b924963bd876319e1248661a8c2518560e6c6134195832a1a4a475c76d16a123a65c78bd507362e62075d3d501d653a45cc424596b609145ac48d38eaa2cea467cb3716721db459348bf88ea148c238489d9486317464548758d0227c2436c8e918ad211e20884a6902f145c2ad8475102b1a042d547ef97f625cc63247e98302133c421879b014e37d2041c681010611d22d0c6810b411eee5d287551751))) (q (q (ReplayFast.packedGroup 6 0x2424158862508560dc445781e70b4e4a24342839e81bb17cc15881ff0c4a037432e893707a2260c0bb41c18056003400d82b101ea07020ddc00d03ce262c0dd41c1801a07fc31281c10ca207340f3c55b197907361c39288838317cc312890b126d06fe1b889ae8377441c28885a50b42168a0c8c1cf04b208ea07ac02b0c4a00340ff908d24d217cc0c989368057003400d82b10c4a00ac0c881bf0b96078c212842b1132505c2918275051203d41e891cd0476194428540f58056006c00682b1037e172c215842501621b7c16881e3113207a40f585ad0376189432f91cf0bc21a54a9380f5094e310c46e8045039a1b5207ac025003a03d445f906d1fb906fe006801b03820644015800d00360ac431281bf0cbe1cbc1e8904f05f208ea0dfc00d0036064401582b103fe18942f9954f037e1cbc4c1865107a2413c88a80dd0472096c34586d30a16009c3a7890d09ca151c1b98117087106fe00d8191037600ac0df807303ce21344ea41e7885627ca0dfc00d005617ccaa781bb037e0bb40f3910d1b360b3c62542f986e2119a176c1bf037605ca0f3c8f10b2a23120dfc02b0036109400685f32a9e06ec0df84a7066616ec36a41bf922e241a0c8c02b001a006c0ff86ad211a49a421685f307ae0f6c2e5808321e20b3c3e6402b801a006c1588625060e06ec01585ad0b9602c436f81910cb6197c34a81bf0e461cbc0f3854f0aca13a413a82ed05f209d439186950b5a0cc41ee8289142e22fc237868308ee0eac46e858b099e210c3e591c7103e0eb627b92be875723941d542f9a3ce0f84237814508ee0be437983ad00761b7470443ad9f4637dc74d886f1c990eae17c8def217a3dca17cd30d099d0bb61e583c504761fec2c1904d1781079e312800d0562197c0c99288832300342f9801b060e00ac15885cb01621b7c0dd81ff0c4a0bb439789830ca2064c88686d30a9e54f427684e909ca064403992e11272241484c41918326172c2d683ab03ce14ec234839911e6241439f83530d120f8417d81450321079e2378ba3172600843bb81e705f22e940e783e08757172c23b846f0042079c17c83e1045a073c1f8839885f30f141a9823912b60e62176c00d0be600ac00d82b10dbe16b418381bb239e06fc1c6910d0a9e0eb42b284e9075608b40e784c901d61cfc342868106a611b41f38477028a15b40c882f905da2dda0c8d2051ee654cc0c88f7487570f8c1a9854301d50e3607a87eb071900ae0dd802a8383013c9d141bb801a006c15881ff0c4a027c88685610ac621ec97381c080570c1c006801b05621894015865b0cbe1cc43978693037644342b284e904ea04cc8268a1708ea1a0411eca330c6a539c3bc8bd6837700540138787047a1fec8e6402b860e003400d86250bc217d4015865112164434a9e81bb1272473405883b48377194400689830bea0ac431293a30376423c1a291cd0a1506ee1cc91cd0d121fec1e4402b801a006c15891cf070e44341fb85f30bea178418381bb0056150c24e822f0442160c1d54543839e1c141f183450e3e0e420ddc00d0aea534c00685750a861a3c0dd93768d1f1c142a089228a872e9c5cf877317250fde006830700360fdc397865125ce242c88684e909ca11dc2a193070a890fde006801b05620e1c88683f70aeb02c40b982cf03290fde00684770be60ac41d692e709d213942a28543023e1c121d6c7190e3e03ac0e783e2870f0054013957911510c1e006801b24d20c1c2e5819303fe1894356908d0be6020c48c92e724d20ac4886953d09da13941c3846911e60c921c3c6250d5a4b9c2878983056211bc01081e7070e1a3c16b83ad07220cc41f041e787ba079c11c895b0a910e1e15891cd06a60fdc2ba43078eda0034356908d00362464973889b221a13b4356800d05620e1c183454388ee150a3b6c00d0d5a423400d82b10dfb4f5c19246f39af226e46c546dd806a3a9483746d59f863a9c72f8d8d10de382a349c1cf0e6a08ea2cac5bb0b17471c61d452d9d9e2ce2264c6f316e1127665286e5182e102c49e82f929321dac67844678ff6160c1448fdd049e1a4a205c5b10b763dfa076c0ed16bd0fc634483c9881a0beea6d8b5f05da0bec5bc40ed81da2d5c1768b78875316f459540d1875203421dccbcf17a61d545e843b583760ece5ca8bc30eca2f221d8c42d07c6102c38d82f0875b0b5c5579107020611ba1d4c3a717a61d645e843a78eea1d8c5eb42f1885a252a0ddc5bb2b2906c688381b081db0bec1788b4c81a325145e3401b801a02c400d402f9cfa56047a6402b8d0a52ac525401b801a00ac00d802f00960adc076800d0492194421b80d081db00bc015862501da4454006806d049206ea076c00d005e012c15b80ed06730034124c04b156d03b6006802f003637040bd80ed292201b40258205091a02341158b27163e2c8c59b83a90db9089e036804b0062230488641ed80da12342a6846f09c63fca0ddc04b08622724a0240d190ea03aa017c00d003617cc01581ff005e194c328808302f211ac0dd9527208a2aec1f8910d071e03447b888e516722cdc34288d28377006c0178651001a17cc1d38c7d0672089c11b949106920d141d583f1049207dc0f6910d0b2606ea1d5c09d00e6201c48643a788d6006c01786510ca600ac1f8910d071e06647b88b27163e) (ReplayFast.packedGroup 6 0x17ccaa782a70cc217d4076827d192611dc04140ed8376125c0d8406b8162009c034806b005a0a3407640f58096444c83d40ed8302023e0e68201038a0972035c02700d200b433085f3001a4f5c3828347068a047c035800d0cc217cc38283450ea20d1c9eb81cf03360b9c02582390042023c29d810303a20b4c7b8406b85d20c72013c0b1001a01a4013806b122a03441b2406b839e553c36485f30cc20a9c0768df3208a184c889806a804f092401340bb81760e2404f84ae81db03d439a848d0d923f6497f4027804e01a4076802d001a0a9c3fd875112be094c03b88bf027903b6013806901da00b4153800d039e444c097813d037f1d443a583450d8e1c1209ec1cf027906060e090c8827b040c1d9412f8a4a14ec23741038796089c20540ed805a009c11985f30bea01a4006870506f60d143a882ef01da04bc235945a81db07d4298853b003606fc3958180804f19842f980270e6a00b2013c66100d203b40ef85f30bda0034016802722ae1c141f683471bf903b633085f30bda00349a180ed04f61cd4081834d0482420419040ed8cc217cc006831d26a603b41a28705048103b60068661063a4d4c2f9813d048101ae23a852908e101a611684250562534c076819b00d631cc0258661044201a42f9954f001a245431880d11886096c3e2858a81a307a4068406b845a10ac15880ed03361094035804b160508b615886610be600341178735045a0f8c8ab8240845f0ac433085f307ee03b4006875104820ac40cd804b0cc217cc382932d004241ea0cdc6610be617d4a4d8497174e2e8c3b88b932a9e066a09ed2ed0e0903b6a6982b10cc217cc2f6800d045e12b486c813d05c60e6c2158425220e0cc4076439b827a0fc2198cfd918ce23ca09ec22f0c520ac433085f321b212b42f6800d085a0ec408182f116da08dc19891ef05d2441c23a84eb15dd03b60068915056219842f9954f0bea50a407680d103c607a4206813d027e1c1c1cd43f1856219842f983f107ef0d14382802c87e30ac433085f30bda00343a882e307da1cd412043ed81da0904205870507660d1c292853b22950ec62168661068a1c141f6831d26960ec412043ed868a0d342169081048108be158865c8207088413d8fd9258608bc081950e87bb16ec2d88fb0874f0f741d38bcf0ebe2f4a1eecbc9178a1d745e143d1aaa236621bfc09906fd0f2e3b78924879311fc68a43c58962272a1dec49308890ed604f957a8757025c9b743a18a0642e21cfc5d5125d0e3631885d8870f012c609438386aa33e21bfc43d1e1d0d8e34f867886a7025c62343398b5a301a043c6ff010d0c1e2ee8ede85eb0bd45bb42f98b362e4a0a0cc7d0886325c177814102860774a5a877b0ec62e72177c46b02f2516a176cfb31f6e3e7c7018551008216bc0b3c16720dd0b4615889aa83db07b40e640839066020a15ec04b039e423c889837b0111034e973804b04fe08840698c728503107c762422794f2106c1138ce906a61d6467541d1856e074414042b7996232843ad8cae84ef012c4ca425ba38e05446da41d185de07420f6c1ed1e8109665b884e716e5089e20d83a083db07b479941ff8e321b4c27484e50a9107b614a8de0801b00340f841cd9c063edc7cf93691f21070629a909e837f2e9c5d4875b172506ee23b90c9293506c63dd8ba683372e9c5d2876917450456aa786fc8107380c85e8f9e804f073caa7819880372e1458b80df176100360139165022a003400d8083004e0e4c33185cb0322066c0df86e7036209f44268439235a0fb41ff840516822e2c5e4870d06fe204445d87431d8a061471d41b1837e0ac4312823b2196073c39c83bd079e45649fd866102821ab447682cf10d9066e013848d001a006c04181150322172c013806d03760ac40ff92ff08de06c40cd41bb801a009c02582b683631cc439793f28337198434086e4822b0ce401340f580960376036848d20fd020e013916501ba00340ff80270be6020c31285cb01ea553c08a827d04fe0884426843907fe101488a865100da012c312848d08de143c973872121d612aa0c8c5190b6216fc771417780da1234307939481eb003400d82b101ba172c013806d00960454116822127ae03d408d8227004a4cf447087791205046e397838307c503d6006827704fe03d208ac997004d03d624681b081bb0034013804b23b6003400d80270be6037438290af023a07b206ec04b04fe47d413f83310856046c1be406b822a01ac9758fe8805733f40cd8cfe804f003400d82b103fe189401580f501ba009c0c8865f0e621cbc0dd81bf02ed06ee36985170ab609d49448289129905de312800d0562197c39787310cb607fc19886d323ce156c40b92890b320af2013c0dd01ea00ac006801b004e05dc2e288ed0872100c28881e70b5505de158862508560dc40f3928911920e7a013c01b005603d400685f303fe1894013870502ee19441c681e7221905de49b88ff11c21ddc4814027856218941a3833103ce4a2400a802711c208e44af89030fd61ddc32888fe805b00b40bb87710eee2f520bbcb990ed22e6a06ec02b001a006c15881ff0c4a037432d865f0e621cbc36985170ab6169494485a3003a168206ec00d003603d401581c101ba05dc0dd84390806079c4ee41bb801a006c01580f5038203740dd817786c6)) (q (ReplayFast.packedGroup 6 0x60008f5d000201a4011801100d61a7c3a08611001a533c7ca841b004e4d4c3008cea804f331448a8cc28047000471b8001002201ac04980271bc60b1c34f84bf0e820a44874939700461e843cc826904c61fdc44b8feb06020d8c33b916b082e174c305818d2135009e0138ef8812700047a5406b80d2000479a401180d600060008e3901a60034034802700220004049869d058e0b8c5bc40d380d2000479b40939f523e1c7948e670d5216ec25b81c5099a3eec422923f0f2a365423f92488003024c008802701a60004a6787410d3a12cc2da84cd109221943be8e3080031d0434e84b30b6a0b1c0e294cf022a13344218849108226fc3e587f7112e3fac41c83630cee45ac80885d30942063c0c680010279045616387410d3a12cc08a88df058e439496f8e91108253247f58af71ae104562da8f0d25be20f43be40d380d238bc03480270022024c778869d096616d400680d3099a210441c9133022a354ca648e76822b12cc266843d012e11fc02c80d881a71a7425985b525be21047f5883922663a14a648d6500b215ba049c011004e01a40068e6b0b6a024c35484b3038a034c08a84cd10921fdca67812508360a3c182826b1eb648fc6b141259f26049491f8d74822b1aa425994cf1f1e30c446f40d3812e3c7421e92df0ba2210c30d89bf0f96034c2f58f1481a70ad484540939ef2391478580932992495c747408f807e277a008c02700d20034008808f0d3a12d477d80d31c8236a42dd920081a73cdc0fc8de4811f3e1c7948e1103f2399a008c5b5096601a4008808f0d3a034c08a8e2f2402368208ac0d30022011c04787410d3a12cc2da8115058e07142668843109221044df87cb0fee225c7f5883906c62ab48b590110ba612840c7818d027b018c2c4860b1102220c42a81c50f1a19ac22887230bc22034330828d265104560698011008e01a404787410d3a16d40068ddb09664fd464f8145051a3cbc1d78bd281a7009c008808f1b961a742598edc812704946b7408f801a561470a40118b7600340348027011e1a7496c84cd10861e6c77a80690022377a047cf791bfe39540fc8f1c80d301a487782ad028a05a40498f4b1eba00340478e37097e025c2a885b121c5023e0478e6124ae3aa2049c069001a0ab463c90ef02d248844ac80d301263e5c6ae847f005d040e6ca8eaf08fe5602049c00d055a31e487781452442009c2da80930d3a1d0468081e901eb0c94190824f27360a1a049c5b5244203d40498d2881eb12cc15680970aa2438a069cf4d01b63d4a049c47f137101ae0068fc880d3024c013806900d63e5205fc72b02cd024e006809301a6383406d8e148127009c006806901a602fc7cb8fcd0d3a12d404980ed808203862dd87c0812716ec78c8163012502fe05f80db8d3a4f7205fd585017d034e48a874b12264d4c363802d0e6a0c8a05fcf1d1f1e0b0ca0d4093807e4fd2035c25d1dfa0a6c7054069801a01a4489842d073210b41558069001a040a034c00d01262454034806b00fe009c05f80d307720ef4aa740d3850a18245ab40bf801a245403f81c50772003403f954f2a1217c4229853b090a0f745e14093801a01a4035802d001a01fc0df819e80d70aac216866118f219742f882410c521c140e7834505e101a60138069001a01ac016891500fe0ee2035c02700d200340df81cf00d601fc0cf8b832a120f4c5d780e1166901ae0e7866127d21bac382954f068a0f8c9f583ea80d30034155842d0cc24fa43a582410dd60452013c0b100d2009c05f80d304fe036c025806b001a23bc08e8ab700fe03b48158739012603d431d820081eb01a401380db040a0e4ca61409383d20f5c4b584331e46024a069c19304ee0b4407a40bf827a03b40138069032602fc480842501a504f600680270cae01a406d804b122603b439c8239004202240f583a681db009c03480db001a244c1cc40db81b6256c15e40db8096195c9eb908f039e03b2068d4eb084101fe03f8f5e817f240483e4083876614ec17c406980d60034013891301060a34158865700d20604068406985c6244c03483db0e72036c289406987321ba44ad873700d21c5438981411ee1020e05f806b001a009c48980830bc246e40978399074e1ce481581e903c6036c09f86d4825f1ba434940839226565404183db0e72036e1d3807f03d207ac5c18b3501b62c4a041c2e312260e6403f895b211e2de45ab847905f6047c6188083162601149e9807b1ad5049e2dd812f20de126c093412f806a01046b8925911963602093c5bb185e41bc9fa85570d3a3aba035c02700d6427c153944d0e2241da035c2a7001a009c4898723025e40ac21683db027a46e40cd81b103d2078c09f8127038a50840358dc305d906c61ed83a6827b009c097842d0c9a41f4389813c83370e9c0f481e3027e0cbc59b8b350eba2cea09ec193095d049e5b78bd3166a2d0c5c683a3149a049c3a08e96825f00340138913054e0e64081c95b27fa423a047c5b11f89020e24d92fb291d01ae34e8e151f5a52e46cc4069a9b601a417e82f480d32e5c1798b78804f02c4006806b122a009c034808f0106034636f83a6810701a4013806b0106023c06840ed942251c2068c1ed001a24540e28f9501a20594621408faa9e06042f98661051a023a041c00d00d6245401382a70cc2) (q (ReplayFast.packedGroup 6 0x47ac15283210e5a38ec25b8059252a11dc9ec84f1262e2584a1f885910ba4c842098feb0f2a1a54930918700f90c8619084851f2e4f642a884f1276621647f593891c910c862428511157a4f642fb84fb07690c7603985150a222752189c2ad02ea02ca17ec17d26310af602c8037021a01f44a781d68523154488e427f8b7a04344fe841323fa1e6c421879d0f2a1e647f5803d00b212dca68807d26420b047fe41c78e3e12ba0ddc0cd008a155c0a587e115be3c4c0e3905c80ff01fc2e581ba84b71a6ca7b82c7111e1fe451542078e5a07462f29177033e20b42509228833f48348bb4141a29e21f209ed03b006104ae25982bc825345946f240e9801a3efa05bc0cd013203a40948207016e1e1208ec4b725be15441d5884081e73fb48b5402d805a01fe35d800d0d7100b609e812b01e60474006807f242607448b2802d057a4c94706413d823a03cc8b2813c825704740798001a2ca000208ec11d04fe3cd408ec11d246a04aa08ec0f3023a003403f8140823b047409592351cbd047605a80f3001a0b8c08e413d827a3f0a095c0f3001a0004870812b0d5205060e282e316f238d41638f5a825703cc00090e1001a0b8c71b811d9ec60b1c34f8b7881e704740798f88823b04ac856811d0d5203cc0958141023a03cc09586a9246a0714702819b1cb505065a3825a823b3d84079c12b02821e0c079812b009a48d408e8ab7038a1a8c6f68e3f033716ec25b92e4823b3e04079c7270256561c0cd86a517a2256c0268ab70d4a2f440e280f305323782079c493246a047414885c5078a03ca0cdc12b0926067c0cd8de28523153427e87330e1e32b496780d0828304ac4cd8140851f20044de84a1261a131a0a0c12b215a0bf40a0829105fa0504147812b246a0bf40a0829f007e07142fe8e3e85fb05047c042ed838a374a0a0c141025648d424982ed05fa367c25b838d01e50bf6176812b092648d40a0829305fa459407984b7096636a217ec2ed0256124c91a8141038a03cc25b8da685db04ac249923502820a6417690ad038a38a425b80f285db00fc4d1419b8d4a0bd457684f10f424b5c44685e11fa90506352819b028104ae0958f8902563ddc7af812b05fa0bb4783873d0d463c1ca3a8f7085db3d7c09582fd05da4cac146923f0e4e1a8c301945f1df90bb63518f710e7a1ca4178425b8e7a3e643958bd0825704ac7af825b05f904ae17e812b1e0e0bb47af43058e7a33fa095cf5f05fa04ac91f806a85db1cf4176412ba47e1aa409542fd9e723dac18282fd1bf50c1617e8f5f00d645947a6803d25650bf66f38f5f00824acc17dd26504010be69568ade85eb058c3938aed06261e7c250948c85e705f474642f1a8fe10ec68442efa0c60f92176c6a70e4e2f420c0c1c51f7d04ae0c082388227155c0669029025615ec07280e91a2e0d6440987bf02250ba625b90fe85cf11bc981893a85a705ac0f942d1887e04fa161c5570aa23a8215ec4b7243d0a6e31f829b0e890ac60368a0085370a34ab342959d7627aa148c1c51e090a3e0e28dec84ff07147be427788fe2a92134c10704c716dc17b425d8b6e1b5c94c425ba47e08e2129d20f10be42a2127c73b251904fe09f88aa849b51fc5aa42498982052211cc1c51f7908be1eb813a829300d40a4422da7c6314447e4227838a3782110c1650e8908060e28f5683f3138c91841ed850a2d5a0f5c6cb0bf507469b893ad207a2b440e8912e83d3124c55e8e93207a2bec028809b00ce27bc858822b200e4894126903b2b1d077e0c2943283a308ac4e741cd8aa205742d9923a8383019469541bf8aa22ef20ddc191178506c60868d04833f0a646f1419b85260a646ea4193890a063e55e93d929ae1754764418d80da148407e88f32aa90606a3f945682cf16f47734155858e19d20a0c2bb16dd04fe3d78352827b00b47af4127a75a44bc9b841259382450c4f041158a6214ec9ec40ed996e1d5465a402d80461d042da869d001a00b44898bd2805b1a740068bc301da2f4c48a802c81db06fc0e7853f0a62334c5fa80df19ed0386298853b08a5036e02083b681a7052c46c912d2169029e280860508e5024ea42874b0e3212ba041d0050a11009e0398741096616d4420806925c620e41608605116a490c23a401192ea1332000c0271f8600040498027002222447064011804e3d340088f970082020c34e84b501c1004600680270b7600443548f69096a4b92049c0271eba009c000800d0126029c7cb8f4d05d616ec0178e7d11b611dc7728f54814f0034000802701263e5c0538f4d01a612d42dd8e7d013205542ab8de51e6e0ab487140d39f0e021408140a79f2e028452680d3052a029c3cd884318c63f32069cf9701a63da434e84b501d9034e0508a4d1f2e3dd4042872b024d024e01394cf1c1a009c00680110d52024c04186a90b7612d402091c727e9024e96c932480230004013800d1e6e3d34042842d0cca16ec6ae93530021020e0068f68804f009c7af406980e61a742da84bf0e82212442092e3112e20e43028aad08ea12844a440278106008c34e8001001a01a43a8948512264d4c01381a1116a024c0e28d58812712fc01d847f27a6178432c408380020034034875126a6068445a806b838a3d22034c0db0045009e3a893530342176a011c00d1ed9004623f80830731) (ReplayFast.packedGroup 6 0xbc175862c82ab412468d80570c0a404489c815481e74a140bf80f281b7055c06d421f9abe08e410f802e84731314011421f807612d423f86a110a5086e8238efc842b026c10a81ab29f2501c89589e68207457c4ea402f805e3ce2077d47f0c8903660e28ef680d30b548f1402f81b213140e2802f00d200349858f5880d3001423f825f000a0e0c06c802f0206224403481c5058608e487781451eaa11fc2d7920480d30e0c06c8005005e040c01d847f284a2264034903f054a02c413d832f01dd01a606c8005020611fc034923706b101a61c180d923ba0b04a12842f00e6507444c8005020611fc25a821b055a43bc4ac80bb043e3e5c034938a843f00ec23f839525de03be0778396843700bc7b541039e5a0e22077c69510a500be0e280d9005e4c2c7ab402f800a0e241c180d9000a11fc4488f2d005e3c1c2168a9901de086c75740ef887a03ba017c00507060364796889108fe040c81f8145073611240174103870603647968891000a00ec23f810328fe4b52081c43d1f2e040c077c8e7214639ca06cce3b070a0e0c00280ef098a003401d847f089203641528ffb1482113206ccefd00b2025c23f843d01b216ec93840ef800a0e141c4800500761314006838308fe0e2c25b803b00b2071423f8449098a51fc77e843b089e4b541e4821f04ee2e84412826d04ca125c7f58511144e49845db80ef07f60d0a13bc03b08fe11242f2901d25aa3fec13b82a902d200be0178f9684ef12dc01d847f10521f2c422947b04ed0e16002838507190e6e2d789b6871b39ac23f91be871311fc12fc25f1d890e160028383070a00ec23f8f6b055a0e221c2c03b08fe0e1477e838b854a0e267fd90a8870b12dc01d847f0bca1a8c9e94383800a52e46f34359a7163f32105c3830415064e3188192857b01442428181057a2af2076c0ed0eae1d7465d4331869e513a197c4b522cd0c8e14e91ba8393101c05d402783921a74013432195c64b22166c62920f20b32184c4851dc900160028f38851f057c147413d9fd604f2002c0051abd0af657185f70f1d09fe13f82bc827b061409e8290839716bc6c841c782fe1b8a09ec66724a900167a7813d000902060e5808082d71c740e340198be2006205dc38b0e3a02ea03bc48500ee267209ec20102d604f434c80510cc602bc0a28485057a4f6427887451ec90ba66e0817b1671060624287d082d705ac6f386630402060415ec485133a53f468d41819eca1a640c0416b8402379c34e8f6b02d6060625a8edc82d70e847b2413da14e3daa00cd0d9118d00167a78005057a060409e80191dde46d49bf8fcd0f36210c3cc883902d504f62428e1529ae01cc04e805110464f640579135027a22620c0c181057b00149858200851f1c9c35187b28317003411c401980323db20b5c4b30b5e15442654081896616bc9e0401982d600644118de6803313140b58019117246248f2930b001a02d404e8de7207a2d1c57d828d028a07740ed818b010216bc7ab847d094e3d0c3968ce1051e1d94683418b9202414c82b845a82d722e40cb9189261605ac01a81c51f6e3a8c259844682d7071498584c506b100167a782bd1eda001400cc4c5001a3daa002c019000a00d477e829f0bf900660028019006a131400681c500b20c247de81c5098a00341908fcb0b5e15440b580bf1f3105ae262800d038a0c847e5818b1d6205ac0be816305d10c8613f8fbc86130c2425b8f650b5e1a8c9724309838a09fc7ab4005800a379a0b5c16b064217bc2fb887b06120e14a564321890a294a15ecf4f0032001415e8e6b038a36ac72c803504fe398c259816308c109fe242860f0b8a144468d84990c1a045c34892808033001400c82bd06620c8413f8059038a381c0869149065d0c8613f84c5052b00347094019800a38ec00c8eef096e385401a815d08c100660028e3b038a0064762827f1c05006600c827f1d89006600c8dc7006e12dc2de810d02b64a5423b83f900b2442c25b8841108a212c7f587950fb6289c930807d03ae05f4160826108260c8c6dd8e0d0abe144440a8d1a803352ec6e3400580322bec0a2903d054a18cc8538e3b1eda00147ab81478136121455e93d903d61bdc76483650529006600c83211d8a131424f8389028e24c40068e6506ca396a190c019071a0c8203bcd1b00ee40ba1c6d4bb1d890c861908e6a8713071472e85bd006e043424293d909e250f4896910486430c8476289311cb10c861908e1e86cb12149ec8abd0136346c1ad95068643051c04d8e63090a346c1ad8abd2a0e4f6200cc01906421314759800d1d610c8626283211d8a24c47df8359801a3ef21a6ce5d001a396a190c2bd06420cc677784c5001a3bb2190c059006e13142de815b021a442c94a847706420cbe7e883a11f990c8655e93d90dee00347e584fb11f50af62628e6b001a39a200cce7f1d8a00dc8f585bd02b624c408680191e821cb471a8059252a11dc9ec84f1262e50fc198885910ba10541958feb0f2a498403e82470fda0fca00cc10d02b616f401b8321065e1cb400c84b700b24a5423b93d909e24c5ca1f833110b22174431841506563fac3ca87db2612498403e824705790066710832b00320cc60ad8809262d0cbe08691eb090a2af49ec86f709f638c402c91491f2e540c4f48f46864304340ad85bd006e))))) (q (q (q (ReplayFast.packedGroup 6 0x225c41c9495014d01ae002807f00550006762806b0d2a01dc2628005038a00ac006869d00023efa035c19b00d501fe910818c80d73b140158005098a507c016402b80563daa031c5c5241100ae040806b00c6001426294cd005601fc8b2897f1cc61e6c259845c80ff07140318005098a53340158e5880d70014040806300d61314a66802b1c3d01ae00284c5033a00b2031c08100c601fc002806b22ca1a9c03b897f0f36210c068407f831e018e03b8005098a018c042823080c701dc728802b8102001425b802b0316010448f80630b6e0bea031c00505d61314095402b81020014262820100da018c015802d1da6459424681671f0500ae0318201010201fc002806d217a11dc0ce91091d8a041c01582631ec901fe03182010102049c03f800500da12348848107037a01dc0db82f71f4d059e1349108824f018c10080771dbe437c00240638402018c2628005005a020477e8ed323961e6c8b288430d464b747c140638402020409384b7033a010400281c500f251fc77e829f23961e843cc87e51fd620e4762930900563d9486d81850b6e002403192550fc608641ab82730fce417c1fe858f0b1a13842844127824e01fc0408efd007e01dc1dd8fa6824f0204050807718b5029e33980a70b1d020600284c50316533471d812700fe1a8c7b28005038a06147ab80810a020ac2093c07f0316379c00284c50256208c0bb8005098a5334a3f81270376059c2db85510385059e0028ed91c3e16bc92b895d1cdd049e77e947f00ee10ec0bb800500921314a668ee71cc612dc0e28fb700da059c0938bbf08ee022c29984f7175905de00280490faa3d940f4903f02ee051423b839a83d3001402487d51e8606ee77e8193853a13dc0b28206831f001403b84c505d600b476f418d80ee37ea0c5c0771e9d05de1528386828f13dc0dd4127927e467208dc293052e3c5203fc00522ca0802035c06b00ef051c2de8077098a00340bb818b0d52046c050807f04bd046e00281272426046a093c1c5031a049a0bbc00522ca05da0c6c07f031a13140028077001a198c6d681550699049e03f818d00ee198c26281270699020604092de8237001408d822703d2071472c818d83161aa40028177024e01dc0aa818d028e12dca51415593261834036848702aa11ba0c6c077098a01fc14a418b82363ce20bbc07f098a062c03b407f84020014262811b005a4594351807e82ab026c55e93d90bee07e4385878f0319051e2628005023604ae0168ec4824f01dc00289cf0237046c49580048237046c0028201090e01b423790ad0a023b1408ec15d22da499208dc11b294e379a08dc0050236208c13e8077040a0474175804d044e4594158955523ea05dc2908527292637040bd8c5505ae307436d8a651805046e08e8005098a01dc006812709262af46de950b20ae046c47b8f990b9606443958bc6823700142498abd0bc236f481e828d21e605142628077001a542c82b88f70b960644a5b811a824f131403b800d1c2604746fa8005044e45946e3828f1c190476002804d156e080208dd5b11ffe3e5a06bc2ab085a124c4f0812519262b549a5811a811f3ccc7a082c7264d01de1008127000900be14f8efa80574594002cd5f011e00bc002802b006a268a015cde70402087c01580771d8a035c7a18e3b096e09fc23c822c80ef035c81e828d00ee3d942db811c80ef0d9403b40d780ee023c3188953263e051a068d2dd1f4d00ae0178f4f01a201cc0288077013600ac44889f3207a0d242428181157a035c095402b81a201cc0288077013600ac24282bd157a4a0c0ba80fd276204ae1128030823b023c01780050d4e08e47a1402b81a201cc03b809b1e0612140158abd250603f4479402b9e060abc03980510136023c01780050d4e4dfc2428181157a4f64966928329ae0c842fb922d0a2a147429080fd120227ac0ff89050e3e0f8c60788b523e200aa068c193011d01de10080d100ee07b40178005011e1a9c7288059058e04748e88fa708ee055203bc0d100a2121422b80770256063c13b892d053616ec13d822d1f2d0a6e2dd822d1f3509de14d827681a313140478631005e001417580d1043d07b60178fac831f13140478631005e001417586b70d4e07b2068c0730d6e026c028937f090a115422b818f2506535c916851d206240bc1738093116a0d1c4488f032692034214dd3d909e200bc002808f0d4e2bec0a2874484f74f642788abd0bc2023c01780050d4e16bc14d427782564f642788abd0bc200bc002808f207a2bec146814504ee400431f88851fd62bdc2de8e1c84ef023c01780050d4e3bac2de93808057146401542398f02057c4de422d811e00bc00286a7248a210c4df88f90459088603d8b0a811f023c10041cb8abe12ba047c32f011e09dc1a18309098a00341618051274612149ec84f11aba08846aa408f84ee023caa0827a811f09dc11c83430396131400682c3011d0d0e1d0827a811f00bc0028d251a3a023c6a5432f84ee365a184c27704f50b0e01780050d42366213dc02f1aad09de7b5802f000a0bac11c84c5001a0b8c10f8485219255441428b4d04db38ec132c2c71ed908e611c8f6a84bf384c7e584b325c908e6017800505d6087c262800d0611087e0178f4e83db0bacaa881ec805f357c017821f1c560eb210fc21f098a) (ReplayFast.packedGroup 6 0x54430f80b70fba07ec8444109a2ea2b2487c810919b5060e23d84bd007604347a291af0f261e440c187cb1fd620c4227844d1592485462785e3103907462ab925083870a64179412982523d920c8c5bf054904a603f800909ee04a42e484d508ee42a4415901f21e904a610b8ec48013357c0048fab0012064409481c329e63dda0e1c08f092a37ec87992f309ae0fbc97981bd21e64cd452e8f3083230024619808e82534f3c047406d898206142d985511dae4612004c00901ba01b47b5815712fe1e7c80f84f722c103f66958f64801300240f8406d80fe00246f38c3300da43cc0a289a719463bb427b8f8901fa3ee40c282bd244503f6032896680db01fc6f38c3300da03764d38ec480db4bcc14684951946135c26a86950b5a3ce4036947f1eca4c7c0ef8f4280db2bfc25081c28023019425e94b101b500260048d57001200446cb4009801201b41c38009281e1404245806d002245944d38eed2ac63f2a008c0dd00da51fc77e829f0f110026068808f0256037421d806d001251fc0508011053e270a004c0dd00da067401e8077033a4594a3f897f02ae1e843cc90730fca3fac008829f01020d6488180df00120862036c06d025235f403681291b2e0374a3f80dd00da04a41c18d4709124dec1c180fd1ad60a4c27b815b0e4e074207ecd3902b613dc1b2406d81ba0344047843b01fa1234002860f00da012480440fd825651fc246860f270e080c07e923f000903f600288f50562459403680490062476c07e895d0316064439e872919f5037606e8d5e85e71a9417a40dd80fe03741798387a81e269c8b2850109163d34ab18ebe85e701fc4d3916509163b144fb8f6482970614a1c40dd81ba01fc0948d5709120e0c0a58d490b7e27dc6c985110b86295c68d867b0d0223dc2d482f31a6d052e1c18d531a7612240a5838593ee35720a5c4890a22170c52b8d1b0cf61a0447b85a91a5a05f40a543838b924ada094c38309164aa44d38dbf13ee04a21c1d2a91bf50d9656f834d90be458206ec0dd279a357a06ec34d01a24594036827d0096123406e9109020e02041acc07702ae25fc0c285b914790d361a693cd104634821a6cdc301a1092e957824b094d0d0e0fc86250d16246c8e642a1a8c60e3c257419b8e5a0a840cd89850f3e128480f881a865f1c9c83743218556473a184cc3919e90c0604f827f12210bee35784d8829b05342ac8ee885ef07e431285930b3212bc26e91828447088c2574149898205246c442f1aa2e3eea176c1f90556435c11891cf0de245ea173c625001a231c9d542d789e20e92161d47f1f4d052e0a59483057b216c0ea42af8abe4ae2152c41f0e4e50fa14dc49f1d110a5e20f80b8852b052c0ae8166851f1a5413c427f8ac2158c97391b884f7435419e86fb08b509de5718a5284e724743d3919e84d305bc90e4263aaa22d3212fc2c70c3a1a6c44f86410eb60c02089c151022502de02180b684bb1124178403f807e3c92103c29d040d034e2ab80d284731b3c3c74231895254f2116cfe50019089e1a39426844b1584953421f9b660032102d01300190806a76800c83ff3fc400641f98d5600320c6c61d1bd104fe21f813f0a9e06320f6c9010e6507a64c3944a838b10fc26180970aae054c4d281bba0c21e647f587df0cda22da0dbd5510f49066e15080a8831f06140bf8db8831b1a6c30e82c700ca22ac98287a90e7e20d493b85a280030004a0a418b80023e520bbc0011a3d059e0008db682bf00046c7413d80023ed2095c0011ec1049e000848081d300046c540db800239ea06cc0011a6103460008d5a814f000479a408f80023d2a040c0011eb901fe0008f5e80ef0004760406b80023d8a020c0011b0500ae0008fb2804f000470040238002350a008c0011df1001670580018046004400084c5000a0bac0168ec501b6062a000c4c5000a0004042802d1da607147be9165004e3e0a008c0050002379ca248200800338ec0208005098a01dc036806b091a4424083916500020044015800d0b820bdc7e640778056071426280e9002301fc0e280050022097468540119e721a7403f85c100ee12dc008407f9d8a00ac2628005005a0104153827d0096511423b907b0d3a494c02b8aa910822d1418d406b808221c40154041898a00ac0068f6d0d3a008c00084b72946000425b802b000a01ac03f825d0082020404789330b7a13344208feb1c3645aa047c25d058e12dc7cb93270fee21249904081800201fc12e8de5008301fc00081c5096e00ac0029165044e01044998081099a21047f5916b02fe39e2040c5bd000101060029165000201ac02081c5096e16f404084cc80ff00040358041037a12dc262807f07521334420813d000201040358f3700ff071425b802b000a45946f688a100924c84014808080d7010400084b700560014035804900fe0b1c12e80d900da459424685bd2b424c847398849109600a43fb87db1f2e10640af8303224e075a035c00505da4594035408190921fdc047407f80823bc2035c0011b9a09746eb4023898a008c015404180d6000403b8201000a459402084b70d7e3d9203bc005283e00aa035c02b098a003403b8f53000201ac03f84b7007e071403b80051e92459435f8f4c80ff00040e284b700ee001478b806d22ca123478c85b7030a4b743a088491082)) (q (ReplayFast.packedGroup 6 0x16b49b18551005e01b401a80a30f3e407c2bb84f108a604d4776406d82aa54e491e402f8aa21abc26985ad007a0cba014c0010006123c35784d30b5a4d8c011802f005201048da879f0fb20186ab793188083071c699402f8006123c04f8029005e010409a8fca8083123c35784d30b5a115c229803309e213ec27e91b30f3e407c030402f8006123c014809f0d5e134c2d68041236a1e7c80f806d08aa114c02985e1005e1c9c321406d89e213ec27e80618aee153c0714041a6c63572014c0030d5e545c03084f10f32115401991b28047000c000848f00460104040806d27b213ec01481511cdd00a600193d909e22af40288019010600a41334083828a000c9d8828d0bc2020c761402980523b1a020c023010201b47738003000204f4737848f00820afca2a885927b213ec27885b121ea15f439585591a92036469e413d8006000424793d909fa13ec55e809b027a3b444f48019095e3ba42a785630e4e1a9413b827905263ae209ec0030002123c09e81ff1dd9055609a8d48827b000c2478abd0bc255f4430888d027a05b47698ebd1fa904f6001848f27b22af42f084f127620a34041cdc91da501b66df802382b6008c0018001091e4dec04193d9008213c427d806d01d20a6c57d817501b204f424f8eac827b04340c840e99ad234cc2df841f02fe1f0c814406d80060004247804100d9036604d862503f20ad411191ce80db123c0364083804602d40d9818f187d0106028809b21e608b40ba931f2a16238c3f8402382b6000c000848f0082008c0408e0d0006000424793d909f62af404180d900b2123c9ec84fd09f62af42df80e9026b189446340e9813e3e144f4841f006e043425781d70ac61f5c13b8381267d036600c8d928107000c55e85e127b213c431880030e4e4584430888d010610dc4aa8a1a810705b49d8828d1faa3cda040c0010006123c9bd40238006008c9bd806da7b213c40c29075227e216443193730fb607549254023800601b40ff84d700460204278845508a6014c82a82850b9a0d043938b5a80db027c00186af00da020431290cf0ac2158c00c82ed26ea114a040c2171a4501b603088592af901867f5883900da0a42020c0030002027c24793ab074a4d8c17380411bca135ca9b90f325e625bc2998091266a0fbc1158f972696542c2578135084d01060c2800300024eac1d284f126c6013404f848f016a008ca9b90f325e625bc299933512aa3c440488b3d045606e44d940238b6615440c2913f0aee019442c886326e61f6c0ea8dec800301dc040800100460614260815720060342011cec50002055c040800d0082008c0e0813c8047070401140418006124cab282b08047545c2d98551030a130401e91fd1a5613e427a906f0f32002c030872510723694604861f010500060008077042e0202000c0030082121406c8177004603a402893d9157a056c2608185030213c427e907510b23f9c41c8001181214041da40d9801a000c9c3800502aa53c2020c00d000606240bb802302be03a402089510316254ca8c80d8831300140018e931d8a13c40ad8081227e0194015418783ce08120c1cecd1ace09247bd406d8c3601b2094c065097a0a8c7b240db9d7e46d46ab40cd80fe328c6af40038006003406d8003001a07e49ad80cd1dbe04a406682171f4d04a60018129019a00340fc8a57092a060caa48d3e8307000c00680cd03f204a452b84950b864cec6bb8065097a2424a588d2e8253000c00681f926b60334001800d030604a424a84891aed060e0668003001a07e431284bd00ca04a423b8495067e35ec69f873f220606142a885b3267104a60ff800282230a9c13f40cd800600340fc935b1d8a000c06681ff08ee456a066c0cd000600340fc935a821311dc2d68e80819b000c00680cd01b7170c10040cd8006003406681ff08ee12542448d8522c63502066c00303f218940ff847721a2209485440a5ab123d12001cf4f00063daa00ec47b1f7900261a6844c8007000c00e819d037a04a405285c3001213dc87690bd016e1784a3f8477019a1444824860f0932004c010807506a2045c9a3854b06de08fa066c1c31ef900760528009000604a403c80b509ee47f485e81630f3e11ec80f801d22c23b82052c009000604a406681bd0b8a02dc01590bd0a2209d424c80a4819b15fc01d80590cc601dc0c190c3021a25fc01584f721da11dc5b4879d0bc251fc82483270f2a08248894003800604a400480cd0706170c0de80b71ead033609480030b86002403c80b5019a0076244904900ea007468d860d0a22170c99d835b0d0219ec2d4950307ea22bc36981230a8a1bb42a540cd819a455405b8ee0819b13dc23d8ee1021a056c17d81911ef9000e09480090212144413a80030b8a264424c80a5215220ac80f84f701b6155c0a887270af502964c885c50a2211dc82480db022e441c2ab81510a8a152c9a3905106de444c393947f0149000e06684f70076016423b9049000a01dc086815b0e4e16fc0c89161287e029c42e841d0f2a1ed4414818b00fa000c56f82a904c22624ab64109801204a403c949b019a17140159155016d03368aa8076816f11ec85488251062485428084bd105e1e5c41587b70076016404b843d1fce3fac27b857f257245d4564845f19b60424920854f0312061c1238111019a) (q (ReplayFast.packedGroup 6 0x3a7c09f8e9880833eac2ab8f5305a23e7a01fc2eb016a02c414282e31862098c6ab403d82d2486c4bd40259472075200cd15d0009005605a826d1e71004601280d510f60bfa002c5512779000e03f8003091200649628015000200fc002807f0032000c24492c50022018401e81711af500fe03f80190006122496280110002018401e81711b290046008807f000600ae24492c480330184001807f0916503c280811c802b004403f800309120e14030401180560182002c07f0006122422080050a3a1352002c00300fe110428886ef0a1e1404244806102ae001405084552576004c00a880b205e0d1caab8093007e043400882cd0be20064382817304462f845ef875517b9004603f80030912115402980110b5a01640ab810d22163d9201fc07f0006122422a8053257601dc01f8019008101deab1800280eb16e440c403f9b2600fc6a7406b891e00b2001c00300c30014762402b80b203f2001c0610afe015c261807500d60bac0018157007a46cc3cc879d0f463fac41887950f6a4c247ab806515920b241658077021a01f401585530aaa020c5b48357101a1f7442b87030a0e09c4232832d2951020e2aa8553021a13e42b389fd06ba203442b86c50a0e181c232402b85960b242618065087e025c41f86230c4219b4232802b09ea13e484a402b807a2da4072802b06ae033c370824280ef15fc03b803d23661e647f58ac9059245d4041810f0b0e20dc09340838afe01dc01e91b30f32020c04b879f0fb21e8c0e3807f0986055c05e84f109ea0e9422a8453002a014c068854f013e15a42b384af0bae170c52b853722621be466840d1887e51a441f861b03960fd41b68d36817b15fc03b803d23661e6441884c300ca025c21f8feb15924c243cf87d90f3a1ed43d1815716d20394067809f005620fc38486e10c4219b4439919908c9027e7f58ac905960b2441884c300ca10fc984857f0942155404f84650a02141c92088570b5a20341aa81d6813f181c093883705ca0ca43fe4077807a46cc3cc8feb15920b2c16488310986019404b843f26121e8c948922b0cda181c41f85530aaa141c427885710e601dc4064083891e01fa030c057007a020c8d987991eaa20e47f584c300c1020e01e812880eb000c7a7406b800601d47a4807500d6000c032803d23661e647f590111e6101de08784f906522da203ac07f2ac201d4032806b098600f48d982a30f323fac8088f3680eb01ac002803d00da46cc03a879903063fac57b95731b0901d603f83a509e201b4a8b8f5480db558403f406b8002000c03f806b1f4255847dd82f105ae0522035c03d23661e647f58ac90002000c05a8c31007a12f403282a300fe55847b4400380d6000c77e84f723923daa001c003217a11dc27b90ed0bc201b441d400380063ce2036cff904fa444c04883271b8901ae035800300fe42f423b8f651e721ac452b406b92fe1e7c80f9222800701ac224800304c901ae035897f0f323fac564844900063efa035c97f0f323fac8b5817d01e655cc45582c715ee130c4bf87a1112e01fc6ac8f551cf212542e1855f14ae027c0e585a70d2a186ca0840618b6615440c282910cde4612002c00500fd015e0008f6c806755f47cb402d80a61f4413b40058b9213542478003006611dc002803d0b9212247cf8fad005a47f40e28799055e3a72019c477217900b626180971f3e3e9c21f816323fa15440dd4005800a269c6af402b82c64e7a002c0d1005a00cc0508057031605840158005092604144b286bd024a2aa4090890102f20a84490402b8056023a02bc0330056023c06b802c806701fc4d3802b0066123c6be40338066015c6cb8163012e18742e4957d10b24adc25c8d8680af00046cc4033a6263642015c02f0056067401990bd2806057a019d0bd005611dc01986b126c900ce01780d0805700bc6b5802b058e00bc261803301a212240b187b10f421e6444b8feb017a015c40590490c0a0d8c6ae4033805600bc6ac8163298222aa017c9a700fd00ae01584490006269c035402b8892000c6cc40298d3e3f3a013c3c7280e05ca000c0030002008ea8d807e8023123c22a84530a9a151400981eb0dd61c1456d83491016146a002cb910059000600180012ac201dc006812b002253cc0024011805e029a002c0010006558403b800d0002000c0028011004600cc01584851a364f64a868abc8047004400280b500460004001802702ce0a544ce817f00ea00a2008c005002100ce00185e715f5001604f802f001a0004001800512a640f447b835b0c560ae4550850d1929008e0009165005600440008023000500be001800100fe123c3578a56805305dc0b9810d16162c6c45781228047124c026809f11ee11541ad91448003008c05094df1d8a000c0008023005200bc01985bf23fa01b43cf84f10fb20e9403080e880db48f42ab8e7c806700bc011802900060004247803303fe13542d6806d1b263e14040c10d083e27f2036d4f31f0500ce04f8003074a13c427d84fd0b7e27a4493923c805f008c01480030002123c260951709e20e9422a8033054646cc3cc879f26e61f640a5924a8053008c0018001091e4d8c35784d30b5a00a40178e6f0aae01b46a2803d017e41bc7cb87230e4e0c840a6406d9cde228c162402f80523b9c01180290002000c24786af09a6) (ReplayFast.packedGroup 6 0x221c4b48f710b92170c21b8f97012e1d04640841f1db1025e6ba8f8f1db6010c78a4083855a1ac432d907d0cb901de2a78001299e531496393a3028a05b40098565018605f42c984d5202e11dc03b94771eed01de26a847700ee13540589017050a11dc04185bf2409020e6be95510b7e2d4a03bc17d00cb39bc4fc8ede80c7026c00084af043e080403194cf258e4e8c0b680130aca0bdc06140638402026c25780630b861592031c001043e07fc23b8201016223dc46188911f2e14f414288871db22c348b18d708087056c27b922310ba1e543da804280b307e431282b5056649fc86a865880af2fb45f2866917cd010e021826b021a45f40074049897e154439387410b12219c4df88f9291643d2023c6cb28b900fe21b8851033100a6a8a94188003000471d401583ea07bc2158178801f00dc067400b834655242e3931327e2565caac82e128d614ac0314009936a019c879804903b2108c04440058d2e0562001cdfb08f6380a000c0030016208c77e807f0006015c00a800100a2123c9ec845715f613c42f08145017a01fc000956100090006000807f002a00240078ca3258a11dc7d591551b2d003e0048005800a00047e54009800a000c03f800b1046015c00a800f0b86328c96292b708ee00246be8f9f226e029474e4009808e00540ad84f70011003e30e82c31f4e1a5c39382f8800b005410b8015030a01fc02b84c3000a123c02c80010016000c0028015037a36f4435873d104609ec0c280571f320cac6b087410e56046466a841118d5001600a815b030a154400080570986001443389bf244628bc7a8400180fe000c00580570986025c91090a7055a43bc3588145202e16b40008551001e438c6be400f842e0052000c0150006002c03f82ad001e405c358939d0a7a1984853882309de1bac00090670cba5214014810d162e2c543aa8b18801f01fc001800b000200540de80b5001d00a603f80030016419c9108d90801f1ac487782ad2442208c07a83d7001e0c7c1b88d130869003e9cd84010869002e041807f0b863ce402b800f11561ea441a87950f4e1f2c0058003019a01940148077007611ec01f921508be1e940db844d0bc214040838261056608ec278917080ef015c1638015037a574474e85bf01710196066807f0006026c2e18f3900ae005400788ab0f561f643d4883500ca0b1c00081cb0abe01dc30d8501252211dc52b8695260a1cfc2d385bf05f9003e7ab807f0106170c02b8f39058e005400080030136144403b800f1cfd020e05b8f648053123c041400b802a3ce405b805700060354014825b00163e5c0568e7d12de3572056cf3900ae2bdc3d488350f2a1eb443287f70f4e23e407387f30d360b1c00a80b7083e512c3bf83030b9e1b641378701114a22b4855905f10ee4b442f482d1242a117c2a980f10a0d00a606a80571e720b1c00a80b70002000c014841f01ae364c57b87ad0f561fdc3ec950506060a341358f27009e02b40a2810d1005035e02b8f39058e02dc001807f25e64aa41468c6d1f71035603f800101a3170c35a84d8819f043407240bd83d2458205bc015030a015c2618f3922d61eac4348004814b005403f85c30abe029203bc1cb0abe12942d1803d8aba1c5c257401580ee357c001807f1d8a00f400a80b71ed63ce441182691dfa02f47cb819306561cb47d38051091e115c13d9057170902f6001807f10463bf40008383017a0a743968551032605947ab80cf1f5a123c1478c22819f1874001807f017a208c77e8193053a1cb42a8809728d22214320869518463d3a05ec00304d23d0a05bc07f281a3ce200ac00300ee0bac05b8f6b01623bf41358001016a0a141718015169902de001807f1d8a0e0c01e8001016e02f482580b302de05a408d80cf0e5a2dcc93f8b6106563bf2067cf1501aa034205ec00300fe0e0c01e8001017a033c06880d71f260354806821281af2d1c7ad900d1ea503567c995191d2d03460018fbb1f2e40345a38f52819f02f4001803d000203447e68001019d0346396826b02d205941958b39163a0cdc59140bd800600f400080bd1ed23bf40278acb019f053c74140bd800625e478040b780062bdc3f987a70f5a23e43fb8897016e0a3412f40b7a0963bf204fcd471dc211ec76f40838136014485d407781ba01fa02cc05900db20e400240618d2e16fc182405990b22214a258fc121e901062ab91412905003e2df82968017010400584c3001e01062ab861d098609cc1a980070f924632007c00f0f8d00fe23d844e807b01fc01f85c50002269c001838300824c4c23b803d00b200ec0de90a9104a20bc7f5879715ee336c7df83d1016e229a02ccd35215220ac80f87b7104a3f9c02284f72b02044c7404041807a4c4c23b95490082016480b8f3c80b31ad427b8269104601647cc8e971dfa1c9c2ab8151033d016627b958102ca3ad41038e74808300f498984772a92010402c9017299e3dc4ac08e8a80b33ac4ac08f9904d21ad2020c4c3262611dc30e837f0c3a130c01e931308ee552404d843d012e42a441288310fbe153c75192750a0216942d181a50cf9000e0018de6807f01b401f80031bf500fe04789a70b8a00041c1803d007e010480b8f7680833eac74e85571f5a025c7cf94691eee221413488231f1a0c8c77e403fa62611dc01f8fab0082)))) (q (q (ReplayFast.packedGroup 6 0x33c02b803b044e0d44074810317fe0d8424491dd23e2140418583110d921b3439995350222371c7068e151bf61c9c2dc804919e504460888727016d044664e829f0435040e0008057044e03440678a4506a203a417d8109010a357c0888003012a040c089c47b1f7e128c7db41118002015c11380d1019e29141a880e902120bec0878dc71c1a458c6fd410f8002021404a90bd0207036c7d38f9f037e3eb2030c00100ae089c068835101d20bec26d8477148a033c01d810f0e4e044485e810300c23eb2088c7271b8e018470a410f8002015c0848a4501a20bec3a8933b044e0d4407480851abe10a408c85b10765042600081ab280e170ca7a89e70e360b64a9740e98002065c2e48894819f00ec7b540bf8002089c357930b05b2279c9bc86150d9a18ac9dd40a980020f1c006406f89b216b40674057800201bc0d380c28077000404e86b10212069c833803b0556065c9ce9017044e148c297822500ae020c214836b21ae4f94488813101d20f82041ca6b0001015e00082270d62042401d8acf14d500ee0008109032e05f4833939d0d62087c0428d5f29de123c08781110106186c7a7803b1eca4e74247847722c6015a01dc03b023a383201dc03b012a4ed405487991eae12e47b24083800204240cb9017273a021411380d10d62419c247821f29de043c0d3808f0226482c088835106e205f423b85ad1abe0054041854f026200dc08c811b1bf602fc7c6411b823604766fa8e150e56006208dcefd276a095c2f0820e823338347738fa7232e3eda047c0010ac6023a089c001013a419c10f901701261ac4082939c803312fc00c880e822305148778dc0821f00041539017273a148c29782250212069c35880d1044e04449618015064a18a490592e70475042600090670186007c084800d027600040618013229a405c2e4817a8213000404e821f0d62030c049801f13ce042415594290cc20f049eb830d04810426000809d043e1ac40618093273a405c00f8101020b14ec1cc4101878608ba068c00105aa06a44f34063857632a45fe40598002002c066805900c64a8c2e1956119464c6c6af828501a210ec5a98b550b7e0c1a031c00100c602146af800b1b7a170c96284d908ee041c0ba82a9204a004c061817d00ca042473f40d1aaa23b4caa8810480c7034402cc09d00020334005806d02020e4c0ba8063086e0a8405780b3084e004c02c40cd819a562a083c1070001042e4fc8faa8213416c7a74107815e419405941059eee3a2c7be847b20b50336000800b0199040e85e8ede819b03342f340d389ae042426c40b58b7e034a02cc059016a0cd2080c00100160854036839302ea02bc05980130c9e195406180150b26136207ec0cd000103d60058ec481e70aa43e7409d813a000202dc10b00b5026e04e80c3206629ac16d809a81e3065c16940e9881204e40da40e38d8e51ca063d38523ba110424180e317f102ee0b58390811f18a400a4045972a4cd45974023813a092c118860d27e60d82010c9012035005604e84ae801b02ec0d4840713cd002e0008f2d00fe002c0118015001a023a00ac0c70abe46a40108013231243840d185c709b213549f882010d2a5564295847713e607d400a842b204a0a3415c92db0bc23d3c0228f6b0076113c416888d1aa1011630c8d970c8a22244148045089d031e0d180e90b8e031c26c40e9921a023e8c48463011d039e374873281cb076c60740e3a56e54d428e845281bb12a49018197003e279c0a184072251036603988992506538408084de81af0d3c03787b881ab43bc8a681dd1921033e3a08697018103360d5940729f207244f340178e9a06bc00b40c197922ea42688bd2817b4cbc810924c817304344fe40b7856e329c3b38cbe816b0d1c3dc40ad80fe4e0c24794fb207901b60048051274601b204dd15f018227543dc812d04aa00c2036c009031640f4036818b2322002204bc40f094d01b63299382801300247a18629056a1cbc32f80b127d1018e000821527920c4a004c0091e85015e2a890ef0d62405c9ce814526b616b423b92051dbd005e20789e68013000403f80b10012189c31294cf258e4e8c0b6801320665384061817d002e27543a98349069e03dc8af86b1202e4e748f784770b5a4b1c0b68145298a533c15a8631050e0c9429d83d723be19842f08065064a104c03180571d5e051c7d4405780ae26040a38d7a80af043402b406388ee018c04b84bf021a074c03687d2812f458c6be406388ee018c8b18e9e80c711dc4fc8fac802f01fc00093a3002640cc00492c702da4d44833801680af015c1dc80630cd21d745f9406397ee2fbc53e8bf0802f00049d1801320661894a7094cf056a02c4254809b0f720d1c03180170c9219f42b983e3067603aa00bc0012746004c0618017056a136426b86610b2e1cc4297918e80c7000431293a300261ee41a380c3299e0ad4058864d210a26341f1400980fe026c257800907ea1b2c368856100c63d0a03bc7b900de06d460d40638002533c9d1801313aa0d3c03b86b100c501de15a80b10bfe196a031c1f90f71002604d84af00c601dc00089b121e6488403389c700120504098810280ef026c257806300ee02c40418285110e025c05284371db225542df8c7a814b0004448800b0ac9025e058809b095e018c03b8083050a) (ReplayFast.packedGroup 6 0x13403383a509aa14cc04540038002000c03f80690b92089c020897d112a05f400280090b623a32004c003001201040ce807f281a01d2020c07f0006546c7a7400580021acc001c07f013a000400480a1000602146af8073008200148c88a45091e4dec04986b10c2e0b3c0b98b33167601843388b21061e00e407c85332abe2752030cfd1000202146af8009000602841678035012a028c3cc80bd1f7e12e47e6400580ca010400180730012028400182cf00c21e7c80f80051f4e55f47d54005801201bc0028fb680df0024002957d1f79019600180731eae4e7423b8ec5000202146af805f00c2525c3ce4061800200240508003059e02143d880da80835584000807f20ce4a8c0328041000a0022020c00100c201fc83392a300ca3b7c00490671f5610fc04a80031f5a3a7430e84bb008101967cf8fbd0012000c7518ee100ca1e7c80f81d080cb4a140044061a63601fa004c00100c2002410f8e13000201fc0048a81002651f40374049810e31042c28c5e801301240048e0d00fe419c00480611c25002603f80090092018400180591ecd0026000800300110126000807f0006379c0248009a02e02b400490ef01aa0e4c0ba40499bce01fc030806509b21354024847702fa123c085807580063ac2032c0010132379c0308003010a357c2d68065020e01240a281dd1b7a3eac00e89b680cb00046f3807f00c2000c03a80650186004c9ad806e80eb3ad48c880d31f5d01960be807f09ae11dc0308003097e4d6c8c8806500ea3ac204ccde700fe0264a7780011132000c08384d103ba036204cd2b700fd018603f80612a360274000807f00c201a4318947d0016089c00180b50ea202fc188830b0132208c1348107009202ec39e81dd12fa3d0c318843b0e52066405b8bc706de0a7419c947f1de9026605f807f00c251f40c682c10016000c6fd8dbb087a026470a856b1c1902fe00080b52066004c06780cb062a409405f40cf8002018403482270359032e000807f13ce0184005947d016a1a5400180851abe0c6c14680bf104609a4083803707de0d9c0a284d508ee032ca3f959b1ffe3da2065c631188a3d342d88bc6817f02fc03080cb03ee0514000807f00c251f400589e702fa1c9c70680191c29032e03f85c900c1031e184876119b902fe000806100d2089c08b406980d2000205ac07f26b60182039c001063a0d82030c0611bcd01be00180f3204901860018dbd0002000c0428d5f1d8a39fc05a8f4e80770004039899d090a505c1a4911e80672264000402d800214bca9d4029806a00a2002c001010a31a46af400380fe02740008057007603440428109000621ac44884a70e7a0014091828b06f603aa002c001013a000c43588911046042406780570076034425387270e7a00b49c180c708ee00cc26c80bf0a7601bc76f8061000a3e5a037d47f04ba34343ae8d1080c302740688003021200ec02b886b005a4e0c06384770066136405f80cf094e01bc7d64033800200ec001886b0e7a003444888230212033c04286950d5e041c02481450262005430d80e3067a00cc14680608067357c01b87270c822a244458edf203e4934019800585863ea40028f18818f0004001803b10d61cf40678727001a208c084937b09ae1a540838145009204c400a861b01c60cf4063828d062e1904445901f084e00ca063c00109ae0186812801320660c440cc8f428093000406189e700260c2c812402d8002208c113843b21aa291481e9191022a0c5c18a837d06a1000e000803b00062ffc98582270c261b24366873323ba40c42449303018e01241b08527113201cc2e480cf00c2537c01640618e4e0ba2016c001013a015c11380d106a202146af8429208e0154018812d026e0bbc01c40038092172408480cf0076034407480bf005a14ec29f83790196051400180010b9216b40428d5f00c204640878551240a37ea001c0010076042402485c901d2034405f802d0a7614fc1bc80cb028a033c0428d5f00c204640018727101e044c81080da80c314c429d85ad2322038422a86950bc2014c03040cb800202146af94df00732ca41108b1c805b012408184d10d2a034408480bf0b9216b4067803b0072537c0168efd017a01842f0845309e21c9c2be8861111a3f5c3204061817a1c9c03040bd8c3a3db2030c00100c218f4278888b08a6407c2bc854f0c5e0052016c001009216b40678053005a294c22a85630bc213c400a861b0e4e01862be89870c7900e602481030212034405f875101d217242d680cf00ae00ec39381110bc200e403090470e7a03aa030cefd28fe0944161830701960a7c05e403980021a540428d5f06320c5c21480611dfa51fc12895230072032c0cd4111819e1c9c08180e900ae00ec068811106320c5c030843b0235044602481030212034405f87510222284c0754111819e1c9c08480d1009202fc3a8811119ca34443b08d0c82230004067804902061a5407485c9021200ec0428d5f0e7a411c77e94df02323f5c7ff410381a2012408480bf0ea203a42e480cf00764644081872702220e6408dc42914e104461cc84290e7a0ee431c86971f5a38547e693691f35040e8c8843b25421cf43a892a10e4e537c0bd8c4081d3000402b80d1044e0d42030c001044e0c449058a212065012600080610212034417d8751148a)) (q (ReplayFast.packedGroup 6 0x3ba042d0252b2202ea039c0430176409444980b72aa201745a5404580b20112021c07f010a0a340019025209602cc44980b700860a4c779816f02da3bd475b807322a63bda021c085051a409444980b70166412c0018eff1ea225dc0b78eed002a010c7b340859bce3dac14c80b6808f014c03380590096011c04b407d80b2135203cc09d028501be1b5822926b900f61a480fb01ee03fc01e821d026d01ae02b80c506a101a61a3834501a1019e029809480cb04ac0314047808a0ddc023405580f2015202fc0790159017603c80a2808f011c6af4045808a357a01ec03d1abd016e0488d5e80b312546af402f805e357a025c04b1abd014e0338d5e80a3195c1804027804e05ea00bc01701250036006813c809f084400740078c9a001a023c06701150116033808c807b019c044403b86e2030a016c0c901d500ae24481068053175c2fc4017807a005a010c5910b3203cc04c401581fa0162007c0bd0006029a004c1f9239d001e2eb928c800b4c7c02780b12096562c00180cd000a001c119824f02ea015c074800300f2027c05480090dd617e42eb80d30262003c1a28704801f003c04c811100061bac2fc85d7008e146c03c809f01a204fc342801509a2109c2c08f96802b47645d3400f82360dd4065400981920022003c04f01d201e40018005013e4c7c06680b12096003c00381252a56013406b8008800f01e4066931f2b1605d4007804f01d2000c002809f0162412c003800906be01948898097012a04c4069867f1edd002601f82410b3a01a42688ba923b2031a003d31f01910016ac5931f019a003c00a8079001e412c98f8005024a54ac02680d700110016ac5904b01624c7c0028006802b05d402b807902460a2c1bd8008801f4c7c058873c801300fc075400789b2135c29d803f01c21cf41204005828a00fc0708135010a13440228b9d0eb22e6a001c009000a357c03781bd000640f457d80ed091e291400393d90a66038498f8084800f014400a84548007379c050806f037a537c001956100a6123c22a84f1001217d403780051abe043403780051abe00a406a81911f95000e0028d5f0006554405b4003816e002400185f500de00146af85e103623bf2001c06f000a357c01a8003236604343ce80070f2a3ef402f807c800f00ac037800302ae00146af803500121784682800f1e4e46cc2a885b30f3a1e7c83780b90f2a1ed43ec805b00fa3fdc003805d0415003e004848f021617540a0850f004201bc0de800500a617dc03592ab0a3e00b429084d32a6a040c0078beb17c61dac5f4400fa772049411c803a800700146af88bd0f3a1ed43ca806f0012178401a848f02ae04340d8807d000e003c278845500a63bf2000c0010006026a078c0f1000101de00180770001027604e816a801b00340004017802e0002022c0030089051e00187b90001050ea00800081bb0374000402380460002052c0030149008604e802082830834000403d813a00f2013c027000104fe04e824a827b0274150413b813a088a09cc00328d504de04e80031365024e04e8092826b000c4aa412d8006251a095c00313e904a60018df2824f0274488412580061fea090c09d0cf9047600183cc8237550c0004119813a0fd207fc09d01fd04569018000822724340004111ab2e0002087c9f3000103e607c80008217535c0004109a9c20002083c0031dca0002081c8b5000103ce04e868681db000c53040e9a04e0002071c89100010386001933481b7027448040c5818a000206cca0f0001035e001895e80e301c400040d580063e0a069c09d095d034600182e0819f0b7400040cb800610c2064c003086d030e0018438817f000c21940bd80063dda05dc003057102de0018f38814f000c05340b580060a0a056c0030511019e03380008147000c1424031813a00c204cc9e70001025e0618000812b40cc000408f832e0002043c1a100010216001895500eb2c445c9807b16a1005600080090dee135c29b801509ca02b482a807500b2159203ac00315f640f40569332800b1244002406faa363b12031c0010006018a032c001000608fc88981fd0f71018e5608a170f710186000800301ad013600080710a0901060018347069610e201fc09d0002211c04b89e68013027400080032756546c247938314a6115c229801309fa13ec020800903da013447d943b02e60b3c15d809d00060a146af8ca90176018c0328061110e496c01f404d80020274001848f08a613f400481ed08ae004c529938319520aec02680e12066025c12c404d813a000c000848f14a64eac020951b2706114c22b801309fa13ec0048ca9057601bc14281ed1fea357c4f48015009a05cc1678565182a019460c87190a7225c2026c001013a000c4f482850dea21ec96685df21260324026813100c256946e0803f110e2ff2037c001013a07b427884d30a6214cc03a86f5094e03b40378cb9196618dc65f40758006357c0b982cf050a0192037ceed1c2607347e5406980d21dac3af877919e101a603487670ee63462034cced0eb233ba032cbfd182201ec5ed406180060f9c9e183e8809b02740b58139135a1b4a020c003091e135c35a80098002000c2478453148a00b429984d708ae004c81984fb09fa3fd452993832a364eac6af828521265394a6f803902e6023c36940058002) (q (ReplayFast.packedGroup 6 0x79c32380d2800f0004146800d0086001c03880c5009a00640fe801500c500660038347211e007c020807f009a0d3c000801700320a34006904b009602dc3608399047a13440558dc6802b036c4c192e712da049a003c07f0002010c06d828d001a008c1a08003000e1bc400b801f25ce0144010811900ee046c00a4023840a017c0a34021840a07e408980730c4a008a00cc01f003202dc0408ec4803301fc023800d803e000403f80030042003c0138053012e05f476280b7001a057401287b0801b02dc0008021003e3b142df802700fe010c3918059001a07fc00c8de8804f007c762807f016e16fc013805d2aa2170c5a9402780fe00040218017051a009c0fc862506860814a77839e804f000401085bf016e107c03f801f0006003c14680270236010400e808d01a2056c472402780fe005c5ca801500561a544028a0a8043000402180db003e0a3481280b300da004c0468c7f07260254862839c803301fc20f8a5b02b6014c04b817d00323832007c029001d007e000828d00fe008400f816f0165007e03f8001000a000c013811f025a1724010801f000a003c005828d00064d6c328864901a604ec099812f0053313477e402780fe000401385c90016028c847823c804f1724010801f0016028c1eb842b0006001400588dd0111007e047801f01e100862e4800500160a34001896b0e7a08049ad80db0ca2192441080d30276029408a91e708b1003601d801d06e6016a000c027007e00040178021001a027401480eb01c2537c621401b80b2016a000c027005e0084006802900fe00b40198037006a028404f853f0a7614c41ec80010212014c03d8075008a1d6c00d400180fe02740b9805707b2000c1a88071009a016c03a8001016e107c02a8235008a1d6c5e68bb1174e112c75f4045970e2c6406f8bb2806f00cc0138021001a027401482cf006e024c053806a806f01fc0148033005a00bc050853f0a7600dc023805b009a02d201bc021001a027401482cf00ae0514019802d005e00dc026806f01060d441f28407013100de05b8029005a00bc050853b0a7e0084006809d00ea107ca6e4033805200b40178035014214ec1bc837b00b602dc0168032806b009c01f4033850201d2016c3750075009e0178021001a0274014807f0b86009c06c82cf005a2cbc01d83750a5900be010800d013a00a403f83d507be00bc2e180d9059e2c9c59787670ef22cec59b809b10fd00be06d8021005200341ea80a3002a195407383df05be0274a6f401580fe005426c400d8052008403f80c9001a02a44a185c30146005608284d6801b01fc006802f002a00fa017c00d005203246e0817b007e00b603f85c30329003601480c9001a37040bd809e801b00a4064807f005a31f403d803700fe00bc05b806d0162106c0069551177500b6014802c805f224c0224029804201fc2e48029005e02a4019402f805201fc00285c900160084001809d01e2237404880a307be00bc59d8767165d00be03f85c903ee07cc0438c37022e01c404a82c10a82136c34a811f000a003c0178c3d006a022a048c07f00521724019c00b007e0282014c07f000a002c0108003005200cc21583bf013a024446e80ad0113043c04440ad801602b2019c029004201fc08d85c9017e02a41ba80330666001400189d70fdd00ce005803e805301fc0058005000600a42d88fa6805301fc2e4800b03b6025c0f2811b00420f4c05f837500660d24054952d000a003c01780030052151c27f904f066500a603f811b023a000c28d84e90d961b3c82783a7113a554406991130c9600a2056c10f012502ae20f80748153250c26c40a78822033c04c40a3a69a1a3404c40a181422e745cd8759172902860508bd90ee62f22050c75b0ece2f1a04fcb3b164e1d6c59c409d856a00da045c07f000a002c0018df9021e1d046ff401f812e007c080407b809a0de401e80470169008603f807b16ea022c5b287650eb61d9c3b08b6f16e62dac5b8895b0a7e1344010408b80f62dd4045807f007600741b9837500422dc43ae875f16de13445b5407b80fe005e00b803e80432c3c5a58b6700f6016a00bc01700421d2426c81210d0a167c04c409b802e0084100408b8016022c01f8b7481171cfc04585c900fd024604786c3022902062df8080804f002c0134035806a1fd2046c3d70191022e5b58b750ebe1d9c3ac8b7116ca0f6c5b9407980f20fa2044c00316763e9c3a08fac810b5544122405f80e2014c8f38a1706d6017a01dc11b0185007608d803a800b0e0c00285c9040202247b54005837a00140718de7010a00bc044801d2179001604481bd000a02147e84005805e02dc044800b01163ac47e58fbd003a12fc0028de702a64304a7f90f709e61e2a045c1bd0109022631880051bce02dc27b81c2810b03d404285c904023db2042d403010a1a549ad4085807e3d943a085b1018101ce0c38112807b013402f403780fe001601b803d00e60014023403d806e3dac001931f002a00f402e80b72aa210ec1268084807b014c4498097021202bc812803d28690216007955100ba3b7c58680f90d820dcc43c4037a62a11dc7b58003006e4c7c7a7800b1eca094c7a14037810a00bc02e80b72aa2000c21d8037262a11dc9ad86950b923dac0218f4f28fe113c6388c89105a02ac4468c050ae2) (ReplayFast.packedGroup 4 0x1fc000828d000e010c004800500a6019c084812b0006006c29f807c800701fc000800b0006001400f8066800b02dc03f8001002e001c0058003000a00740168084800b02dc03f8017000e002c07580a10a7614fc02e955100ea2d6c3ad8b5c8007000c0028043001e533c0278ef48017001c000828d00fe000c825800b0026001402180090cbe005c31480dd00be008c04a809702120134032823b0096073c46e800d0021004e00a80190026025400fc00700020a3403f80430012005c034803b01d50066005800700020a34021800900c60134011401580160004146807f00f6073c11d4011800e01fc2ce824109a207740f08038801b01fc04b80070006001408a81e303b62374625400b80020a3403f8007008600242f980170022002c0098237012a025c0a38069001a010409481db022a01e2006c7050019004603f80010086005c003828d0012013439a814700a600f41b880ea801701fc0038001051a010c004904b0006002c0a38a21016e073c008811b06d204e405f803b01320f3c002808f11ba2392008c07f002e003600380ea801701fc0038001051a010c0048061002e17b42f9904b000601c41a3811103fa00c43828011001a002c002874711ba034c323824101ca0122006c5f3068e1c1403f8111002e001c02083310482)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33721 : (runProg 6 (evenMask 217) (s33721,get4 s33721 0) p33721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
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
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h72 h74 h85 h102 h103 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have u10 := (R (R (R (R (R Z7223 u21 21) u52 52) u74 74) u85 85) u116 116)
  have u46 := (R (R (R (R (R Z7619 u21 21) u52 52) u85 85) u110 110) u116 116)
  have u64 := (R (R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116) u128 128)
  have good : Claims4 f s33721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z872 65),Z4402,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1584 91),Z5079,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2592,Z7001,Z2592,Z2592⟩⟩,⟨⟨(R Z164 u8 8),Z3791,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1032,Z4566,Z1032,Z1032⟩,⟨(R (R Z1844 u44 44) u52 52),Z5372,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2837,(R (R Z7329 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4036 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1225 u8 8),Z4724,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2170,Z5849,Z2170,Z2170⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7499 u21 21) u85 85),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z728,Z4188,Z728,Z728⟩,⟨(R Z1470 u25 25),(R (R Z4831 u8 8) u72 72),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2388,Z6846,Z2388,Z2388⟩,⟨Z3317,(R (R Z7663 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z4446,Z913,Z913⟩,⟨Z1627,Z5113,Z1627,Z1627⟩,⟨(R u37 Z2712 37),(R (R Z7082 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z247,Z3841,Z247,Z247⟩,⟨Z1115,Z4598,Z1115,Z1115⟩,⟨(R u37 Z1885 37),Z5457,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2869,Z7365,Z2869,Z2869⟩⟩,⟨⟨(R u108 Z611 108),Z4072,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1251 u72 72),(R (R Z4754 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2253 108),(R (R Z6727 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3155,(R (R Z7535 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z758,Z4252,Z758,Z758⟩,⟨Z1507,(R (R Z4862 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2427,(R (R Z6888 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3378,Z7739,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z4486,Z934,Z934⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5150,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2777 u38 38),Z7113,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z343,(R (R Z3974 u8 8) u72 72),Z343,Z343⟩,⟨Z1148,Z4646,Z1148,Z1148⟩,⟨(R u37 Z1973 37),Z5535,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2924 57),(R (R Z7415 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z669,Z4112,Z669,Z669⟩,⟨(R u27 Z1374 27),(R (R Z4777 u8 8) u72 72),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2269 108),Z6784,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 Z3219 64),(R (R Z7579 u21 21) u85 85),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z780,Z4300,Z780,Z780⟩,⟨Z1529,(R (R Z4884 u8 8) u72 72),Z1529,Z1529⟩,⟨(R u64 Z2455 64),Z6935,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3437,Z7794,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3747,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,Z4530,Z989,Z989⟩,⟨Z1787,Z5188,Z1787,Z1787⟩,⟨(R Z2805 u102 102),Z7150,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u10 Z478 10),(R (R Z4006 u8 8) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1196 u85 85),Z4684,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2076 57),Z5736,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2953 57),(R (R Z7457 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4150,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1401 27),(R (R Z4800 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),(R (R Z6815 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u64 Z3271 64),(R (R Z7609 u21 21) u85 85),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z810,Z4350,Z810,Z810⟩,⟨Z1547,Z4920,Z1547,Z1547⟩,⟨Z2541,(R (R Z6962 u21 21) u85 85),Z2541,Z2541⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3577,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z887,Z4410,Z887,Z887⟩,⟨(R u91 Z1591 91),Z5086,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2616 u52 52) u59 59),Z7011,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R Z188 u72 72),Z3813,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1040 u116 116),Z4574,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1849 108),Z5397,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2850,Z7338,Z2850,Z2850⟩⟩,⟨⟨(R u10 Z567 10),(R (R Z4044 u8 8) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1229,Z4732,Z1229,Z1229⟩,⟨(R (R Z2194 u44 44) u59 59),Z5858,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z3110 57),(R (R Z7508 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z738,Z4210,Z738,Z738⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z4838 u8 8) u72 72),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2403,Z6854,Z2403,Z2403⟩,⟨Z3333,(R (R Z7682 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,Z4456,Z920,Z920⟩,⟨Z1643,Z5123,Z1643,Z1643⟩,⟨(R u101 Z2734 101),Z7086,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3860,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1135,Z4606,Z1135,Z1135⟩,⟨(R u101 Z1901 101),Z5463,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u64 Z2879 64),Z7375,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z640,Z4084,Z640,Z640⟩,⟨(R u10 Z1323 10),(R (R Z4758 u8 8) u72 72),(R u10 Z1323 10),(R u10 Z1323 10)⟩,⟨(R u108 Z2257 108),Z6746,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u64 Z3173 64),Z7559,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z764,Z4264,Z764,Z764⟩,⟨Z1511,(R (R Z4867 u8 8) u72 72),Z1511,Z1511⟩,⟨(R Z2433 u103 103),Z6896,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3385,Z7761,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z4500,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,Z5161,Z1712,Z1712⟩,⟨Z2781,(R (R Z7124 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3982 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1167,Z4654,Z1167,Z1167⟩,⟨(R (R Z2033 u8 8) u38 38),Z5596,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z7421 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z673,Z4120,Z673,Z673⟩,⟨(R u91 Z1381 91),(R (R Z4783 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2273 108),Z6790,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3257,(R (R Z7588 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z787,Z4314,Z787,Z787⟩,⟨Z1535,(R (R Z4888 u8 8) u72 72),Z1535,Z1535⟩,⟨(R u108 Z2479 108),Z6943,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3449,(R (R Z7813 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3754,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1000,Z4540,Z1000,Z1000⟩,⟨Z1801,Z5192,Z1801,Z1801⟩,⟨Z2811,(R (R Z7167 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4014 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1200 u85 85),Z4692,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),Z5748,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),Z7480,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z699,Z4158,Z699,Z699⟩,⟨(R u91 Z1421 91),(R (R Z4804 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2335 46),Z6824,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R u64 Z3275 64),(R (R Z7625 u21 21) u85 85),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z819,Z4362,Z819,Z819⟩,⟨Z1551,Z4949,Z1551,Z1551⟩,⟨(R Z2565 u52 52),(R (R Z6969 u21 21) u85 85),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,Z4426,Z901,Z901⟩,⟨(R u91 Z1598 91),Z5092,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2641 u116 116) u123 123),Z7029,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R Z192 u72 72),Z3818,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1107,Z4582,Z1107,Z1107⟩,⟨Z1857,Z5415,Z1857,Z1857⟩,⟨(R Z2857 u103 103),Z7343,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u10 Z579 10),Z4052,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1236,(R (R Z4740 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u108 Z2201 108),Z5862,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3136 121),(R (R Z7518 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z747,Z4222,Z747,Z747⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z4847 u8 8) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2411,(R (R Z6874 u52 52) u116 116),Z2411,Z2411⟩,⟨Z3351,(R (R Z7701 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z4464,Z926,Z926⟩,⟨Z1653,Z5129,Z1653,Z1653⟩,⟨Z2753,(R (R Z7096 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3864,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1139,Z4616,Z1139,Z1139⟩,⟨(R u37 Z1959 37),Z5493,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2901,(R (R Z7392 u52 52) u116 116),Z2901,Z2901⟩⟩,⟨⟨Z648,Z4094,Z648,Z648⟩,⟨Z1344,(R (R Z4762 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u108 Z2261 108),Z6771,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3202,(R (R Z7568 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z771,Z4278,Z771,Z771⟩,⟨Z1515,(R (R Z4874 u8 8) u72 72),Z1515,Z1515⟩,⟨(R u64 (R u46 Z2438 46) 64),Z6921,(R u64 (R u46 Z2438 46) 64),(R u64 (R u46 Z2438 46) 64)⟩,⟨Z3412,Z7771,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z970 91),Z4512,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1737 u38 38),Z5170,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2790,(R (R Z7133 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3990 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1180,Z4666,Z1180,Z1180⟩,⟨Z2054,Z5636,Z2054,Z2054⟩,⟨(R u121 Z2942 121),Z7429,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u46 (R u10 Z678 10) 46),Z4132,(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4788 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6802 u52 52) u116 116),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R (R Z3262 u123 123) u128 128),(R (R Z7594 u21 21) u85 85),(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4324,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,(R (R Z4899 u8 8) u72 72),Z1539,Z1539⟩,⟨(R u57 Z2493 57),Z6949,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3465,(R (R Z7849 u52 52) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3775,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1011 u52 52),Z4550,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1814 u103 103),Z5321,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2824,Z7309,Z2824,Z2824⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4022 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1205,Z4706,Z1205,Z1205⟩,⟨Z2117,Z5752,Z2117,Z2117⟩,⟨(R u121 Z2977 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4168,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1425 91),(R (R Z4810 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2345 46),Z6829,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u64 Z3279 64),(R (R Z7639 u52 52) u116 116),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z826,Z4372,Z826,Z826⟩,⟨(R u27 Z1558 27),Z4990,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2584,(R (R Z6978 u52 52) u116 116),Z2584,Z2584⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z4436,Z908,Z908⟩,⟨Z1620,Z5100,Z1620,Z1620⟩,⟨(R Z2646 u123 123),(R (R Z7064 u52 52) u116 116),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3830,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1111,Z4590,Z1111,Z1111⟩,⟨(R u37 Z1878 37),Z5436,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2862,Z7353,Z2862,Z2862⟩⟩,⟨⟨(R u108 Z600 108),Z4064,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1245,(R (R Z4750 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2214,Z5872,Z2214,Z2214⟩,⟨(R u121 Z3143 121),Z7526,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z753,Z4238,Z753,Z753⟩,⟨Z1503,(R (R Z4856 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2418,(R (R Z6879 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3372,(R (R Z7727 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,Z4474,Z930,Z930⟩,⟨(R Z1657 u128 128),Z5145,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2766,(R (R Z7102 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨(R Z321 u8 8),Z3881,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1143 u85 85),Z4628,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1969 37),Z5505,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2910 u116 116) u128 128),Z7406,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨Z660,Z4102,Z660,Z660⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z4766 u8 8) u72 72),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u108 Z2265 108),Z6779,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z775,Z4290,Z775,Z775⟩,⟨Z1520,(R (R Z4880 u8 8) u72 72),Z1520,Z1520⟩,⟨(R u64 Z2445 64),Z6927,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z3418,Z7788,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3742,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z979 91),Z4520,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1762,Z5177,Z1762,Z1762⟩,⟨(R Z2800 u102 102),(R (R Z7141 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u10 Z463 10),(R (R Z3998 u8 8) u72 72),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1184,Z4676,Z1184,Z1184⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z5661,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2948 57),(R (R Z7440 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z683 10),Z4140,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1397 27),(R (R Z4796 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),(R (R Z6809 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u64 Z3267 64),(R (R Z7602 u21 21) u85 85),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z804,Z4342,Z804,Z804⟩,⟨Z1543,(R (R Z4903 u8 8) u72 72),Z1543,Z1543⟩,⟨(R u121 Z2525 121),(R (R Z6955 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3472⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,⟨Z1021,Z4558,Z1021,Z1021⟩,⟨Z1819,Z5352,Z1819,Z1819⟩,⟨Z2831,(R (R Z7323 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4030 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1212,Z4716,Z1212,Z1212⟩,⟨(R u46 (R u10 Z2136 10) 46),Z5840,(R u46 (R u10 Z2136 10) 46),(R u46 (R u10 Z2136 10) 46)⟩,⟨(R u121 Z2981 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4178,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u91 Z1429 91),(R (R Z4822 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6840,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u64 Z3283 64),Z7650,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u1 Z833 1),Z4386,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1565 27),Z5069,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2588 u116 116),Z6996,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z878 u85 85) u89 89),Z4404,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1585 91),Z5081,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2593 u116 116),(R (R Z7005 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z175,Z3792,Z175,Z175⟩,⟨(R Z1037 u116 116),Z4568,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1845,Z5375,Z1845,Z1845⟩,⟨Z2839,(R (R Z7330 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4038 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1226 u8 8),Z4726,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2181,Z5850,Z2181,Z2181⟩,⟨(R u108 Z3094 108),Z7502,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z729,Z4190,Z729,Z729⟩,⟨Z1477,(R (R Z4834 u8 8) u72 72),Z1477,Z1477⟩,⟨Z2389,Z6848,Z2389,Z2389⟩,⟨Z3319,(R (R Z7678 u52 52) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z914,Z4448,Z914,Z914⟩,⟨Z1634,Z5114,Z1634,Z1634⟩,⟨(R u37 Z2714 37),Z7083,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3854,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1132,Z4600,Z1132,Z1132⟩,⟨(R (R u37 Z1888 37) u38 38),Z5460,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u64 Z2873 64),(R (R Z7366 u52 52) u116 116),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R Z612 u74 74),Z4074,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1252 u72 72),(R (R Z4755 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2254 108),Z6728,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3158,(R (R Z7542 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z759,Z4254,Z759,Z759⟩,⟨Z1508,(R (R Z4864 u8 8) u72 72),Z1508,Z1508⟩,⟨(R Z2429 u103 103),Z6890,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3380,Z7743,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3690,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z935,Z4490,Z935,Z935⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5153,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2778 u38 38),(R (R Z7114 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3976 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1154,Z4648,Z1154,Z1154⟩,⟨(R u37 Z1974 37),Z5538,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2926 57),(R (R Z7418 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z670,Z4114,Z670,Z670⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4780 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2270 108),Z6785,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3237 u59 59),(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z781,Z4306,Z781,Z781⟩,⟨Z1530,(R (R Z4885 u8 8) u72 72),Z1530,Z1530⟩,⟨(R u108 Z2466 108),Z6936,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3441,(R (R Z7808 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3749,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,Z4532,Z990,Z990⟩,⟨Z1788,Z5189,Z1788,Z1788⟩,⟨Z2806,(R (R Z7163 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4008 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1197 u85 85),Z4686,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),Z5737,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2954 57),Z7463,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 (R u10 Z689 10) 46),Z4152,(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,⟨(R u27 Z1402 27),(R (R Z4801 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),(R (R Z6816 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u64 Z3272 64),(R (R Z7610 u21 21) u85 85),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z813,Z4354,Z813,Z813⟩,⟨Z1548,Z4945,Z1548,Z1548⟩,⟨Z2547,(R (R Z6963 u21 21) u85 85),Z2547,Z2547⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3578,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,Z4414,Z894,Z894⟩,⟨(R u91 Z1592 91),Z5089,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7012 u52 52) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R Z189 u72 72),Z3814,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1041 u116 116),Z4576,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1851,Z5400,Z1851,Z1851⟩,⟨(R Z2853 u103 103),(R (R Z7339 u52 52) u116 116),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z570,(R (R Z4046 u8 8) u72 72),Z570,Z570⟩,⟨Z1231,(R (R Z4733 u8 8) u72 72),Z1231,Z1231⟩,⟨(R (R Z2195 u44 44) u59 59),Z5859,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z3112 57),Z7510,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z739,Z4216,Z739,Z739⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4842 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2404,Z6858,Z2404,Z2404⟩,⟨Z3337,(R (R Z7683 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z4458,Z922,Z922⟩,⟨Z1644,Z5125,Z1644,Z1644⟩,⟨(R u101 Z2738 101),(R (R Z7091 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨Z1136,Z4608,Z1136,Z1136⟩,⟨(R u101 Z1902 101),Z5488,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2888,(R (R Z7388 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z643,Z4086,Z643,Z643⟩,⟨(R u10 Z1324 10),(R (R Z4759 u8 8) u72 72),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2258 108),Z6764,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u64 (R u46 Z3174 46) 64),(R (R Z7561 u52 52) u116 116),(R u64 (R u46 Z3174 46) 64),(R u64 (R u46 Z3174 46) 64)⟩⟩,⟨⟨Z765,Z4266,Z765,Z765⟩,⟨Z1512,(R (R Z4869 u8 8) u72 72),Z1512,Z1512⟩,⟨(R Z2434 u103 103),(R (R Z6897 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3386,(R (R Z7763 u52 52) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z954 27),Z4502,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,Z5162,Z1726,Z1726⟩,⟨Z2783,Z7128,Z2783,Z2783⟩⟩,⟨⟨Z406,(R (R Z3984 u8 8) u72 72),Z406,Z406⟩,⟨Z1168,Z4658,Z1168,Z1168⟩,⟨(R (R Z2034 u8 8) u38 38),Z5601,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),Z7424,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u46 Z675 46),Z4122,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1387 91),(R (R Z4784 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R (R Z6793 u21 21) u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R Z7589 u21 21) u85 85),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z789,Z4316,Z789,Z789⟩,⟨Z1536,(R (R Z4890 u8 8) u72 72),Z1536,Z1536⟩,⟨(R (R Z2485 u110 110) u128 128),(R (R Z6946 u21 21) u85 85),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3460,(R (R Z7843 u52 52) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,Z4542,Z1001,Z1001⟩,⟨Z1811,Z5245,Z1811,Z1811⟩,⟨Z2813,(R (R Z7168 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4016 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1201,Z4694,Z1201,Z1201⟩,⟨(R u121 Z2106 121),Z5749,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),Z7481,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z700,Z4162,Z700,Z700⟩,⟨(R u91 Z1422 91),(R (R Z4806 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2336 46),(R (R Z6825 u52 52) u116 116),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u64 Z3276 64),(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z822,Z4366,Z822,Z822⟩,⟨Z1552,Z4950,Z1552,Z1552⟩,⟨Z2573,Z6972,Z2573,Z2573⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,Z4430,Z904,Z904⟩,⟨Z1606,Z5093,Z1606,Z1606⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7031 u52 52) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R Z193 u72 72),Z3820,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1108,Z4584,Z1108,Z1108⟩,⟨(R u108 Z1859 108),Z5417,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2858 u103 103),Z7348,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z590 u44 44),Z4054,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1238,(R (R Z4747 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u108 Z2203 108),Z5869,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3137 121),Z7519,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z749,Z4230,Z749,Z749⟩,⟨Z1500,(R (R Z4849 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2412,Z6875,Z2412,Z2412⟩,⟨Z3352,Z7703,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z927,Z4466,Z927,Z927⟩,⟨(R Z1654 u128 128),Z5132,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2755,(R (R Z7097 u21 21) u85 85),Z2755,Z2755⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3866,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1140,Z4618,Z1140,Z1140⟩,⟨(R u37 Z1960 37),Z5498,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z7393 u52 52) u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z651,Z4096,Z651,Z651⟩,⟨Z1351,(R (R Z4763 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u108 Z2262 108),Z6774,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7569 u21 21) u85 85),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z772,Z4280,Z772,Z772⟩,⟨Z1517,(R (R Z4875 u8 8) u72 72),Z1517,Z1517⟩,⟨(R u46 Z2439 46),Z6922,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3413,(R (R Z7772 u52 52) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z971 91),Z4514,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1759 u102 102),Z5174,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2792,Z7134,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3992 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1181,Z4668,Z1181,Z1181⟩,⟨(R (R Z2058 u102 102) u103 103),Z5649,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7430 u52 52) u116 116),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u46 Z680 46),Z4134,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1394,(R (R Z4792 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6806 u21 21) u85 85),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R Z3263 u123 123),(R (R Z7595 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z800,Z4326,Z800,Z800⟩,⟨Z1540,(R (R Z4900 u8 8) u72 72),Z1540,Z1540⟩,⟨(R u57 Z2499 57),Z6950,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3776,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u52 52),Z4552,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1815,Z5333,Z1815,Z1815⟩,⟨Z2827,Z7315,Z2827,Z2827⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4024 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1206,Z4708,Z1206,Z1206⟩,⟨(R u46 Z2122 46),Z5772,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2978 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4170,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u91 Z1426 91),(R (R Z4811 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2348 46),(R (R Z6835 u52 52) u116 116),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u64 Z3280 64),Z7644,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z827 u72 72),Z4378,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),Z5048,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2585,Z6982,Z2585,Z2585⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z4438,Z909,Z909⟩,⟨(R u64 Z1621 64),Z5103,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2700,Z7071,Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3833,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1112,Z4592,Z1112,Z1112⟩,⟨(R u37 Z1879 37),Z5441,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2863,Z7354,Z2863,Z2863⟩⟩,⟨⟨Z608,Z4066,Z608,Z608⟩,⟨(R Z1248 u72 72),(R (R Z4751 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2222 u123 123),Z6715,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z3144 121),(R (R Z7527 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z754,Z4240,Z754,Z754⟩,⟨Z1504,(R (R Z4857 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2420,Z6885,Z2420,Z2420⟩,⟨Z3373,(R (R Z7728 u52 52) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z931,Z4476,Z931,Z931⟩,⟨(R Z1658 u128 128),Z5146,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2771,(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R Z322 u8 8),Z3882,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1144 u85 85),Z4634,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1970 37),Z5506,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2911 u116 116) u128 128),(R (R Z7407 u52 52) u116 116),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨Z665,Z4106,Z665,Z665⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z4767 u8 8) u72 72),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u108 Z2266 108),(R (R Z6780 u21 21) u85 85),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3209 u110 110),(R (R Z7575 u21 21) u85 85),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z776,Z4292,Z776,Z776⟩,⟨Z1526,(R (R Z4881 u8 8) u72 72),Z1526,Z1526⟩,⟨(R u64 (R u46 Z2449 46) 64),(R (R Z6928 u52 52) u116 116),(R u64 (R u46 Z2449 46) 64),(R u64 (R u46 Z2449 46) 64)⟩,⟨Z3420,Z7789,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3743,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z980 91),Z4522,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1763 u102 102),Z5179,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2802 u102 102),Z7142,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4000 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1193,Z4678,Z1193,Z1193⟩,⟨(R (R Z2062 u72 72) u103 103),Z5668,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨(R u57 Z2949 57),Z7442,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u46 (R u10 Z684 10) 46),Z4142,(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u27 Z1398 27),(R (R Z4797 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),(R (R Z6810 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u64 Z3268 64),(R (R Z7603 u21 21) u85 85),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z806,Z4344,Z806,Z806⟩,⟨Z1544,Z4906,Z1544,Z1544⟩,⟨(R u121 Z2529 121),(R (R Z6959 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3475⟩⟩,⟨⟨⟨Z161,Z3786,Z161,Z161⟩,⟨Z1026,Z4560,Z1026,Z1026⟩,⟨Z1822,Z5366,Z1822,Z1822⟩,⟨Z2833,(R (R Z7324 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4032 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1214,Z4718,Z1214,Z1214⟩,⟨(R u108 Z2145 108),Z5841,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2982 121),(R (R Z7496 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4180,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u91 Z1430 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6843,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u64 Z3284 64),Z7655,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z4388,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u27 Z1570 27),Z5071,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2589 u116 116),(R (R Z6997 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,Z4406,Z883,Z883⟩,⟨(R u91 Z1586 91),Z5082,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z7006,Z2594,Z2594⟩⟩,⟨⟨Z183,Z3810,Z183,Z183⟩,⟨(R Z1038 u116 116),Z4570,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z1846 108),Z5383,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2841,Z7333,Z2841,Z2841⟩⟩,⟨⟨Z560,(R (R Z4040 u8 8) u72 72),Z560,Z560⟩,⟨(R Z1227 u8 8),Z4728,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2191 u44 44) u59 59),Z5851,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨(R (R (R Z3100 u116 116) u123 123) u128 128),Z7503,(R (R (R Z3100 u116 116) u123 123) u128 128),(R (R (R Z3100 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z733,Z4198,Z733,Z733⟩,⟨Z1483,(R (R Z4836 u8 8) u72 72),Z1483,Z1483⟩,⟨Z2392,Z6851,Z2392,Z2392⟩,⟨Z3327,Z7679,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z916,Z4450,Z916,Z916⟩,⟨Z1635,Z5115,Z1635,Z1635⟩,⟨(R u101 Z2729 101),Z7084,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3858,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1133,Z4602,Z1133,Z1133⟩,⟨(R u101 Z1898 101),Z5461,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u64 Z2874 64),Z7372,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,⟨(R Z1253 u72 72),(R (R Z4756 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2255 108),(R (R Z6735 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u46 Z3166 46),(R (R Z7557 u52 52) u116 116),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z760,Z4258,Z760,Z760⟩,⟨Z1509,(R (R Z4865 u8 8) u72 72),Z1509,Z1509⟩,⟨(R Z2430 u103 103),Z6891,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3382,(R (R Z7744 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3691,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z936,Z4494,Z936,Z936⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5155,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2779 u38 38),Z7116,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3978 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1156,Z4650,Z1156,Z1156⟩,⟨Z2011,Z5583,Z2011,Z2011⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,⟨(R u91 Z1379 91),(R (R Z4781 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2271 108),Z6788,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3251,(R (R Z7585 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨Z783,Z4308,Z783,Z783⟩,⟨Z1533,(R (R Z4886 u8 8) u72 72),Z1533,Z1533⟩,⟨(R u108 Z2468 108),Z6941,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3443,Z7810,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3750,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,Z4534,Z992,Z992⟩,⟨Z1791,Z5190,Z1791,Z1791⟩,⟨Z2807,Z7164,Z2807,Z2807⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4010 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1198 u85 85),Z4688,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),Z5741,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2955 57),(R (R Z7464 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 (R u10 Z690 10) 46),Z4154,(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,⟨(R u27 Z1403 27),(R (R Z4802 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2325 u110 110),Z6819,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u64 Z3273 64),(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z815,Z4356,Z815,Z815⟩,⟨Z1549,Z4947,Z1549,Z1549⟩,⟨Z2560,(R (R Z6966 u21 21) u85 85),Z2560,Z2560⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z4420,Z896,Z896⟩,⟨(R u91 Z1596 91),Z5090,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,(R (R Z7027 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R Z190 u72 72),Z3816,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1095,Z4578,Z1095,Z1095⟩,⟨(R u108 Z1853 108),Z5401,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2855 u103 103),Z7340,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4048 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1232,(R (R Z4735 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u108 Z2197 108),Z5860,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3118 57),Z7512,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z742,Z4218,Z742,Z742⟩,⟨(R Z1496 u89 89),(R (R Z4845 u8 8) u72 72),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2406,(R (R Z6859 u52 52) u116 116),Z2406,Z2406⟩,⟨Z3339,(R (R Z7693 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4460,Z924,Z924⟩,⟨Z1646,Z5127,Z1646,Z1646⟩,⟨(R u101 Z2740 101),Z7092,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3862,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1137,Z4610,Z1137,Z1137⟩,⟨(R u101 Z1903 101),Z5490,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2889,Z7389,Z2889,Z2889⟩⟩,⟨⟨Z645,Z4088,Z645,Z645⟩,⟨(R u10 Z1327 10),(R (R Z4760 u8 8) u72 72),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2259 108),(R (R Z6766 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u46 Z3178 46),(R (R Z7562 u52 52) u116 116),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z768,Z4270,Z768,Z768⟩,⟨Z1513,(R (R Z4870 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2435,Z6898,Z2435,Z2435⟩,⟨Z3388,(R (R Z7764 u52 52) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z964 91),Z4506,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1734 u38 38),Z5163,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2784,Z7129,Z2784,Z2784⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z3986 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1170 u21 21),Z4660,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5604,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),Z7425,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4126,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1388 91),(R (R Z4785 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),Z6796,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7592 u21 21) u85 85),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z790,Z4318,Z790,Z790⟩,⟨Z1537,(R (R Z4892 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2488,Z6947,Z2488,Z2488⟩,⟨Z3462,(R (R Z7844 u52 52) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3757,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z4546,Z1003,Z1003⟩,⟨(R Z1812 u103 103),Z5273,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2819,Z7296,Z2819,Z2819⟩⟩,⟨⟨Z512,(R (R Z4018 u8 8) u72 72),Z512,Z512⟩,⟨Z1202,Z4698,Z1202,Z1202⟩,⟨(R u121 Z2109 121),Z5750,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2975 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z705,Z4164,Z705,Z705⟩,⟨(R u91 Z1423 91),(R (R Z4807 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2341 46),Z6826,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u64 Z3277 64),(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R Z824 u72 72),Z4368,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1553,Z4951,Z1553,Z1553⟩,⟨Z2574,Z6973,Z2574,Z2574⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z905,Z4432,Z905,Z905⟩,⟨Z1609,Z5095,Z1609,Z1609⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7032 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3823,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1109,Z4586,Z1109,Z1109⟩,⟨(R u108 Z1862 108),Z5431,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2859,(R (R Z7349 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z596,Z4058,Z596,Z596⟩,⟨Z1240,(R (R Z4748 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u108 Z2205 108),Z5870,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3138 121),Z7520,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z751,Z4232,Z751,Z751⟩,⟨Z1501,(R (R Z4852 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2414,Z6876,Z2414,Z2414⟩,⟨Z3353,(R (R Z7708 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,Z4468,Z928,Z928⟩,⟨(R Z1655 u128 128),Z5136,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2758,(R (R Z7098 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1141,Z4620,Z1141,Z1141⟩,⟨(R u37 Z1961 37),Z5503,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2907 u116 116) u128 128),Z7395,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨Z654,Z4098,Z654,Z654⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z4764 u8 8) u72 72),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u108 Z2263 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3206 u128 128),(R (R Z7570 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z773,Z4286,Z773,Z773⟩,⟨Z1518,(R (R Z4876 u8 8) u72 72),Z1518,Z1518⟩,⟨(R u64 Z2443 64),Z6923,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3415,Z7773,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3722,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u91 Z973 91),Z4516,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1760 u102 102),Z5175,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2794,Z7135,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3994 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1182,Z4670,Z1182,Z1182⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5652,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2946,Z7434,Z2946,Z2946⟩⟩,⟨⟨(R u46 Z681 46),Z4136,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1395 27),(R (R Z4793 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6807 u21 21) u85 85),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u64 Z3265 64),(R (R Z7600 u21 21) u85 85),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z801 u8 8),Z4334,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1541,(R (R Z4901 u8 8) u72 72),Z1541,Z1541⟩,⟨(R u121 Z2516 121),Z6951,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3778,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z4554,Z1016,Z1016⟩,⟨(R Z1817 u103 103),Z5341,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2829,Z7318,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4026 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1208,Z4710,Z1208,Z1208⟩,⟨(R u46 (R u10 Z2124 10) 46),Z5786,(R u46 (R u10 Z2124 10) 46),(R u46 (R u10 Z2124 10) 46)⟩,⟨(R u121 Z2979 121),(R (R Z7491 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4174,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u91 Z1427 91),(R (R Z4812 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6837,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u64 Z3281 64),Z7647,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z828 u72 72),Z4382,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z5053,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2586,(R (R Z6988 u52 52) u116 116),Z2586,Z2586⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z910,Z4442,Z910,Z910⟩,⟨(R u64 Z1622 64),Z5108,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u37 Z2703 37),Z7077,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3835,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1113,Z4594,Z1113,Z1113⟩,⟨(R u37 Z1880 37),Z5443,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u64 Z2867 64),(R (R Z7358 u52 52) u116 116),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u108 Z609 108),Z4068,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1249,(R (R Z4752 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u108 Z2250 108),(R (R Z6718 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3149 121),Z7529,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z755,Z4242,Z755,Z755⟩,⟨Z1505,(R (R Z4858 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2421,Z6886,Z2421,Z2421⟩,⟨Z3375,Z7736,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3666,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z932,Z4478,Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5147,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2774 u38 38),Z7108,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3890,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1145 u85 85),Z4638,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1971 37),Z5507,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2916 57),(R (R Z7412 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z666,Z4108,Z666,Z666⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z4773 u8 8) u72 72),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u108 Z2267 108),Z6782,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7576 u21 21) u85 85),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z777,Z4294,Z777,Z777⟩,⟨Z1527,(R (R Z4882 u8 8) u72 72),Z1527,Z1527⟩,⟨(R u46 Z2450 46),Z6929,(R u46 Z2450 46),(R u46 Z2450 46)⟩,⟨Z3432,(R (R Z7791 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z982 91),Z4526,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,Z5181,Z1765,Z1765⟩,⟨(R Z2803 u102 102),Z7143,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u10 Z472 10),(R (R Z4002 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1194,Z4680,Z1194,Z1194⟩,⟨Z2064,Z5715,Z2064,Z2064⟩,⟨(R u57 Z2950 57),Z7445,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u46 Z686 46),Z4144,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1399 27),(R (R Z4798 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),(R (R Z6813 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u64 Z3269 64),(R (R Z7607 u21 21) u85 85),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z807,Z4346,Z807,Z807⟩,⟨Z1545,Z4918,Z1545,Z1545⟩,⟨(R u121 Z2532 121),(R (R Z6960 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3483⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3787,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1027,Z4562,Z1027,Z1027⟩,⟨Z1825,Z5370,Z1825,Z1825⟩,⟨Z2834,(R (R Z7327 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4033 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1219,Z4720,Z1219,Z1219⟩,⟨(R u108 Z2157 108),Z5847,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2998,(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z724,Z4182,Z724,Z724⟩,⟨Z1446,(R (R Z4827 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6844 u52 52) u116 116),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u64 Z3288 64),(R (R Z7656 u52 52) u116 116),(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩,⟨⟨(R u65 Z859 65),Z4390,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),Z5073,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2590 u116 116),Z6998,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z885,Z4408,Z885,Z885⟩,⟨(R u91 Z1590 91),Z5084,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,Z7007,Z2606,Z2606⟩⟩,⟨⟨Z187,Z3811,Z187,Z187⟩,⟨(R Z1039 u116 116),Z4572,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1848,Z5388,Z1848,Z1848⟩,⟨Z2847,Z7334,Z2847,Z2847⟩⟩,⟨⟨Z565,(R (R Z4042 u8 8) u72 72),Z565,Z565⟩,⟨Z1228,Z4730,Z1228,Z1228⟩,⟨(R (R Z2193 u44 44) u59 59),Z5852,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z3105,Z7507,Z3105,Z3105⟩⟩,⟨⟨Z735,Z4202,Z735,Z735⟩,⟨Z1489,(R (R Z4837 u8 8) u72 72),Z1489,Z1489⟩,⟨Z2401,(R (R Z6852 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3331,Z7680,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z918,Z4454,Z918,Z918⟩,⟨Z1640,Z5116,Z1640,Z1640⟩,⟨(R u101 Z2732 101),Z7085,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3859,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1134,Z4604,Z1134,Z1134⟩,⟨(R u101 Z1899 101),Z5462,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2875,(R (R Z7373 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z621,Z4082,Z621,Z621⟩,⟨Z1307,(R (R Z4757 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u108 Z2256 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u64 (R u46 Z3172 46) 64),Z7558,(R u64 (R u46 Z3172 46) 64),(R u64 (R u46 Z3172 46) 64)⟩⟩,⟨⟨Z761,Z4262,Z761,Z761⟩,⟨Z1510,(R (R Z4866 u8 8) u72 72),Z1510,Z1510⟩,⟨(R Z2432 u103 103),Z6892,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3384,(R (R Z7759 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z4498,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5158,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2780,Z7118,Z2780,Z2780⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3980 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1158,Z4652,Z1158,Z1158⟩,⟨(R Z2032 u38 38),Z5587,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7420 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4118,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1380 91),(R (R Z4782 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2272 108),(R (R Z6789 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3252,(R (R Z7586 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z784,Z4310,Z784,Z784⟩,⟨Z1534,(R (R Z4887 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2470,(R (R Z6942 u52 52) u116 116),Z2470,Z2470⟩,⟨Z3446,(R (R Z7812 u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3752,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,Z4538,Z995,Z995⟩,⟨Z1799,Z5191,Z1799,Z1799⟩,⟨Z2810,Z7165,Z2810,Z2810⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4012 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1199,Z4690,Z1199,Z1199⟩,⟨(R u121 Z2100 121),Z5747,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2956 57),(R (R Z7479 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4156,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1404 27),(R (R Z4803 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2330 46),Z6820,(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R u64 Z3274 64),(R (R Z7624 u21 21) u85 85),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z816,Z4358,Z816,Z816⟩,⟨Z1550,Z4948,Z1550,Z1550⟩,⟨(R Z2563 u52 52),(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z4422,Z898,Z898⟩,⟨(R u91 Z1597 91),Z5091,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,Z7028,Z2639,Z2639⟩⟩,⟨⟨Z191,Z3817,Z191,Z191⟩,⟨Z1106,Z4580,Z1106,Z1106⟩,⟨(R u108 Z1855 108),Z5402,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2856 u103 103),Z7341,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u10 Z577 10),Z4050,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1234,(R (R Z4736 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u108 Z2198 108),Z5861,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3132 121),Z7517,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z744,Z4220,Z744,Z744⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z4846 u8 8) u72 72),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2407,Z6860,Z2407,Z2407⟩,⟨Z3341,Z7695,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4462,Z925,Z925⟩,⟨Z1649,Z5128,Z1649,Z1649⟩,⟨(R Z2748 u85 85),(R (R Z7095 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3863,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1138,Z4614,Z1138,Z1138⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5492,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2895,Z7390,Z2895,Z2895⟩⟩,⟨⟨Z647,Z4090,Z647,Z647⟩,⟨(R Z1329 u25 25),(R (R Z4761 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2260 108),Z6769,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3193,(R (R Z7567 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z770,Z4276,Z770,Z770⟩,⟨Z1514,(R (R Z4872 u8 8) u72 72),Z1514,Z1514⟩,⟨(R u46 Z2437 46),Z6917,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3390,Z7766,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),Z4510,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1735 u38 38),Z5168,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2788,Z7132,Z2788,Z2788⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z3988 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1173,Z4662,Z1173,Z1173⟩,⟨(R (R Z2037 u8 8) u38 38),Z5606,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),Z7426,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4130,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1390 91),(R (R Z4787 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,Z6801,Z2276,Z2276⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z796,Z4320,Z796,Z796⟩,⟨Z1538,(R (R Z4898 u8 8) u72 72),Z1538,Z1538⟩,⟨(R u57 Z2490 57),Z6948,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3463,Z7846,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1006,Z4548,Z1006,Z1006⟩,⟨(R Z1813 u103 103),Z5320,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2821,(R (R Z7303 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4020 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1203,Z4702,Z1203,Z1203⟩,⟨Z2112,Z5751,Z2112,Z2112⟩,⟨(R u121 Z2976 121),(R (R Z7484 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z711,Z4166,Z711,Z711⟩,⟨(R u91 Z1424 91),(R (R Z4809 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2342 46),Z6827,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u64 Z3278 64),Z7633,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z825 u72 72),Z4370,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1554 27),Z4965,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2577,Z6974,Z2577,Z2577⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3599,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4434,Z906,Z906⟩,⟨(R u64 Z1615 64),Z5096,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2645 u116 116) u123 123),Z7057,(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3824,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1110,Z4588,Z1110,Z1110⟩,⟨(R Z1867 u116 116),Z5432,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u64 Z2861 64),Z7351,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨(R u108 Z598 108),Z4062,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1242,(R (R Z4749 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2207,Z5871,Z2207,Z2207⟩,⟨(R u121 Z3142 121),Z7522,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z752,Z4234,Z752,Z752⟩,⟨Z1502,(R (R Z4855 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2415,(R (R Z6878 u52 52) u116 116),Z2415,Z2415⟩,⟨Z3359,(R (R Z7723 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3652,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z929,Z4470,Z929,Z929⟩,⟨(R Z1656 u128 128),Z5141,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2764,(R (R Z7099 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨Z317,Z3875,Z317,Z317⟩,⟨(R Z1142 u85 85),Z4622,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1962 37),Z5504,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2908 u116 116),(R (R Z7398 u21 21) u85 85),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z656,Z4100,Z656,Z656⟩,⟨(R Z1355 u89 89),(R (R Z4765 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2264 108),Z6776,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7573 u21 21) u85 85),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z774,Z4288,Z774,Z774⟩,⟨Z1519,(R (R Z4877 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2444,Z6924,Z2444,Z2444⟩,⟨Z3417,(R (R Z7787 u52 52) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨(R u91 Z977 91),Z4518,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1761 u102 102),Z5176,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2797,Z7140,Z2797,Z2797⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z3996 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1183,Z4672,Z1183,Z1183⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z5659,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2947 57),Z7439,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z682 10),Z4138,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1396 27),(R (R Z4795 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6808 u21 21) u85 85),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u64 Z3266 64),(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z803 u8 8),Z4336,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1542,(R (R Z4902 u8 8) u72 72),Z1542,Z1542⟩,⟨(R u121 Z2519 121),Z6954,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z4556,Z1018,Z1018⟩,⟨Z1818,Z5345,Z1818,Z1818⟩,⟨Z2830,(R (R Z7320 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4028 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1210,Z4714,Z1210,Z1210⟩,⟨(R u46 (R u10 Z2135 10) 46),Z5813,(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,⟨(R u121 Z2980 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z721 u110 110),Z4176,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1428 91),(R (R Z4815 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6839,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u64 Z3282 64),(R (R Z7648 u52 52) u116 116),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R Z829 u72 72),Z4384,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1564 27),Z5055,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2587,Z6993,Z2587,Z2587⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z4444,Z911,Z911⟩,⟨(R u64 Z1626 64),Z5112,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u37 Z2706 37),(R (R Z7078 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3839,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1114,Z4596,Z1114,Z1114⟩,⟨(R u37 Z1881 37),Z5452,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u64 Z2868 64),Z7360,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u108 Z610 108),Z4070,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1250 u72 72),(R (R Z4753 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2252 108),Z6723,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3150 121),Z7534,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z757,Z4250,Z757,Z757⟩,⟨Z1506,(R (R Z4861 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2424,Z6887,Z2424,Z2424⟩,⟨Z3376,(R (R Z7737 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,Z4482,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5148,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2776 u38 38),Z7109,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3891,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1146 u85 85),Z4642,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1972 37),Z5508,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2917 57),(R (R Z7413 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z668,Z4110,Z668,Z668⟩,⟨(R u27 Z1372 27),(R (R Z4776 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2268 108),Z6783,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3211,(R (R Z7578 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z778,Z4298,Z778,Z778⟩,⟨Z1528,(R (R Z4883 u8 8) u72 72),Z1528,Z1528⟩,⟨(R u64 (R u46 Z2451 46) 64),(R (R Z6933 u21 21) u85 85),(R u64 (R u46 Z2451 46) 64),(R u64 (R u46 Z2451 46) 64)⟩,⟨Z3434,(R (R Z7792 u52 52) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z4528,Z985,Z985⟩,⟨Z1773,Z5187,Z1773,Z1773⟩,⟨(R Z2804 u102 102),(R (R Z7148 u52 52) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z4004 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1195 u85 85),Z4682,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2067 57),Z5735,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2952 57),(R (R Z7449 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 Z687 46),Z4146,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1400 27),(R (R Z4799 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u64 Z3270 64),(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z809,Z4348,Z809,Z809⟩,⟨Z1546,Z4919,Z1546,Z1546⟩,⟨Z2537,(R (R Z6961 u21 21) u85 85),Z2537,Z2537⟩,Z3486⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3789,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1029,Z4564,Z1029,Z1029⟩,⟨Z1831,Z5371,Z1831,Z1831⟩,⟨Z2836,(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4034 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1224 u8 8),Z4722,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2168 u74 74) u110 110),Z5848,(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,⟨Z3052,(R (R Z7498 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z726,Z4186,Z726,Z726⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4828 u8 8) u72 72),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2382,Z6845,Z2382,Z2382⟩,⟨(R u64 Z3290 64),Z7662,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨(R u65 Z866 65),Z4400,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5074,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2591 u116 116),Z6999,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33721 ok33721)
