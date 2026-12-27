import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555359906676926) (lf 120958090969136) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1008911878976176192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 1008916278968844328) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971973) (lf 90169483231246) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 221195) (lf 3440943) (lf 8560226095687728234544) (lf 221195)) (node (lf 59927477723173) (lf 6862891440528599253016) (lf 59927477723173) (lf 59927477723173)) (node (lf 876635) (lf 1144024268192858158) (lf 876635) (lf 876635)) (node (lf 136905372803303) (lf 8117261028144852451348) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7822230220957683957892) (lf 3342685) (lf 130855172161606) (lf 7822230220957683957892)) (node (lf 12953460905) (lf 6346391615862070296604) (lf 12953460905) (lf 12953460905)) (node (lf 121510330785989) (lf 1117018065336205412) (lf 121510330785989) (lf 121510330785989)) (node (lf 13503516619794991923246) (lf 129752305074196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 103914386186381) (lf 109964250284060) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 1117024659453181980) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 120955675049996) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443547861) (lf 122056126218266) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1204359) (lf 3252619) (lf 122058944790596) (lf 1204359)) (node (lf 8412526037914533249156) (lf 123158725681248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 1135039058768003112) (lf 565315) (lf 565315)) (node (lf 130307766132901) (lf 7305703364793423233038) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9961593097067773902854) (lf 3473719) (lf 107764756545596) (lf 9961593097067773902854)) (node (lf 1062946280693858444) (lf 8412471985918548705304) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465167) (lf 1080987067951611956) (lf 5436465167) (lf 5436465167)) (node (lf 9150666052579048063144) (lf 103364025614356) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429642887) (lf 3178861) (lf 8560280156475442823248) (lf 14429642887)) (node (lf 1098981675520925860) (lf 9371702679952213475356) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1540282755446259734) (lf 9298276029010826690656) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 9372026984762366017710) (lf 90170288537626) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6375596059) (lf 131954482855966) (lf 6375596059) (lf 6375596059)) (node (lf 95509714830349899919687708) (lf 7895981169550786134046) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202833862875) (lf 8560136003903971360780) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615675) (lf 108862657576996) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 1818718) (lf 2483134469)) (node (lf 15503515783) (lf 1026943873429831776) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276696404162) (lf 8264979109117012951084) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273482279) (lf 8560172033800502018062) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 13960085646) (lf 3260741) (lf 8781641074365243818044) (lf 13960085646)) (node (lf 105015240155279) (lf 7084360455804573614104) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714383) (lf 963880284305670208) (lf 16040714383) (lf 16040714383)) (node (lf 16846282987) (lf 8560081965106489327636) (lf 16846282987) (lf 16846282987))) (node (node (lf 87421711769747) (lf 3375481) (lf 8707908158857985982556) (lf 87421711769747)) (node (lf 8120639541) (lf 7084387479601361141788) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 8781289767206029213708) (lf 6107586587) (lf 6107586587)) (node (lf 1085498367919587504) (lf 7305703371390492999706) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 999903581552459926) (lf 1135014319756378152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472885) (lf 1080987066475216926) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 8707854071681992327180) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8389615709) (lf 7305757420083579682852) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 581639) (lf 3326235) (lf 7305793455477668479024) (lf 581639)) (node (lf 101716705222821) (lf 1117019164512288870) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 8412724198492798189612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071984270166999238) (lf 130851414065166) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 46732801187861) (lf 3342673) (lf 8560280149878373056580) (lf 46732801187861)) (node (lf 1369121227842879528) (lf 1144024266716463128) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6107603027) (lf 9298194946625347829824) (lf 6107603027) (lf 6107603027)) (node (lf 130307900350637) (lf 8707745989688981749780) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 51129237069845) (lf 878287699444989976) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 1026930676673052700) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 8781343810401557757964) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121131109) (lf 107762474844186) (lf 8121131109) (lf 8121131109))) (node (node (lf 1297089473536049176) (lf 878307492533633076) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592287) (lf 8264952085320225423400) (lf 4362592287) (lf 4362592287)) (node (lf 15101313244) (lf 8707529813608332689422) (lf 15101313244) (lf 15101313244)) (node (lf 1139548161054703836) (lf 122056797306916) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 90119) (lf 8523817057) (lf 107764756545596) (lf 90119)) (node (lf 99517413499043) (lf 131954281373760) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575921) (lf 1117002670025932840) (lf 4362575921) (lf 4362575921)) (node (lf 59930162274341) (lf 8707601871202370748430) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1155085) (lf 3244337) (lf 129754184122416) (lf 1155085)) (node (lf 103915728511141) (lf 1080949682676662296) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925327) (lf 8264979113515059462196) (lf 1925327) (lf 1925327)) (node (lf 136904835915945) (lf 8781343814799604269076) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2080579607) (lf 3514795) (lf 8781641079862801956934) (lf 2080579607)) (node (lf 8855301943827497320616) (lf 9150296715071022415900) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 121510330671253) (lf 1144040762612105318) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735787) (lf 8707854076080038838292) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 121506572181645) (lf 1026927927893983260) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064438813) (lf 9372062967922403770396) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703452) (lf 130851279847436) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2039929) (lf 8191345245313766752282) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3178761) (lf 1622086) (lf 1335435)) (node (lf 2751782947) (lf 136352865214584) (lf 2751782947) (lf 2751782947)) (node (lf 1614019) (lf 9372080988917983051816) (lf 1614019) (lf 1614019)) (node (lf 134706081079493) (lf 8560081961807954444302) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 11745222791) (lf 3391803) (lf 108864268189756) (lf 11745222791)) (node (lf 26941189316623) (lf 7084324427007554584600) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 1117024661063794740) (lf 7449862223) (lf 7449862223)) (node (lf 9150666052578913616040) (lf 1212436) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 466969) (lf 3309933) (lf 127558113624156) (lf 466969)) (node (lf 1396149973103722518) (lf 900814493943431196) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122060220809414) (lf 1117024664285020260) (lf 122060220809414) (lf 122060220809414)) (node (lf 9372022478413690945710) (lf 8781388854094412939290) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 6375596047) (lf 878296496611885096) (lf 6375596047) (lf 6375596047)) (node (lf 106115557187765) (lf 6862999530218191224862) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862863) (lf 8560172032700990390284) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114833147) (lf 122056797306916) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 122060555403356) (lf 4630814725)) (node (lf 3288670247) (lf 131956428505155) (lf 3288670247) (lf 3288670247)) (node (lf 1026937276495052932) (lf 8265006130714777223212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 8117459183229922230286) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10109185061857406386195) (lf 3211591) (lf 8191246189211708604484) (lf 10109185061857406386195)) (node (lf 131404458745999) (lf 9150395792063801491480) (lf 131404458745999) (lf 131404458745999)) (node (lf 22549241934) (lf 131954818678848) (lf 22549241934) (lf 22549241934)) (node (lf 59930565189677) (lf 7305757411287486660628) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 6862900449933387776138) (lf 3473785) (lf 8781695136252470034526) (lf 6862900449933387776138)) (node (lf 3825541145) (lf 9150422815860589019164) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 81373255860236) (lf 16846135515) (lf 16846135515)) (node (lf 1085497268139327664) (lf 8560081968405024210970) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 4362330141) (lf 1026927928967725100) (lf 4362330141) (lf 4362330141)) (node (lf 139100905971885) (lf 900814494748737576) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338141) (lf 8781695091172493295628) (lf 6510338141) (lf 6510338141)) (node (lf 8389500989) (lf 7305793448880598712356) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 11208351879) (lf 3326241) (lf 8191237171017337569328) (lf 11208351879)) (node (lf 828759099802173604) (lf 138554572365948) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 128107132035271) (lf 1117024660526923820) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071983720075411622) (lf 8781641049076476379150) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516339626131) (lf 3473749) (lf 8707863109667572662340) (lf 99516339626131)) (node (lf 11879702701) (lf 1080987066072563736) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 9298276011418640646208) (lf 14698586323) (lf 14698586323)) (node (lf 139104396091565) (lf 8191246162823429537812) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1946329101) (lf 878304192119652376) (lf 1946329101) (lf 1946329101)) (node (lf 11585104751533025091610) (lf 1135017067730141212) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12839492374438441861148) (lf 7231862344203410636812) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389566549) (lf 8707745992987516633114) (lf 8389566549) (lf 8389566549))) (node (node (lf 11208532131) (lf 1026927929504596020) (lf 11208532131) (lf 11208532131)) (node (lf 4228243487) (lf 900822191330246696) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 6936669404126758780942) (lf 6913040483) (lf 6913040483)) (node (lf 9335178535360133824700) (lf 8191345250811324891172) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548883) (lf 8389599297) (lf 122058407919676) (lf 548883)) (node (lf 125905692598437) (lf 1116999922857476160) (lf 125905692598437) (lf 125905692598437)) (node (lf 532529) (lf 8412724196293774934056) (lf 532529) (lf 532529)) (node (lf 130307766132963) (lf 114358739402766) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 9887652997285959254020) (lf 3391797) (lf 8707854091473201627184) (lf 9887652997285959254020)) (node (lf 130304812916909) (lf 7084261376612771282968) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 7822284277342989189172) (lf 1925339) (lf 1925339)) (node (lf 136904835899593) (lf 7231862348601457147924) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893331) (lf 3457381) (lf 8707908146763358076998) (lf 10268893331)) (node (lf 11363716799950966136852) (lf 6862945485923151052828) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 990909030104334484) (lf 1135043458961997944) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140203907735759) (lf 8707908119275567382548) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 990878240020267148) (lf 1116999920441557020) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738221977629) (lf 7084306415907579953182) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 8117360102938608271372) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905574121656) (lf 8707863086577828479002) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1597603) (lf 3293449) (lf 129755660517446) (lf 1597603)) (node (lf 11342766243) (lf 1026937276360065108) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 6862999537914772619308) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 8117414147233648443406) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879440525) (lf 3277117) (lf 120958896275516) (lf 11879440525)) (node (lf 61026049777679) (lf 1080958478769815576) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966989007) (lf 9150449853951027707962) (lf 14966989007) (lf 14966989007)) (node (lf 8255283307) (lf 129752305074196) (lf 8255283307) (lf 8255283307))) (node (node (lf 12349284502) (lf 3482023) (lf 129757271130206) (lf 12349284502)) (node (lf 1564839) (lf 8264925057125391384604) (lf 1564839) (lf 1564839)) (node (lf 999917328870719638) (lf 1144052859924365436) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 132507192074449) (lf 114359544709146) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 87421577519247) (lf 109964250382376) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 9150422816960100646942) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245099679) (lf 114358605185036) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816747) (lf 7231916400593078714404) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 127558247841886) (lf 11074183301)) (node (lf 3825541157) (lf 1135030260728823904) (lf 3825541157) (lf 3825541157)) (node (lf 12027736546106338197510) (lf 9371810775139363586092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777123) (lf 8781541969884674048014) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10403111059) (lf 3162443) (lf 8191291225207982391364) (lf 10403111059)) (node (lf 1071961176731410574) (lf 7822284261949826400280) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15101206735) (lf 9298122889031309770816) (lf 15101206735) (lf 15101206735)) (node (lf 1639370194860933164) (lf 8707709960891962720276) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 8043618172539877081226) (lf 3219847) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622761) (lf 7896071240443822080028) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 6051225687487578062860) (lf 14967070875) (lf 14967070875)) (node (lf 2007267) (lf 7305757414586021543962) (lf 2007267) (lf 2007267))) (node (node (lf 6510092319) (lf 878307492130979886) (lf 6510092319) (lf 6510092319)) (node (lf 9298023808194401697964) (lf 1080958479843557416) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 794719) (lf 81373390077966) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 8781532974780047196196) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 891803995751956615) (lf 3309861) (lf 108863462883376) (lf 891803995751956615)) (node (lf 1417261) (lf 1135043458626453624) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 9372062976718496792620) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500754985) (lf 8781695092272004923406) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117108257235077) (lf 3424599) (lf 8781713136357328388164) (lf 117108257235077)) (node (lf 132503030849705) (lf 1080989265095852056) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 1144030867007455316) (lf 14698569875) (lf 14698569875)) (node (lf 1135039063399415980) (lf 114359142055956) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 6241361933) (lf 131954482806808) (lf 6241361933) (lf 6241361933)) (node (lf 104466222637210) (lf 1080987066340999196) (lf 104466222637210) (lf 104466222637210)) (node (lf 139103322218715) (lf 8560027917512914272268) (lf 139103322218715) (lf 139103322218715)) (node (lf 7852433461) (lf 8560181047596826542106) (lf 7852433461) (lf 7852433461))) (node (node (lf 1351717) (lf 878307492936286266) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 900825489865179176) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 84671925010446) (lf 15369789603) (lf 15369789603)) (node (lf 8523735103) (lf 8781650068370359042084) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 1204357) (lf 1729451534196670528) (lf 108864805060676) (lf 1204357)) (node (lf 125906229436549) (lf 1144021520621748288) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304824) (lf 9371954888128416448552) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307497681061) (lf 127552879132686) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 95118293049477) (lf 3522869) (lf 8707908134668730171440) (lf 95118293049477)) (node (lf 130303739076749) (lf 6346436649659320827928) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9298023803242437673012) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 8191093040436098662420) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671546515) (lf 3506535) (lf 122059750096976) (lf 10671546515)) (node (lf 101716973625493) (lf 8264898035527627112476) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653250196) (lf 1080990369439334496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140203773485231) (lf 6493992588950267789338) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302559) (lf 878307491057238046) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 6420241643651337650206) (lf 68723839311901) (lf 68723839311901)) (node (lf 105784551419033653416149022) (lf 7231970430594467725324) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056315) (lf 8781713113267584204826) (lf 2056315) (lf 2056315)))) (node (node (node (lf 172037) (lf 3244301) (lf 122059750096976) (lf 172037)) (node (lf 11745419427) (lf 1135023667417153620) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 9297969755648862617644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074083391570215076) (lf 7674728318260832927758) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11812323468) (lf 3547567) (lf 130854501072956) (lf 11812323468)) (node (lf 91277957943850287122137102) (lf 7822203197156533583896) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714439) (lf 8486511182484352008250) (lf 16040714439) (lf 16040714439)) (node (lf 16040960235) (lf 7674638249566820237332) (lf 16040960235) (lf 16040960235))) (node (node (lf 85231410240267290920763402) (lf 3473779) (lf 130857722298476) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 8264952078723155656732) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 78074720927756) (lf 8255152219) (lf 8255152219)) (node (lf 132507057856689) (lf 127553684439066) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 122606218043535) (lf 131952669949963) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 1008916278297755678) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194702) (lf 129751768203276) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16846119099) (lf 8117360116132747804708) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3326229) (lf 130857453863016) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 131956697751652) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127008023044231) (lf 1144024268058640428) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608413863) (lf 120955809267726) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46730922074131) (lf 3211601) (lf 127556503011396) (lf 46730922074131)) (node (lf 35737416622125) (lf 9371810764144247308312) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948553) (lf 9298167925027583557696) (lf 16174948553) (lf 16174948553)) (node (lf 132507057873125) (lf 107762072190996) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (node (lf 12953526425) (lf 9150449837458353291292) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 8117261023746805940236) (lf 1810525) (lf 1810525)) (node (lf 1859795) (lf 8707709964190497603610) (lf 1859795) (lf 1859795))) (node (node (lf 6510092313) (lf 131954482987054) (lf 6510092313) (lf 6510092313)) (node (lf 9298023808193998979228) (lf 6862972514117985091624) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 794705) (lf 7674512145478718750734) (lf 794705) (lf 794705)) (node (lf 139104664527069) (lf 8781541981979301953572) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 145138219417606) (lf 3506473) (lf 8781541988576371720240) (lf 145138219417606)) (node (lf 33538393350157) (lf 5829873772398985314328) (lf 33538393350157) (lf 33538393350157)) (node (lf 647235) (lf 9150422825756193669166) (lf 647235) (lf 647235)) (node (lf 132506789404901) (lf 7231817312605183361044) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 6641530511650192507012) (lf 3178845) (lf 120959567364166) (lf 6641530511650192507012)) (node (lf 11879686313) (lf 9298275989428408090648) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 1135030264822464608) (lf 46734814781461) (lf 46734814781461)) (node (lf 61030076833839) (lf 8707800032884510294036) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 51131384569869) (lf 878297595318222876) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 8486529180390187106332) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 103363488743436) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114357) (lf 8191291202118238208026) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528357437477) (lf 1116999922454822970) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 9150449844055423057960) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 90169483231246) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140204511707358) (lf 107763951239216) (lf 140204511707358) (lf 140204511707358)))))) (node (node (node (node (node (lf 90117) (lf 8523849849) (lf 122057602613296) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1008913531800387648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9371810785588751483038) (lf 1026930677478359080) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930430971941) (lf 8117306060842591354894) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1155211) (lf 3457327) (lf 120958090969136) (lf 1155211)) (node (lf 59926403915789) (lf 7084252369413516525592) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328519692063621130) (lf 1080987067548958766) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132506789404873) (lf 8191048004439824875540) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7822230220957885309060) (lf 3162463) (lf 8191345269503022563398) (lf 7822230220957885309060)) (node (lf 132504104607913) (lf 6862900449926877265948) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510330785941) (lf 1144039663100477540) (lf 121510330785941) (lf 121510330785941)) (node (lf 13503584176538449985582) (lf 130851816718356) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 121506572230797) (lf 954870333855924252) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 1135039057962696732) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520916) (lf 122055186694156) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16443547829) (lf 127553684439066) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335431) (lf 3318163) (lf 127556503011396) (lf 1335431)) (node (lf 8412526040113556504708) (lf 125357748936804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1144046258022760488) (lf 581699) (lf 581699)) (node (lf 134705812644037) (lf 96766553096206) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9961593105863866925062) (lf 3506487) (lf 8117450201319434911804) (lf 9961593105863866925062)) (node (lf 1062952877965025420) (lf 1080956279746527256) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 9150593965840568942644) (lf 6375989319) (lf 6375989319)) (node (lf 8855486620552901755048) (lf 107762072190996) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1253401) (lf 3195245) (lf 8781650092559614853200) (lf 1253401)) (node (lf 1098981675520925844) (lf 6641602571436743295004) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122609976631495) (lf 9372063005305799114848) (lf 122609976631495) (lf 122609976631495)) (node (lf 8855513644349823500462) (lf 8117306067439661121562) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2080563215) (lf 1116999920575774750) (lf 2080563215) (lf 2080563215)) (node (lf 95509714830349899919622172) (lf 8264916051025648255006) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025195679) (lf 107761535320076) (lf 123710025195679) (lf 123710025195679)) (node (lf 8523833435) (lf 114360215797796) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 4630618117) (lf 3211535) (lf 1900648) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 1035951072684589152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954873085387358340) (lf 9150422824656682041388) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029942616135) (lf 8707745986390446866446) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13960085644) (lf 3293509) (lf 8781695117560772362300) (lf 13960085644)) (node (lf 131404458762415) (lf 7896017195049270280216) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 1008916280579457088) (lf 1712209) (lf 1712209)) (node (lf 1126030764565946594) (lf 8707655917696434176020) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 102815008792731) (lf 3408249) (lf 8781695135152958406748) (lf 102815008792731)) (node (lf 4362543145) (lf 8264979100320919928860) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 81373255860236) (lf 8255135771) (lf 8255135771)) (node (lf 8892402629997261095088) (lf 96767358402586) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 999903581552459918) (lf 878300894926897196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557073053) (lf 6641602578033813061672) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371950412022486253726) (lf 8781641047976964751372) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68727732019293) (lf 103365099356196) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1543626759) (lf 3178785) (lf 7674728336952530599984) (lf 1543626759)) (node (lf 128104984289445) (lf 1135033563021803622) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486466157489704943750) (lf 1080987067414741036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071984270166999206) (lf 8191345238716696985614) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 83417800140907063963435012) (lf 3375445) (lf 8707854102468317904964) (lf 83417800140907063963435012)) (node (lf 1369129474381430828) (lf 1080980469002698776) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5704933395) (lf 1117024661869101120) (lf 5704933395) (lf 5704933395)) (node (lf 139104127639725) (lf 8781532965983954173972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 33537051025421) (lf 878294296514854936) (lf 33537051025421) (lf 33537051025421)) (node (lf 9150449853405299277976) (lf 1035937875927810076) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718556701) (lf 90169349013516) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121131093) (lf 8117450182627737239578) (lf 8121131093) (lf 8121131093))) (node (node (lf 1297089473536032792) (lf 109964250480692) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4228341807) (lf 8412526037910170271784) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095056) (lf 8781316789903305113614) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139548161054703804) (lf 127554355527716) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 155655) (lf 8523817025) (lf 108864268189756) (lf 155655)) (node (lf 125905692565667) (lf 131954280783936) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362575921) (lf 1135017068535447592) (lf 4362575921) (lf 4362575921)) (node (lf 64328208785445) (lf 103363622961166) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1206980094170578948) (lf 3309873) (lf 130853695766576) (lf 1206980094170578948)) (node (lf 97318390243469) (lf 9150287705672744402968) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695883) (lf 1080966177230372916) (lf 1695883) (lf 1695883)) (node (lf 128108608430249) (lf 90169885884436) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5838675991) (lf 3375461) (lf 8560289158177139441734) (lf 5838675991)) (node (lf 1482805) (lf 6346436651858344083484) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 136355549610104) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192090799) (lf 8560289130689348747284) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 121508719730837) (lf 1035935127148740636) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860077) (lf 9372080982320913285148) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232471708) (lf 7231916387398939181068) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1693419988130267192) (lf 8560280126788628873242) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 1597579) (lf 3211529) (lf 120959567364166) (lf 1597579)) (node (lf 3154452519) (lf 138551888470140) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 134706081079461) (lf 8781442890692871716878) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 11745353871) (lf 3440955) (lf 8560181066288524214332) (lf 11745353871)) (node (lf 34637904994319) (lf 900814493674995736) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 1135039059573309492) (lf 6375989263) (lf 6375989263)) (node (lf 1925227) (lf 120956211920916) (lf 1925227) (lf 1925227))) (node (node (lf 101165338640532) (lf 3342701) (lf 129757136912476) (lf 101165338640532)) (node (lf 1564857) (lf 1080958479038251036) (lf 1564857) (lf 1564857)) (node (lf 122060220809366) (lf 1117024664419237990) (lf 122060220809366) (lf 122060220809366)) (node (lf 132507192107241) (lf 103364428267546) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 52228882915343) (lf 878300894658461736) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187757) (lf 9150395795362336374814) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025097375) (lf 8707745985290935238668) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980599019) (lf 127554355527716) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3326223) (lf 127558113624156) (lf 10000375941)) (node (lf 7046766631) (lf 131956429316192) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 1080969475228434476) (lf 1630279) (lf 1630279)) (node (lf 13208364209916567371846) (lf 8191246159524894654478) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 10134659219) (lf 3227975) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 855780697969049742) (lf 8264979098121896673304) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184724396580942) (lf 1117002671636545600) (lf 184724396580942) (lf 184724396580942)) (node (lf 68726792478765) (lf 103364025614356) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 8043492070650799079562) (lf 3506553) (lf 8781713150650979549278) (lf 8043492070650799079562)) (node (lf 8120639529) (lf 9297996768450533867548) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 8117234002149041668108) (lf 14832853147) (lf 14832853147)) (node (lf 811091) (lf 8707655920994969059354) (lf 811091) (lf 811091))) (node (node (lf 6509813789) (lf 131954482970668) (lf 6509813789) (lf 6509813789)) (node (lf 139100905971869) (lf 7822194198753371848744) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338141) (lf 8781713105571002810380) (lf 6510338141) (lf 6510338141)) (node (lf 8389369917) (lf 107763145932836) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 13355835527) (lf 3457315) (lf 8560172052492199690288) (lf 13355835527)) (node (lf 1044931881915957412) (lf 138554572824700) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035269) (lf 1135039059036438572) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 8560289127390813863950) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 3490133) (lf 8781650085962545086532) (lf 117108525670547)) (node (lf 132503030849709) (lf 9150593950447406153752) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 9372062987713613070400) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 8560181044298291658772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 4093878293) (lf 878307490654584856) (lf 4093878293) (lf 4093878293)) (node (lf 105016045559963) (lf 1144024266984898588) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492372788973043740) (lf 90169349013516) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389566517) (lf 8781532969282489057306) (lf 8389566517) (lf 8389566517))) (node (node (lf 15235063971) (lf 131954483036212) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 8264979106917989695528) (lf 8523341871) (lf 8523341871)) (node (lf 7181475939) (lf 7231817309306648477710) (lf 7181475939) (lf 7181475939)) (node (lf 1139544861982818492) (lf 8707854084876131860516) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389402689) (lf 127555966140476) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 1135012668542779456) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115557171377) (lf 1080987067146305576) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425541) (lf 1163278) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10537246853) (lf 3424565) (lf 8781641067768174051376) (lf 10537246853)) (node (lf 130304007577741) (lf 900806797093486616) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794187) (lf 8412580087702768582708) (lf 1794187) (lf 1794187)) (node (lf 136904835899561) (lf 7305649324896429572116) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10671562903) (lf 3359079) (lf 8781695123058330501190) (lf 10671562903)) (node (lf 11363716797751741415444) (lf 7084306414808068325404) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1098999269653364884) (lf 1144050658216755320) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140203907735727) (lf 8781695095570539806740) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 990895282651873428) (lf 1135014318951071772) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723839311925) (lf 900812295054360606) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 8560081960708442816524) (lf 69825498701855) (lf 69825498701855)) (node (lf 16712106168) (lf 8781650062872800903194) (lf 16712106168) (lf 16712106168)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 130855172161606) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 1035944475614822484) (lf 11745435815) (lf 11745435815)) (node (lf 1459221260487139394) (lf 7084360466799689891884) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9003074085041039229092) (lf 8560136005003482988558) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14026924173) (lf 3309885) (lf 122058407919676) (lf 14026924173)) (node (lf 61027123585039) (lf 9150359763266782461976) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040730831) (lf 9298023806540972556346) (lf 16040730831) (lf 16040730831)) (node (lf 7449960547) (lf 130851816718356) (lf 7449960547) (lf 7449960547))) (node (node (lf 12349284500) (lf 3359091) (lf 130856782774366) (lf 12349284500)) (node (lf 1564823) (lf 1080959578549895196) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 9372081032898448162936) (lf 1794139) (lf 1794139)) (node (lf 132507192074417) (lf 1261594) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 105014032031887) (lf 954870334661230632) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399665309) (lf 900825489194090526) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612319) (lf 120955675049996) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816731) (lf 7305703376888051138596) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 129757271130206) (lf 13221666949)) (node (lf 7046766629) (lf 1135030264486920288) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504384708614) (lf 1008916279237279788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608643271) (lf 114358739402766) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14161240211) (lf 3195211) (lf 8560226106682844512324) (lf 14161240211)) (node (lf 1071961176664227982) (lf 8265006119719660945432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948559) (lf 8412724209487914467392) (lf 16174948559) (lf 16174948559)) (node (lf 1639378441399517228) (lf 8781496937186935144468) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 8265006121918684200988) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 84671790792716) (lf 14698569883) (lf 14698569883)) (node (lf 2007251) (lf 103364428267546) (lf 2007251) (lf 2007251))) (node (node (lf 4362313753) (lf 109964250431534) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808194401697948) (lf 9150359772062875484200) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510321745) (lf 6936642382528994508814) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180253) (lf 108862657576996) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1188972293469028356) (lf 3375401) (lf 8117459201921619902512) (lf 1188972293469028356)) (node (lf 33538393350181) (lf 1144050654123114616) (lf 33538393350181) (lf 33538393350181)) (node (lf 127556839325892) (lf 9372080991117006307372) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500738601) (lf 8781713106670514438158) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136316053) (lf 3473751) (lf 114362497499206) (lf 117110136316053)) (node (lf 12953460911) (lf 1080990364607496216) (lf 12953460911) (lf 12953460911)) (node (lf 8043744303020015894674) (lf 1144031966519083094) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135037413930598572) (lf 8117504222524730900500) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6241624093) (lf 1116999920173121560) (lf 6241624093) (lf 6241624093)) (node (lf 137451705696443) (lf 9150593952646429409308) (lf 137451705696443) (lf 137451705696443)) (node (lf 123709890977949) (lf 8707601870102859120652) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980582645) (lf 8707755000186771390490) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528088969251) (lf 109964250529850) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575583) (lf 8265006128515753967656) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 8191048001141289992206) (lf 15772475619) (lf 15772475619)) (node (lf 140204578824415) (lf 8781695104366632828964) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1335429) (lf 1729450434685042752) (lf 114362363281476) (lf 1335429)) (node (lf 6641602578041397330052) (lf 116561655914580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115624304816) (lf 1080989266169593896) (lf 106115624304816) (lf 106115624304816)) (node (lf 125909316706469) (lf 129751902421006) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 774704907278172292) (lf 3359031) (lf 8781695110963702595632) (lf 774704907278172292)) (node (lf 130304812884109) (lf 7084306412609045069848) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 9371810779537410097204) (lf 5436465223) (lf 5436465223)) (node (lf 132506789159081) (lf 8707601874500905631764) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429642899) (lf 3539303) (lf 127557308317776) (lf 14429642899)) (node (lf 103915996881045) (lf 8486258964412544385052) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1117024664016584800) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 6936714446720102334490) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080595991) (lf 109964250300446) (lf 2080595991) (lf 2080595991)) (node (lf 33538661785629) (lf 6641602572536254922782) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664121374) (lf 103363488743436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849851) (lf 96768029491236) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 303109) (lf 3260685) (lf 129756331606096) (lf 303109)) (node (lf 15503515811) (lf 131955758227542) (lf 15503515811) (lf 15503515811)) (node (lf 125908377215173) (lf 9371756731943835041836) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 107761669537806) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13959807116) (lf 3178821) (lf 8191345264005464424508) (lf 13959807116)) (node (lf 11142328850567594819598) (lf 8264925054926368129048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893165199) (lf 1080987068354265146) (lf 13893165199) (lf 13893165199)) (node (lf 15906726115) (lf 96766955749396) (lf 15906726115) (lf 15906726115))) (node (node (lf 85232590831888008332066826) (lf 3506547) (lf 8560289170271767347292) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 1080962877084827676) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 6936615359831718608908) (lf 6241869851) (lf 6241869851)) (node (lf 132507057660081) (lf 129752707727386) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 122608365592719) (lf 131952670171176) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021021) (lf 1144024267119116318) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265145767599913156766) (lf 130851279847436) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9372081034554964132026) (lf 8191147092427720228900) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 122887) (lf 3162395) (lf 130857722298476) (lf 122887)) (node (lf 97318121824421) (lf 1117018065000661092) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489772093634) (lf 8412670155297269645356) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407143526599) (lf 122055320911886) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29139004497941) (lf 3244369) (lf 129755526299716) (lf 29139004497941)) (node (lf 35737416622121) (lf 1008916277895102488) (lf 35737416622121) (lf 35737416622121)) (node (lf 16175079633) (lf 9371954901322555981888) (lf 16175079633) (lf 16175079633)) (node (lf 139104396091627) (lf 8117450179329202356244) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6241361947) (lf 3211649) (lf 6241361947) (lf 6241361947)) (node (lf 16711688377) (lf 9298023790048298139676) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 8191048000041778364428) (lf 51133398294557) (lf 51133398294557)) (node (lf 137455329886418) (lf 8781496940485470027802) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 1297071879068287000) (lf 1116999921649516590) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1564735) (lf 8264925063722461151272) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 81373390077966) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664527037) (lf 114360215797796) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 145138219417604) (lf 3522857) (lf 114361021104176) (lf 145138219417604)) (node (lf 59927477755949) (lf 6198808653873847435288) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 8265006131814288850990) (lf 745551) (lf 745551)) (node (lf 136904835916005) (lf 7305604288900155785236) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822122132367603810436) (lf 3195229) (lf 122059079008326) (lf 7822122132367603810436)) (node (lf 12953460909) (lf 9372062965723380514840) (lf 12953460909) (lf 12953460909)) (node (lf 64327672045637) (lf 1144037464077221984) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826438324271) (lf 120956211920916) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86322065875085) (lf 878300893853155356) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026805) (lf 1080989265364287516) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 107761535320076) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549861) (lf 8560226083593100328986) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528894308389) (lf 109964250579008) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 9298023796645367906344) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 6493992582353198022670) (lf 1876069) (lf 1876069)) (node (lf 140204511707326) (lf 108863462883376) (lf 140204511707326) (lf 140204511707326)))))) (node (node (node (node (node (lf 155653) (lf 8523849825) (lf 127555160834096) (lf 155653)) (node (lf 95119098552483) (lf 1026927930309902400) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 1035937876733116456) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 8191093037137563779086) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1171595) (lf 3178801) (lf 122057602613296) (lf 1171595)) (node (lf 59927477723149) (lf 900805697581842456) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695939) (lf 1117024660661141550) (lf 1695939) (lf 1695939)) (node (lf 132506789404841) (lf 8559982885914686996500) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1237015) (lf 3318163) (lf 8560280150977884684358) (lf 1237015)) (node (lf 16174686377) (lf 7084261378811794538524) (lf 16174686377) (lf 16174686377)) (node (lf 117112149942421) (lf 131956832010342) (lf 117112149942421) (lf 117112149942421)) (node (lf 13503584176538181550126) (lf 8191345242015231868948) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 121508719730843) (lf 963877533110681628) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 1144046257217454108) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197329564) (lf 127552744914956) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16443416757) (lf 129752707727386) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597575) (lf 3547567) (lf 129755526299716) (lf 1597575)) (node (lf 8412526040113757855876) (lf 126457260564582) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 680003) (lf 9298275998224501112872) (lf 680003) (lf 680003)) (node (lf 134705812644005) (lf 8117360104038119899150) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9961593105864873598986) (lf 3522871) (lf 8560172059089269456956) (lf 9961593105864873598986)) (node (lf 1062952877763625100) (lf 6641602569237720039448) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 9150611980239078457396) (lf 7449731143) (lf 7449731143)) (node (lf 9150634525732254580904) (lf 108861583835156) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 204823) (lf 3244397) (lf 8707908152260916215888) (lf 204823)) (node (lf 1098979476296204436) (lf 6862963500321660567580) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211661586583) (lf 9372081019704308629600) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372026984762365821102) (lf 8191093043734633545754) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6375596055) (lf 1135014319085289502) (lf 6375596055) (lf 6375596055)) (node (lf 95509714816837451367415836) (lf 9371720695450234617886) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862871) (lf 8117450174931155845132) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833403) (lf 1343524) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483200005) (lf 3244303) (lf 1933420) (lf 2483200005)) (node (lf 1384489) (lf 131956428505099) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 9297996777246626889772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 8781532962685419290638) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 3342661) (lf 108864805060676) (lf 1204243)) (node (lf 131403519221903) (lf 8264952076524132401176) (lf 131403519221903) (lf 131403519221903)) (node (lf 184724396580942) (lf 1026930679088971840) (lf 184724396580942) (lf 184724396580942)) (node (lf 1941613) (lf 8781442893991406600212) (lf 1941613) (lf 1941613))) (node (node (lf 120407194837147) (lf 3424633) (lf 8781713149551467921500) (lf 120407194837147)) (node (lf 4362543129) (lf 8412553052910864777244) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 6493920523659648335884) (lf 14967087323) (lf 14967087323)) (node (lf 1085498367919390896) (lf 8117360110635189665818) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 999903581552427150) (lf 109964250415148) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139101174472877) (lf 6862963506918730334248) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 8707863078881247084556) (lf 1843297) (lf 1843297)) (node (lf 8389566557) (lf 8117414159328276348964) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 4764852231) (lf 3211553) (lf 107763951239216) (lf 4764852231)) (node (lf 128105521160357) (lf 136355549110392) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 9371954890327439704108) (lf 114912455614661) (lf 114912455614661)) (node (lf 1044962122311188646) (lf 8560280120191559106574) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 83418980732527781374738436) (lf 3391829) (lf 8781641078763290329156) (lf 83418980732527781374738436)) (node (lf 1369129474381430824) (lf 8412724187497681911832) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6107619411) (lf 1135039060378615872) (lf 6107619411) (lf 6107619411)) (node (lf 139104396091621) (lf 108861583835156) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51129237069837) (lf 878300893584719896) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 131954818383900) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 6493992581253686394892) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8121131061) (lf 8191237158922709663770) (lf 8121131061) (lf 8121131061))) (node (node (lf 1335331) (lf 954870335466537012) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 1080962877890134056) (lf 4228341791) (lf 4228341791)) (node (lf 15101313232) (lf 6051225688587089690638) (lf 15101313232) (lf 15101313232)) (node (lf 1139548161054572732) (lf 129753378816036) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 286727) (lf 8523620417) (lf 1540156) (lf 286727)) (node (lf 125906229436579) (lf 131954483134528) (lf 125906229436579) (lf 125906229436579)) (node (lf 532541) (lf 1144024267790204968) (lf 532541) (lf 532541)) (node (lf 107598678076773038304280644) (lf 107761669537806) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1206988890263601156) (lf 3326257) (lf 8191345257408394657840) (lf 1206988890263601156)) (node (lf 130304007577765) (lf 6346391613663047041048) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 9297996781644673400884) (lf 1794243) (lf 1794243)) (node (lf 136905372803301) (lf 6493992585651732906004) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5838659603) (lf 3391845) (lf 8707863110767084290118) (lf 5838659603)) (node (lf 33538661720085) (lf 6420223628153316507676) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 138554572865660) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735783) (lf 8707863083279293595668) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 121508719730829) (lf 131951865454620) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 6346436652957855711262) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 7305703363693911605260) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 8707854079378573721626) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335443) (lf 3227913) (lf 122059079008326) (lf 1335443)) (node (lf 6912548903) (lf 139651400097918) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 8264925065921484406828) (lf 1728707) (lf 1728707)) (node (lf 130307497435301) (lf 7231970431693979353102) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13892837519) (lf 3473723) (lf 8781541995173441486908) (lf 13892837519)) (node (lf 61027123601455) (lf 7822194189957278826520) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449731087) (lf 900825491073138746) (lf 7449731087) (lf 7449731087)) (node (lf 7449976939) (lf 122055723565076) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268885140) (lf 3285391) (lf 130856648556636) (lf 10268885140)) (node (lf 1515687) (lf 9150359765465805717532) (lf 1515687) (lf 1515687)) (node (lf 118211594469526) (lf 1135043461646352504) (lf 118211594469526) (lf 118211594469526)) (node (lf 132507192107217) (lf 107762474844186) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 52228882882575) (lf 878304193193394216) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187741) (lf 8264979101420431556638) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862815) (lf 8781532961585907662860) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 129753378816036) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074117765) (lf 3358995) (lf 129757136912476) (lf 11074117765)) (node (lf 3288670245) (lf 1117015862219309152) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 9150449846254446313516) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208364209916567371814) (lf 8560181040999756775438) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 10403094675) (lf 3293511) (lf 8781541999571487998020) (lf 10403094675)) (node (lf 1071961176731410598) (lf 9150422813661565763608) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 22549364817) (lf 1135017070146060352) (lf 22549364817) (lf 22549364817)) (node (lf 68726792429613) (lf 8117414150532183326740) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 8043618172539944263818) (lf 3539321) (lf 8781713156148537688168) (lf 8043618172539944263818)) (node (lf 8120639513) (lf 900825489059872796) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 8191020978444014092300) (lf 14967070931) (lf 14967070931)) (node (lf 1666398940121808978) (lf 8781442897289941483546) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 4362330137) (lf 1116999921515298860) (lf 4362330137) (lf 4362330137)) (node (lf 139100905906333) (lf 8264916056523206393896) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510338129) (lf 5682263785514463297550) (lf 6510338129) (lf 6510338129)) (node (lf 68727329366109) (lf 8117450188125295378468) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 8707746005082144538672) (lf 13355901063)) (node (lf 1044936280432255142) (lf 139654084452478) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1044949476249747652) (lf 1144046258291195948) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500755045) (lf 8781650056275731136526) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283283) (lf 3359063) (lf 8707908145663846449220) (lf 117110136283283)) (node (lf 106114751783081) (lf 9298167903037351002136) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 9372081002112122585152) (lf 14698602707) (lf 14698602707)) (node (lf 1135039063399416036) (lf 8707754996888236507156) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 6241361941) (lf 109964250251288) (lf 6241361941) (lf 6241361941)) (node (lf 138001528627387) (lf 8412724189696705167388) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492374438441811996) (lf 8117306059743079727116) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 7852564565) (lf 108861986488346) (lf 7852564565) (lf 7852564565))) (node (node (lf 15235080355) (lf 1116999922052169780) (lf 15235080355) (lf 15235080355)) (node (lf 8523341855) (lf 8486340035802906968104) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 7305604285601620901902) (lf 15504023779) (lf 15504023779)) (node (lf 2089087) (lf 8781641061171104284708) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 8120967233) (lf 129754989428796) (lf 1106053)) (node (lf 125905424130181) (lf 1135014321366990912) (lf 125905424130181) (lf 125905424130181)) (node (lf 869299194305118384) (lf 9150593959243499175976) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425509) (lf 120955809267726) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 11610988677) (lf 3473717) (lf 8560289146082511536176) (lf 11610988677)) (node (lf 103915460010125) (lf 8264852997332330070040) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925259) (lf 1080969475765305396) (lf 1925259) (lf 1925259)) (node (lf 128108474212521) (lf 90169885884436) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268893319) (lf 3408231) (lf 8781713137456840015942) (lf 10268893319)) (node (lf 103916265447589) (lf 900812294920142876) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 1144052857240010876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140203773485287) (lf 8781713109969049321492) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 990895282651873420) (lf 878300893987373086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221912093) (lf 8264898036627138740254) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364418591) (lf 8707655913298387664908) (lf 69825364418591) (lf 69825364418591)) (node (lf 136905574121656) (lf 8707908122574102265882) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1704016) (lf 1089541)) (node (lf 11342766215) (lf 131955624009812) (lf 11342766215) (lf 11342766215)) (node (lf 1459212463387459588) (lf 8264952087519248678956) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8707908163813707907236) (lf 8781496933888400261134) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14027202703) (lf 3326269) (lf 127555966140476) (lf 14027202703)) (node (lf 11142112670088899641358) (lf 9297933715856727310360) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448463) (lf 9371810782835944980538) (lf 14027448463) (lf 14027448463)) (node (lf 8255299691) (lf 7231916391796985692180) (lf 8255299691) (lf 8255299691))) (node (node (lf 1269787) (lf 3391859) (lf 129757942218856) (lf 1269787)) (node (lf 1368215) (lf 6862999529118679597084) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 5460875833932270125068) (lf 6376104027) (lf 6376104027)) (node (lf 132507191877809) (lf 120956614574106) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 122606218076303) (lf 1008913530189774888) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021045) (lf 8265006123018195828766) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 122055186694156) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816699) (lf 7674638258362913259556) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221798021) (lf 3227925) (lf 130856782774366) (lf 13221798021)) (node (lf 3825606697) (lf 1144037459983581280) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 131954818514988) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777095) (lf 8117504219226196017166) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 945840594210685075) (lf 3342667) (lf 120959433146436) (lf 945840594210685075)) (node (lf 1450033) (lf 1080969473886257176) (lf 1450033) (lf 1450033)) (node (lf 132506252353737) (lf 1080987068756918336) (lf 132506252353737) (lf 132506252353737)) (node (lf 13429788191944845590572) (lf 7305793440084505690132) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 8486367050803601473564) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 6936669403027247153164) (lf 16846119067) (lf 16846119067)) (node (lf 2056419) (lf 8117414153830718210074) (lf 2056419) (lf 2056419))) (node (node (lf 6509797401) (lf 1008913530592428078) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808194401632412) (lf 9297933724652820332584) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510321745) (lf 7231790287708884205582) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180221) (lf 8117459195324550135844) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 145137145528324) (lf 3408169) (lf 8191246178216592326704) (lf 145137145528324)) (node (lf 26941055082509) (lf 1144050657881211000) (lf 26941055082509) (lf 26941055082509)) (node (lf 127557309112518) (lf 900818893197967406) (lf 127557309112518) (lf 127557309112518)) (node (lf 1621353597059760168) (lf 6051225691885624573972) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 117110136348821) (lf 3490135) (lf 8191291226307494019142) (lf 117110136348821)) (node (lf 132504104607919) (lf 1117024659184746520) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 131956429357152) (lf 1744981) (lf 1744981)) (node (lf 1135039063399366828) (lf 8191291198819703324692) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 51129237020685) (lf 1135014318682636312) (lf 51129237020685) (lf 51129237020685)) (node (lf 137451571470490) (lf 9298167905236374257692) (lf 137451571470490) (lf 137451571470490)) (node (lf 139103053766869) (lf 8781388846397831544844) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114405) (lf 114359544709146) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528357404707) (lf 1035935129162006586) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114341567) (lf 8412580081105698816040) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 8559982882616152113166) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824383) (lf 8781713118765142343716) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1605700) (lf 1597573)) (node (lf 8412526040113757855906) (lf 117661167542358) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624272048) (lf 1080990365681238056) (lf 106115624272048) (lf 106115624272048)) (node (lf 134706081112293) (lf 130851414065166) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1171471) (lf 3408183) (lf 8781713125362212110384) (lf 1171471)) (node (lf 846773498580074636) (lf 900812294651707416) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 1144024268595511348) (lf 6376005711) (lf 6376005711)) (node (lf 136904835670185) (lf 8781388850795878055956) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671546503) (lf 3309929) (lf 129756331606096) (lf 10671546503)) (node (lf 134702859460773) (lf 1080956280014962716) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641470535) (lf 1135039062526099552) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773255855) (lf 7231862351899992031258) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2080595983) (lf 1008913529518686238) (lf 2080595983) (lf 2080595983)) (node (lf 68723570810925) (lf 6862963501421172195358) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424395685918) (lf 8117414146134136815628) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389615723) (lf 103365099356196) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 565253) (lf 3293453) (lf 130855843250256) (lf 565253)) (node (lf 11745419399) (lf 1117010368419266646) (lf 11745419399) (lf 11745419399)) (node (lf 117111478853765) (lf 7084387488397454164012) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 8117450176030667472910) (lf 1892455) (lf 1892455))) (node (node (lf 114361021612172) (lf 3195205) (lf 8560280145480326545468) (lf 114361021612172)) (node (lf 97318524477583) (lf 9150368770466037219352) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845519) (lf 9150593969139103825978) (lf 16040845519) (lf 16040845519)) (node (lf 16846266603) (lf 8117360107336654782484) (lf 16846266603) (lf 16846266603))) (node (node (lf 85232590957989897477251082) (lf 3539315) (lf 8707863122861712195676) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 9297969746852769595420) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 7231763265011608305676) (lf 8255168603) (lf 8255168603)) (node (lf 132506789224625) (lf 130852219371546) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 855771350710796430) (lf 131954482937896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557138605) (lf 8412724190796216795166) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194654) (lf 8191345237617185357836) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2072701) (lf 8781442902787499622436) (lf 2072701) (lf 2072701)))) (node (node (node (lf 188423) (lf 3195163) (lf 7231970450385677025328) (lf 188423)) (node (lf 128104447402149) (lf 1135032463510175844) (lf 128104447402149) (lf 128104447402149)) (node (lf 7896134315035445444742) (lf 8265105209906579554348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 127008828350631) (lf 127552879132686) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46731190542357) (lf 3260753) (lf 130855037943876) (lf 46731190542357)) (node (lf 35737416605737) (lf 131954818351128) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080987069898670280) (lf 1080989267780206656) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057873069) (lf 8191237155624174780436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 15944730714125) (lf 3277185) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 9371810766343270563868) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 8559982881516640485388) (lf 68725987057749) (lf 68725987057749)) (node (lf 2007157) (lf 7305793443383040573466) (lf 2007157) (lf 2007157))) (node (node (lf 1297089471254331416) (lf 1135014320159031342) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362592315) (lf 1080959579355201576) (lf 4362592315) (lf 4362592315)) (node (lf 123709958095056) (lf 8191020979543525720078) (lf 123709958095056) (lf 123709958095056)) (node (lf 139104664395965) (lf 8191291207615796346916) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 106507) (lf 3440941) (lf 8117504237917893689392) (lf 106507)) (node (lf 59926672416781) (lf 6346382606463792283672) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 1080969475362652206) (lf 876623) (lf 876623)) (node (lf 128108608659657) (lf 7674539170375017906196) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7822230220957885309074) (lf 3244381) (lf 127556637229126) (lf 7822230220957885309074)) (node (lf 132504104607917) (lf 9372080980121890029592) (lf 132504104607917) (lf 132504104607917)) (node (lf 51132995510293) (lf 1035953272043389028) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438291503) (lf 122055723565076) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 103914386186389) (lf 878304192388087836) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026797) (lf 9371972895929856196636) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890928797) (lf 108861046964236) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549845) (lf 8707800036183045177370) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528894341157) (lf 954870336271843392) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 9371810772940340330536) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520133) (lf 6936714440123032567822) (lf 59930162520133) (lf 59930162520133)) (node (lf 140204511576254) (lf 114361021104176) (lf 140204511576254) (lf 140204511576254)))))) (node (node (node (node (node (lf 548869) (lf 8523849793) (lf 129754184122416) (lf 548869)) (node (lf 125905424130211) (lf 1035935129564659776) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362575929) (lf 131954818482216) (lf 4362575929) (lf 4362575929)) (node (lf 64328745918533) (lf 8560027918612425900046) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1269899) (lf 3211569) (lf 127555160834096) (lf 1269899)) (node (lf 11068532865974057410596) (lf 8264843990133075312664) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1794255) (lf 7084387492795500675124) (lf 1794255) (lf 1794255)) (node (lf 136904835915977) (lf 8707556838504631844884) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1677910035) (lf 3342687) (lf 8707854103567829532742) (lf 1677910035)) (node (lf 16174817457) (lf 8264852999531353325596) (lf 16174817457) (lf 16174817457)) (node (lf 134705007206597) (lf 1117019164847833190) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192090855) (lf 8560280123490093989908) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 103914386137229) (lf 1008913529384468508) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860085) (lf 9298275991627431346204) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520860) (lf 129751768203276) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9298276040562678857908) (lf 130852219371546) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1204363) (lf 3383707) (lf 130855037943876) (lf 1204363)) (node (lf 1368103) (lf 16107765955) (lf 1368103) (lf 1368103)) (node (lf 811075) (lf 9372062974519473537064) (lf 811075) (lf 811075)) (node (lf 128108474179749) (lf 8191147080333092323342) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10671480967) (lf 3359035) (lf 8781532987974186729532) (lf 10671480967)) (node (lf 1433647) (lf 6862963498122637312024) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 9371972909123995729972) (lf 5302181903) (lf 5302181903)) (node (lf 9150666052579047833768) (lf 114359142055956) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 204821) (lf 3260781) (lf 122060555403356) (lf 204821)) (node (lf 1098981675319459988) (lf 7084324429206577840156) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122609976533143) (lf 1080990369707769956) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762097385646) (lf 8707601877799440515098) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4228112399) (lf 1144021518340046878) (lf 4228112399) (lf 4228112399)) (node (lf 95509714830349899516968988) (lf 1080959578684112926) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025162911) (lf 8191237151226128269324) (lf 123710025162911) (lf 123710025162911)) (node (lf 8255266875) (lf 120957285662756) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630683653) (lf 3260687) (lf 1949806) (lf 4630683653)) (node (lf 2751782949) (lf 131956428857440) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 900825490133614636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365639) (lf 108861181181966) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1812111379) (lf 3162439) (lf 8117459212916736180292) (lf 1812111379)) (node (lf 131403384938639) (lf 1080962876816392216) (lf 131403384938639) (lf 131403384938639)) (node (lf 184724396580942) (lf 1035937878343729216) (lf 184724396580942) (lf 184724396580942)) (node (lf 68726792478821) (lf 7231970434992514236436) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 120409073901723) (lf 3449251) (lf 8707908159957497610334) (lf 120409073901723)) (node (lf 8120705081) (lf 8486340029205837201436) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 6936642381429482881036) (lf 14832853203) (lf 14832853203)) (node (lf 1085498367650955440) (lf 8191147086930162090010) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2080612377) (lf 1008913530458210348) (lf 2080612377) (lf 2080612377)) (node (lf 139101174472861) (lf 7084324435803647606824) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051153) (lf 8707908114877520871436) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389501021) (lf 8781496945983028166692) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 10134610055) (lf 3277089) (lf 8117450194722365145136) (lf 10134610055)) (node (lf 128105521225897) (lf 136355549569144) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147973) (lf 9371972904725949218860) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071984270166769830) (lf 8707854072781503954958) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 117108257235091) (lf 3424597) (lf 8560289157077627813956) (lf 117108257235091)) (node (lf 1369129474381414440) (lf 8486511163792654336024) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150867) (lf 1144046259633373248) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 8117459186528457113620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 51131384569883) (lf 837753102903230488) (lf 51131384569883) (lf 51131384569883)) (node (lf 1414197357364871227) (lf 1117002669220626460) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 12839366271999406669852) (lf 6936714439023520940044) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389566565) (lf 8560172040397571784730) (lf 8389566565) (lf 8389566565))) (node (node (lf 1306097770557636643) (lf 1008913530995081268) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 8523341883) (lf 7084387486198430908456) (lf 8523341883) (lf 8523341883)) (node (lf 15101296848) (lf 84671925010446) (lf 15101296848) (lf 15101296848)) (node (lf 1139548160517701820) (lf 130852890460196) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548871) (lf 8389599329) (lf 120958896275516) (lf 548871)) (node (lf 95119098552453) (lf 1116998270033264704) (lf 95119098552453) (lf 95119098552453)) (node (lf 532537) (lf 1080980470076440616) (lf 532537) (lf 532537)) (node (lf 107598678076773038304280612) (lf 108861181181966) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1206988891270258698) (lf 3375413) (lf 8560280138883256778800) (lf 1206988891270258698)) (node (lf 103915728511117) (lf 6862900447727854010392) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925315) (lf 900825490670485556) (lf 1925315) (lf 1925315)) (node (lf 132506789388489) (lf 6936714443421567451156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5838725143) (lf 3424613) (lf 8781650087062056714310) (lf 5838725143)) (node (lf 11363716799950966136868) (lf 6641584557038233780252) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1098999269653364932) (lf 139654084493438) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192058031) (lf 8781650059574266019860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 846763051944411276) (lf 131954482839580) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738221977645) (lf 6862945487022662680606) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 96766418878476) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712106216) (lf 8781641055673546145818) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 1597587) (lf 3260681) (lf 127556637229126) (lf 1597587)) (node (lf 6912598055) (lf 1008922877850550356) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 1080959579623637036) (lf 1859779) (lf 1859779)) (node (lf 134705543946405) (lf 7305757407988951777294) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7600842271574514024582) (lf 3522875) (lf 114361826410556) (lf 7600842271574514024582)) (node (lf 61026184060943) (lf 8264916047727113371672) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448519) (lf 8265006138411358617658) (lf 14027448519) (lf 14027448519)) (node (lf 7315742819) (lf 127553281785876) (lf 7315742819) (lf 7315742819))) (node (node (lf 101165338640532) (lf 3309935) (lf 127558247841886) (lf 101165338640532)) (node (lf 1515671) (lf 6862972507520915324956) (lf 1515671) (lf 1515671)) (node (lf 122060220711062) (lf 1144050660901109880) (lf 122060220711062) (lf 122060220711062)) (node (lf 132507192107185) (lf 108861986488346) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 52231030431759) (lf 878307491728326696) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 8486340030305348829214) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612375) (lf 108861046964236) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980598971) (lf 130852890460196) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3391763) (lf 130856648556636) (lf 13221601413)) (node (lf 57727649128485) (lf 1117015865977405536) (lf 57727649128485) (lf 57727649128485)) (node (lf 12027664488512300269574) (lf 9298023798844391161900) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13208337187768711561254) (lf 8707754993589701623822) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 14161191059) (lf 3342663) (lf 8117504248913009967172) (lf 14161191059)) (node (lf 1071953480082833550) (lf 900825488791437336) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448521) (lf 1144024269400817728) (lf 14027448521) (lf 14027448521)) (node (lf 1639378441399517284) (lf 8560136008302017871892) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 8043618171440365453450) (lf 3187075) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 7822284264148849655836) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 8559955859918876213260) (lf 16846151899) (lf 16846151899)) (node (lf 2056437) (lf 7231970438291049119770) (lf 2056437) (lf 2056437))) (node (node (lf 6509813785) (lf 1135014320024813612) (lf 6509813785) (lf 6509813785)) (node (lf 7084401006900703232156) (lf 8412490009113151242280) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510338129) (lf 6051198666989325418510) (lf 6510338129) (lf 6510338129)) (node (lf 68726792364093) (lf 8191237164420267802660) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 8781532981377116962864) (lf 13356032135)) (node (lf 1044936280432255140) (lf 1135043454868357240) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114362699792580) (lf 9298276000423524368428) (lf 114362699792580) (lf 114362699792580)) (node (lf 57731273498665) (lf 8707908115977032499214) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 117108525703317) (lf 3408215) (lf 8781695121958818873412) (lf 117108525703317)) (node (lf 11879702697) (lf 9371954879332323426328) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 1008922878186094676) (lf 14430134419) (lf 14430134419)) (node (lf 1080994218402152620) (lf 8781541973183208931348) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 4093878285) (lf 1026927927625547800) (lf 4093878285) (lf 4093878285)) (node (lf 138001394393243) (lf 8486511165991677591580) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890978005) (lf 8191093036038052151308) (lf 123709890978005) (lf 123709890978005)) (node (lf 7852564533) (lf 8191246166121964421146) (lf 7852564533) (lf 7852564533))) (node (node (lf 124255955353763) (lf 1135014320561684532) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953575611) (lf 1080966176425066536) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 7674539167076483022862) (lf 15772459235) (lf 15772459235)) (node (lf 8523735135) (lf 8707863092075386617892) (lf 8523735135) (lf 8523735135))))) (node (node (node (node (lf 1138821) (lf 1729451534465105984) (lf 130854501072956) (lf 1138821)) (node (lf 125906229502117) (lf 1144019867797536832) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 9298167911833444024360) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497681093) (lf 122055320911886) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 11611119757) (lf 3506485) (lf 8707863098672456384560) (lf 11611119757)) (node (lf 130304812884133) (lf 1080950782188306456) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053962173398139018) (lf 9150449850652492824628) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 136905372803273) (lf 8117306064141126238228) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429659287) (lf 3457383) (lf 120960238452816) (lf 14429659287)) (node (lf 103916265447573) (lf 7822176177757792567324) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 1080987070233313366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 131407411994799) (lf 90170288537626) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 990895282651824268) (lf 878304192522305566) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723839311917) (lf 1080956280149180446) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664186958) (lf 8781442889593360089100) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16712007864) (lf 8781695098869074690074) (lf 16712007864) (lf 16712007864)))) (node (node (node (lf 106501) (lf 3195149) (lf 120960238452816) (lf 106501)) (node (lf 15503532199) (lf 1117009268907638868) (lf 15503532199) (lf 15503532199)) (node (lf 1459221259480481796) (lf 9150395803058917769260) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9003056068993060733092) (lf 7305793436785970806798) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027202701) (lf 3350935) (lf 129754989428796) (lf 14027202701)) (node (lf 11142328850567662002214) (lf 9371720692151699734552) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972615) (lf 1144024268998164538) (lf 14966972615) (lf 14966972615)) (node (lf 13355992209000642732130) (lf 7305703368091958116372) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 32437673631771) (lf 3424627) (lf 130857453863016) (lf 32437673631771)) (node (lf 104465954029718) (lf 7084360458003596869660) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241869907) (lf 5682236762817187397644) (lf 6241869907) (lf 6241869907)) (node (lf 132507057856721) (lf 122056126218266) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 122608365592731) (lf 1026927928699289640) (lf 122608365592731) (lf 122608365592731)) (node (lf 103916399599773) (lf 1080969474288910366) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699514015) (lf 127552744914956) (lf 140202699514015) (lf 140202699514015)) (node (lf 16846250171) (lf 96768029491236) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 882795696851353733) (lf 3277077) (lf 129757942218856) (lf 882795696851353733)) (node (lf 7046832169) (lf 1144037463741677664) (lf 7046832169) (lf 7046832169)) (node (lf 127007083520135) (lf 1135017068803883052) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407277777063) (lf 8191291195521168441358) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1220629) (lf 3178833) (lf 122058944790596) (lf 1220629)) (node (lf 26941189365801) (lf 9298023787849274884120) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206729) (lf 9150593972437638709312) (lf 15101206729) (lf 15101206729)) (node (lf 1639378441399468076) (lf 7674728321559367811092) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1946378253) (lf 3539325) (lf 1946378253) (lf 1946378253)) (node (lf 12953526441) (lf 1080969474154692636) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675162) (lf 84671790792716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056403) (lf 8560136011600552755226) (lf 2056403) (lf 2056403))) (node (node (lf 6510092317) (lf 1026927929101942830) (lf 6510092317) (lf 6510092317)) (node (lf 9298010295745849426076) (lf 9371720700947792756776) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 794717) (lf 7305577264003856629774) (lf 794717) (lf 794717)) (node (lf 139105067049149) (lf 8191246171619522560036) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 145138219270148) (lf 3457321) (lf 8560181059691454447664) (lf 145138219270148)) (node (lf 59926672416805) (lf 1144052856904466556) (lf 59926672416805) (lf 59926672416805)) (node (lf 127557309112516) (lf 8486340039101441851438) (lf 127557309112516) (lf 127557309112516)) (node (lf 1621361843598311464) (lf 84672327663636) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 117110136283269) (lf 3539287) (lf 8781587036667273412678) (lf 117110136283269)) (node (lf 16174686383) (lf 1135039057694261272) (lf 16174686383) (lf 16174686383)) (node (lf 51132995625029) (lf 1117015866312949856) (lf 51132995625029) (lf 51132995625029)) (node (lf 1957999) (lf 8560226080294565445652) (lf 1957999) (lf 1957999))) (node (node (lf 51131384569877) (lf 878294296783290396) (lf 51131384569877) (lf 51131384569877)) (node (lf 137451705688218) (lf 9371954881531346681884) (lf 137451705688218) (lf 137451705688218)) (node (lf 121510733455517) (lf 96766418878476) (lf 121510733455517) (lf 121510733455517)) (node (lf 16712114389) (lf 8117504225823265783834) (lf 16712114389) (lf 16712114389))) (node (node (lf 29140078370853) (lf 131954483085370) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 1080969474959999016) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 8707556835206096961550) (lf 15772442787) (lf 15772442787)) (node (lf 140203773386943) (lf 103365904662576) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 120959433146436) (lf 1138823)) (node (lf 8412490009117514285188) (lf 123158724870155) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115490054320) (lf 1117024660258488360) (lf 106115490054320) (lf 106115490054320)) (node (lf 130307766132933) (lf 7231916388498450808846) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9961448981879698046982) (lf 3424567) (lf 7305793462074738245692) (lf 9961448981879698046982)) (node (lf 1062952877965025444) (lf 8264898033328603856920) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449747535) (lf 8486511179185817124916) (lf 7449747535) (lf 7449747535)) (node (lf 9150666052579048063176) (lf 96766955749396) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14429708439) (lf 3441003) (lf 8191345275000580702288) (lf 14429708439)) (node (lf 134702322458773) (lf 9297915703657241051164) (lf 134702322458773) (lf 134702322458773)) (node (lf 1540282755446358038) (lf 1144046261780856928) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 9372026984762366017742) (lf 7305649328194964455450) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 4228112411) (lf 1026927928028200990) (lf 4228112411) (lf 4228112411)) (node (lf 95509714830349899919687724) (lf 7822194193255813709854) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 123710025195735) (lf 8191201122429109239820) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389615707) (lf 107763145932836) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 1802332) (lf 1409392645)) (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 125907571875973) (lf 7822257251347178405932) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273482311) (lf 8191237152325639897102) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 114361021612172) (lf 3227973) (lf 8707854098070271393852) (lf 114361021612172)) (node (lf 131403519221927) (lf 6862999526919656341528) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966972559) (lf 954873085050912832) (lf 14966972559) (lf 14966972559)) (node (lf 16040943843) (lf 8191147083631627206676) (lf 16040943843) (lf 16040943843))) (node (node (lf 85232590957988797898440714) (lf 3252619) (lf 8781650099156684619868) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 9371756723147742019612) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 78074720927756) (lf 6376087579) (lf 6376087579)) (node (lf 1085498367919587536) (lf 7231916395095520575514) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 999886538786652302) (lf 1116999921246863400) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557138589) (lf 8486511167091189219358) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161129118) (lf 8560280119092047478796) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8389615725) (lf 7231970443788607258660) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 319495) (lf 3277083) (lf 103365904662576) (lf 319495)) (node (lf 128104984289447) (lf 131956831969382) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486430125394151096454) (lf 9371909854331165917228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 129751902421006) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801155093) (lf 3293521) (lf 8191345268403510935620) (lf 46732801155093)) (node (lf 11215908654132681343016) (lf 1135017067461705752) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839167571) (lf 1080990367291850816) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639781) (lf 8560172037099036901396) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 33537051025429) (lf 3309953) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622825) (lf 1008916278163537948) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 8707556834106585333772) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389599349) (lf 7674728324857902694426) (lf 8389599349) (lf 8389599349))) (node (node (lf 1297089473536049180) (lf 878304193998700596) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362592303) (lf 7084360464600666636328) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 8559955861018387841038) (lf 123709958095056) (lf 123709958095056)) (node (lf 139104127525053) (lf 120957285662756) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 122891) (lf 3408175) (lf 8191291214212866113584) (lf 122891)) (node (lf 33538124849165) (lf 6641530511643681980440) (lf 33538124849165) (lf 33538124849165)) (node (lf 647179) (lf 131954818531374) (lf 647179) (lf 647179)) (node (lf 128108608659625) (lf 84672327663636) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7822230218758660702340) (lf 3277149) (lf 129755660517446) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 6198817663272125448220) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262509879316) (lf 131956697792612) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13503584176538450182222) (lf 127553281785876) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 121506572230805) (lf 878307490923020316) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026781) (lf 1080990364875931676) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 1146892) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549813) (lf 120956614574106) (lf 16980549813) (lf 16980549813))) (node (node (lf 88253503491431971867082756) (lf 963877535526600768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 954873083440300072) (lf 17114325167) (lf 17114325167)) (node (lf 55531981545509) (lf 7231862345302922264590) (lf 55531981545509) (lf 55531981545509)) (node (lf 140203706269886) (lf 1441840) (lf 140203706269886) (lf 140203706269886)))))))
set_option maxRecDepth 524288 in
private def p41478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c20b447f88fe11ec92e483f916e20fa96ac03d086924a623f847b02ae24a2969c92d10cd4b464a888fa8577227c4a388810575227e44f8328a59f140c29652cd89864b02965c49f22014b263be87e2a58f05cc2b452c58852013c3138444a587021c06687eaa5830b5406152bf819a15440a552bd8afe025c62752bb8b7e335495cca6f0e894ade01b808ca56b1334959c2e72563222c46f52af88fa4a8a956c78d0eb54aae01b8076a55303ec1df80fea54f055c94980c724a9217e496885ea54b175486a52598c063f2a8dfc24f237d24a64908929129e241442d883d24b14a8e04692a1a2d61b4a94fc257180d4a762ea9126a37b00dc12b91bca5371954233845ea5331ef4369488b920a222a94bc8e11202131c23d8566a49f010c927448b804e006404d44618856458c19b845f08c208c424584b7006613bc295529580a61424221529380fa00fc0b4808aa52308b48a7528f8baa1332946d16b0da14a2e4828928a513015422345c186ba04c22dec5c1090e16f2908c489092216ea537c7110e12125a534c11b0a5529961fd921084130ec4191832106e2014410480cd006529361a98322941f29a453248419082253c41441c3941e070c5378a4c91ab23542415287917a2362942c04325070234940c4c724ff20fc45b88e0a4fb0fe41b8527b86aa1e4a93cc83900ee20b649f882ca4ef0d6c93ac6970f2d49ce4a88922a467020c0429232a4e30d848c5526f8d324742936c1f71f3549ae0b88f44a4d304dc1b45267810e0214197832b037949960418085017d498e26d85e4941f070c50752618a7e06ac09d525f8666107292ec0c70275496e926808ca4b3022c002813aa4af210c45ec9511179495609d916f1069493e927808aa4a71a748ed525189ce14b2927c435249b20fc45b88c4a497232c49f88449127251c449524981be0c42453c959114d491e1fe82caa48b0c1405f52438d0a48fa920c6850e1a09ba91fc2370cc948f6199812aa47718443ad523994260c428bdc77b0dca1f826a9c3f3083929461a08a5094e71d5c3f24a4787fe1c8a504ca4714ca20545044899913229ca476c76322ce1e2c6a988ec942f0964194917b10e528063bf83249133280450b4825904a226291bc7a90ff148d60428083060e02e2472c95511c948ce26d80bea46305540b68d58a45f0f041a7922d8efe0c8a44dc3290f16226c6a9c959128129a65348811141121de498887694ab36040ad8d52942f285c40a8a54928b251c4a2522b8ef61f92500c80910162802914c4d90e91489e3d487e292931e2c43b8931129148961a78322a4470d2c3b281f714a31e2c1878a139122250a0e1c1c314a2204450041c3901e205450941bf837e0ccc0e15221906e487e4a88864a43b1d543f0521b8efe1f9290cc3f50839485e7c581571b7d23ce47989179262245a90ac77524260cb43c849338ef20d543c84827904e24cc3a652138bda1992448c955112148463da87fca41f209c44d832892272564489520d8ee61e42905c7a90eb548263c18324a40f1ed43ad52059f36401c1418d76a4070a147fb520187c647fe3d08366a2c31ed48b04a6f902629ba8fec1f904b147ee489895910e547e64ac88ec85a31ea43fd42cf859e0cc4168424383d2090a8fbc8c110af24b442b4be789ce14523f5c54b02951f9e3f5874f0fcd2f7e5898bdf070a2f9a8fac7af06e947ce08b91f189ce14aa563cad5158e0e4454451ef8eea474231dc7550c6518d611d85f50cc5107e3a787570a2504ce31a87510c7504b6099832f0259106e20f832b083547b65fe8bf310122fe28f5cce31a5a201c69751e98f0218c28f3c3f50ff924761ae826c9047208c48e51e5924a478e49f88bea3c30d6c3cb51df809e11128eec2b9065222044a3889e88bf10ac22f51db86be1e5a539ca73149a203450751d98e12125c27685af0f66146629583330ff9144628887530a31475e3a787570a1d220e4988882a3ab0d748e9c117026109be11b866684d709ac196826ea3a30d7c3ca51cf81e614528e6c3610f2d472e1b08794a39308fc8e3c5ed0cc547163ba878ea387047c2da8401238314ac3ab87fca37f010413a91bd811a46ee17091b9906e254444351b78842180401e84369043023441c8821117e10da8dac83b236724b447f51b18842182421b51af884218240248436a35b1ae48d68031003607bc332862d0e3e112437687b30efa13a43ad51ad847608e439151ab8ef61d6a8d4c03b04a601da8d3c031005212cc8d2c6b9092d468e4618871920a21c28d0c54d0eb5467e3ec875aa33b1cb435c86eea33701948ccc2af2311465e2a8849690df0104437808ca32b1f3c36a408d80fa02328c9c7370ddd4646024918f849a46360308076a3171dcc3c9518980fe028a8c3c5f5047607ba8c2c3590839460e28f874d11de46064aa8934918f253c463517f861e45f6194888f22f7256444d5179824e07728bbc065014545d620087a922c945ce41a9171929e21028b7c94f10b545b642e8951108545ae4948905107921be1008839127e21ba8b4c6030da1459e26f851ea2cb16b43fe5163846e0cda8b0c3fb06ed457e26080aea2bb081c10a8032a2b70d6409851598e36455e11f86689a5734ac3378c1ea2ab08dc3315153822e14aa8a8c26704be0cda63cc3dd07be31e28a7c5e90c99) (q (ReplayFast.packedGroup 6 0x113a045c07d0115023e03e808e812301f40484909a1ea126c88748b989724a6a457c8b9115d21ee45c887a9143251c450489f928e227a473c947121d22de4a388e6916b22dc45a4861916e218242cc8b710b1212e45b884a89072544241401392a2004a436c95110d923d648488f491d7242447541e79262079a486c931122111364aa844c903f255440f490592aa2432454c955115103264ac80c8920724144af48b3920a22ca469c92d12b9232e49f88ca90d7253c435481d929e2072468c94f12051d3649e874c914724ec3a648a1926e1d3244ec9390e991ade48f86b68907234c241486b91a2120a194c8a30651213e4508328909b227419441e790d6079a064c84d0191207e42780c88027207c009481d903a004a9a2c4210c0200f49a25177894e01fc8bb4a6989de29a2944c4292511485633d92148fd7021c3f5414d810e05320a4c0870291053e043814e82a3021c0a844638856118a22dc42b08b5457e042915e815f0214057414b810e052a279c42d09e5026e041809a88bb10ac22e45f9885e17e2220c429088111262148448888f10a422344458852111294ac42926b947be21492948d271a4c8f751df8852477a9b0c4f50b09495603e815d018e4954048535f917a20aa9aec0550a0e18bc224535b8972125a99bc549266d4d662438584a6af0af4121492f920a24ba9aac6130c461d6a9a9c42908ea11129a8c7ef0e054d3e1538700a69b014410f40a380ca01fc211882b1086232403a80770142028c227810b07d208ac9a3534b80860a0c3048820a69318f4351534380fa4d0a9a3d2ab00ea0d2450b51fba3f609629a2c43723cb4794368534180864d029a1c037268120ce45b8832a683132446c883701154cfe3bd87e2a67b1f3c2b4533b80c24aaa8c0c3290e9a460444e422584ca0cda10ec2250036087299cc1b1066d4cde2a3875aa1eb43d425184a522454c5e978871e914b0ca445c88a490bb254442e4867a62e219a99ac02d01fd487e2b481e311f7487c47d53338d521a9c2f68668a66311bc35144438852110a997cf551aaa056c6ce4f5582ae05c47aa532d84ae01e2995c82b106f254441b5329842209aa993c42d092d4c9613e9014a64710a402a8444a64300dc49252bf810e4afa23cc04708f611e427e856b086a23fe47f892d11814c7e2a28584a6374c6c6de81671ab54c6e0b181791f114c663d987fca5ab1f3c36952cf94ca1c9295ec03704ae02348dc82e6a577309460b880918514ae696e85869ab305bc0ac81731ab140ee23d87cb12b53dde285875b25e210bc24b4ce186b61e52668c42d0a592ede18580fe96ab0cb41664b51824e3c0a49ac40905c5223645b888c873f00541cf48bf89ce1d6a068d02901a222fa492c257231922fe24d90ae889b24d43a640d1a052128c24d9039205222fc96080d1205211344924927809605ec458c0cd02011136226849b036a22c4491c15902e63dda458c44d033209ec24d847d16a21b4c491892712a224b44328887116210241d383a3094a129c17182e703b60cf41f1822b024a0aea5a8c7cf206d1136041849b089a054c0ac816b02e63ddc95f8ef2889b09ec24d847d08f611343698927125a23fc81b895b8bae15a2226c7cf0899216e011821e889b126c88b439f8046086a068c85b0bca40a424d911d2052129c24d8e532052216c96082d50836171424d844d02b203440da8f7481a3054c13d84090a8a020c814849b093211f43e486d31246249c4a8892d110e256c45888170fda170c1cf931d0fd6034c068852c873f020c16a804b2076026c18582e3073e0a9c1b280af080601a403390f7053d1136814885b25820b5420d84090a8a020c24c8bb72572169c668897f16ae2d4424b844d0e0e2d52668c083093215fc3e48ce5142a334424b844d0e0e338295cc4090a8a0b5420d8083257625fc5ab849725721c2c36085c3015e019c296875309ce1f8c2c452bb84f610243e492bca077020c02582e3054e02bc0108067259e04025dbc7450f922d5c2bf8ce490b740a442d89258936129c708485b8946126c81c885b117f126c81d485b8a8a4b0416a841b0936126423e847904f610243e486d31242248c492894f12a224fc42d8865110e22fc5db8199036a4aec0a98159263a161427a850925aa3d7a95dc49b0812020c16a849926321d1498d818916b625fc2c284970efa1b043f14bb785aa4c242df8083015e009495d92b9176d4c6698c8c4aa6374c74204931aa63b05640b58e7ca637076c98d81271cf94c6e23f8ea6976f2edc62581cb2633025c5ab5317925a20ba98ac0430c022082989c4db09ae3322988c025092d4c3e2b3930da5a22362985c92312a22362984c2a705c5214e415807b92a2214a03cc07b000201e2980c4292602160a983c5070a024bc2982c11322b54c0e41d92d303c54c06283850125e54bfe39884dca5fb16e408f852c90ab24fc42a48f1928e23c297dc23305994be6093847f03b6216c4a78862a5ef078c97ac8e110d322dc43452f3892e4bc636086bf0eb54bbe20481dea1ef0c6419b50f5a21e43dc25490f4a21f127c24e910ea5db049c01c92eb818e038a974c545244e16fa973c25700ed4b960178496a5c7048c07d52e18fee16fa3f4c7510eaa1fa296fc3f925bb1ebc1b952db885e1d6a96cc35908294b5e2e48568a4bb) (ReplayFast.packedGroup 6 0x2532a71c5f129c308e40f754df8092182421c54dd80ca129c05052e3807a10d49718074a9b714e429b803d089e01d408594da8d971b2c2b452e389ea4b8aa6dc435086e113c22884fb0bd2460a9c3c0cd124e4e1c04d54d988ea47baa6bc4b925e5535615780a4a9a7053c96f814aa33312b48cc54d189fa4f4c47f93b6a99f1f1c2eb856ca99b0cd416654cb9182231442b8833298f531c07254c98b0e16143be87ab0eb5531e0058074a98b031ca3954c38f6a53061fd87faa97f016c023942b26be4f4aa5ec3f9029d4f4e02393d2a977139c289486790ce0772a5cc1a90b96515aa5bc5550aa652d630b86290eb552ce030803926d24e8ca1554b1a76e5134a57c84b120152b638094ab925e2122a28c05b28a152a601c805b285620ac414885d22e25142a53c19d26855296299886aa947047c29754a18d5a1b42a4fc837252552763bd8632a93706c42955419a8320242a4cc8591201525e1fb8372a92b140ca095493815e52460dc81bb066d523e277852ca76f172c9db548d85b62f32a45c17f291303340a75433820206c4a195487892e053c3db8372a90b15142c15483905620dc9b25481833202baa3fc0cf0a4613caa3ec21d0d361bbaa3dc12303b951e61068032a8ef223c18748af915e1d32a3ac32b038151ce0d0853f027551c60b493dd285551be0338069066d510602a85550aa64dbc2245369894a4da299cc1b32671150e066944126cd15062a0854309fe228e47588a2a8db0a3410e546ba826125aa20c14f03665102a34c4df0bd213fc307890d11d147ee11691fb2521519e26f851f09fe23944775465a4c2170aa31c8a511ee147c8b385370acd518629d819d272e04eaa2fc023044151769789196a8b71c9433c8728a8b304a445288f6a84710aca115457a89a0774a2ad2d3108d4a6e0bf929aa8a701bc19b544d89565132a28c19d08ff11fc050544f818e0392a26c1a90141512e1fc8372a8930194253819d02ae511e0509173011551163ec850b0b11510e35c9197810e465aa20d2dd0b1150fe2c492df029d50f631693bca87718b49b1543984a64632a1bc0530a1250d607d8101022650ce1a98130a863016c03a542f80861804a16d419011550ae0938074a853114492580a0a35b12e48d654278caa1a8aa12c299009a026aa11c6b926b5508613a808ca4f71de493d5417a82e45daa0fc0f90f0a03eaa0ec04304ea1814a0dc08d2833493421b54179086505641b808ca8271af4a08c6bb0eb5503e07c80fb0f0a0c82a06c451054e18f43914103820607fa8cfc4970b0e1af48cf540ba66e1d6c35e8496a7eb0214260872b0d7218849fa54098bf610daa03c429092d50163ac852aa807091403b53478d7212e43959346a8034e144208072a7ab12ac9ea53ff819e13ca9fec02d043d4fee3169322a7f309d412693d9a7b24cea9a6d34d06454fde228924b22ed040e18580fd8206006407e53f5a5d24f8a9f9c275049a4fc695b932b25554fbe006886ea7db00dc12993b126be4aaa9f5c6170c5210ec99b858927d31b7c24b53e78aa61d6a9f2c915120a183a9f1c6ed264f1f643e99337264e1d6a9f0c3f725b94f7e9ec9320a72b06640ae9394a7bb4cac04553bd8d720a349de53db84ea46449ecd32b256d4f5e0ba84fd12a94ebe9d792b6a7ab06ac05048a189fa039235bc8a10d6d4f4e27e8434a7a313b42d7852aa79f1ef437653cd906a02429e5c0550c5a11229e4c3fb0f6a200291dc61d24754f1e307890d11394f1624486eea787245c42753c18f7a15aa9dfc6b9277b1cbc3775385895a4e129ddc5fb0ddd4ee635c872b0ddd4ede29a8566a76b20fc04553b3906a022a9d8c605086d4ebe021933b275b07e421b53ab8e72188437753a98c521bcc3be8448a74f232441b808aa74b1df43f253a3918e20a29d0c7390c3e1bba9cfc6f30b0211229cec4eb01a94e6e063816102754e668b880a0a72f217c42380a0a72b031c09d53938f8e1b5a0f3c5fd03cd4e4632a845aa32f12f48cb538f8f0218ca9c6c5fb09ea11229c5c7c70da54e269af8436a70f03ec3c1821706a60c829c2c05b23314ba60f592e8a707113448a538185820dca9bfc53511a94df625d806b054e02ba9bdc1e900654de629d813ca6ef14143ad537580a611229b9c6d326e312042b4536f8c3618bc3ad536d89fa10e29b5d16f0a764dac09d413fa2de14ec09f936b802221aa9b4c64308a14d9e066814aa6cb00dc045536380a61424224535d88ce47ba9a5c4b9268f195439149478a7e251a9a1c05b01414c5613e92b6a5f312e422e52e98c2a19442fc52e180b64622953c4bb00d602ba94dc0cd01f5079e0f3884ea4c31ed41fd8372a4ab0abc8bb524f8356247c8ecc00b0141473e35682af0e0546b632a845ea21f01ac45c50f580b620d48b89188a07700dc9a34a51890e46b24afc4bd25d12576089813092b31c448ec495580fa493a4a8c081254d253e0aa92f89043010c4104947807e495249fc49b268524f624d84c89277108498a49398eca294249bc421269524c60b9903a925b12f4970491f81024982488c785239d10d621084348873108421c4433884210ca21bc421086d04e60408138827f020409f413d810204f2229c42308a511462118450921f19b4685413b810204ea052c07f0149027e03f809e814301fc050444f8846))) (q (ReplayFast.packedGroup 6 0x4c8ab2ac10f22cd514e0369452aca7060cab6565186ba04aab27d24f1069593602d9470ac971cf435456498a8a12dc2dc525d8602497259ccb4316a60dec59c5647809e1122b22c05b0942554eaa98074ac8706747c25641894a113ab1fc02d003603fa99ac051266a088ab1ec94904b158ee183841a9923137c27f4b4f91ba131a560cb4f1582037406d8c9095832b04541535b88564d6ab1cc30d14fd58de09381e295a3016c25093431082583a560cac101c22b42b1ac5e9230158ce0ab9450ac6354ac03c562f80d612ec22e539189724e42b16c3131122250cad4562b86b21062b14c1170a59589e199832b0261589622e84d1096e1792482c78b120a250a972d2e5029d517e00a945ea47b0d6491e8418ac470bec20d562180a203fcb0fc02d0441587625395cc969f2a0c59b80df169d586e25084c6ac3306ac9a15617831603f2b0ac77d0fc1584e2d684010ffd381eb098dff1c0e18047045613ac2618143048e6eac27390c3018e40ac230c1c26d80bf0836179ca84c18d013503c629695090a55039e07880e700654e269b78b2580aa11221c4c39507360e246434b23964a30cc591837b164d30ce592837f070a30ca622c28d2b4130f602d954d00ed30ae82b828520252c965928c31072230f25cccb99185616446164c39a712313c61c837b18894e269c48c3d070e30ca9c4c381072630c208ac03d2712583a088c115022200cab07c03d00e95836021808cac1712848c45609849e306ab03c8d70991581630486031b51493e8b791710956493a42fc85f11b9580e41b88d9099158063008436abff184499b542d808650b2afec11b006557ee32d84629ae335c43048dc6abf3016c04f55f789421322afad287099157ce0238434abe3132402395be96ff19c45bf525b8086496c21a55ef807657b602d8076abd701b422f55e980b6568aa8cc05101f120862108820a2db222ca8c491fa2da247aaf3c67d242553de02894f701f557963289336a9cf3f8c89a908721b2539c87e55e3980e33fc3398d0aabc320d404655df8d5a127c435539980b64e6441a459d8332146c2ce55dd833216ea8ecd1d90275576e8da8566abb354c446c88bd27a5575e29a849d090557560328450a9530554a5455c7906e45c4ae3808aaba7010caab55d1a36615b2ae7c7ef0b354a869508090ab9b0194227539b8a764e6aae5c8ff0ad522d645a8900ab9323fc2b355c780020282ae2c3b501f9570e01f817501155706030844eab7f4a1c21a55bd82ca5146021808a81cb049c0aa80c701ca21448b8916f28a1227643b889cab77086c10f868d126556e63ff87f906561d3c3c955b78d3a4742adac23f0cc556ce2a8814c847300cc11c8336ab631eac3d68496ab5f19b48a755ad802a008c11155178082180ca8b55ab8f521f82ad4c7650f151e963d28368ab4f1da41a283932491341e1ff871305a114663a787530b4a1462680c70d0ffd33f653787fa980b33f46048c050cda300a67ecd010ce619c467e4d019a0e19bc68055a588fa236c26455a389421324a9c9188ab431ae4378559f8f521ff2abdc73709b94b5e29a92d6a9fb01fc0d5853f29fa02828d8c839106e478c8d8957b086d56762a284bd092d549e02a9526ab370104accc2830119565e39784c10e45565624f84c8ab2754e48bb559180c2563eac69368919b19d441188ccab1b548c49e558b8516026aac4c7ef1a3d561e0b895212a6156162799410ab071ef42c155818d561ef4378557f918e20b4a6d5211891248442dc84010ff555f60929466aaf7018441588c900ea01dc2289579869247eaabbc6b90dd94b8e41692e2a9b7018429a94daaaeb21dc44a54bda97a4d9aab5c2592ad6183aab9c06128e200f4210882b1192236403a844f098e04942e781d50116255441c946723c61db421b5571a87e052aab7c4910ddd55b62a58584aad7241443a556989221612ab3c04b0312026aa15c039285555962869376aaa31ce402782930c3e5542ab1c5512ac305ec9b3555f809e189c13184490516087407a809aaabb06641b98150aab7556493f9530aab300dcaabc171011555563de85c50b05554ea9584c6aaa3026c22485810de9553e2a5814eaa9b4e6441454118dea1bbc3d59410aa97187c9b1554985064052aa3c61f277155163ac86c2aa871af435d85072a8314043ad553f8baa54f60ce953b894254d4263553990962382a9bc86b11ad54d646b9171268554ce0ce80a0aa631754263552f807650e4a96c93d2a5720cc47040138026207e40f884caa1f543c228552980c251c601b9470a8db18b4a3655278c5a4d4aa92d2dd02a1548e46588daaa4349fc045551fa61a15b2a8ec4bf0b75546e9ff92f0aa33237c26455178da254568b5808caa2749fc04655118a76120aa87c66f231954368b88884aa1712ac0d480a4a9af10aca6b5509896e117aa83d17129b954162a881c4842f085c07e5503917a10d2a80c6b90e4953fe2c487ab0d8553f642588d4a4af00f4253934324ae10daa7dc1b5257d53e624380ad26cd4e1e0279386a9ef032c19b54f5886e230c462887110660804a79c00d00ed539e01e94e6a9030a9ca4054f188ea477aa77c3730f6e125aa76c7bd0de5468e8d18200a9d700cc0748222a9d320cc03b54e7a32218249c4547d81ea504ca3e54e58a9e1534a5a494d914a) (q (ReplayFast.packedGroup 6 0x565abd9c6052f254d462549350af63010cbcd893caf5f10dcbd6d2872d355a3618d821ca34701248d152a1850a4a82b42c4af2d0953f625594fca8c3056ca30413f810204fa9b5c08126d530ce255968c87130e2461957ab893654c2a8bc2832a2d4e1e9c39646ae2b4714b8a5679806e59e2072c03901c9480e13e9202ab2f0b14acb57a980764ec29d5c28d27554f5e21093d6a6db011c9b6572d8bee5e32b4ac3412e59575625395d4ad2319bcb4855fb8eca5a52ad4c4b92bf51e961a095a887cf0f9c3d252918cde4a428f2d1e5086d5e9e25f81bb07fe02ba912c3bf24495cae1e0972aaf4b013c22157a3822e4942974c6bf25d15e8624486f0af3f5e6c264534da69a0872bcec54b26b55e6e9438436af33044c0e2579788220b8abcac7df2efd5e4e21b9791a50e5652bc7c5350b315e363db86c2948f291c38f56a580a25a92944c62725114d86b39936128a15e2e2108954af13013c04d5787824e038a961c17f25855e162a494b4af070184b075781893659babbfc54b030a1622a68c16d29a14ae62ed92b8a3370194253924b23355df63a887752ef719a4351577986c21e4abbbc29d2771217ebb7885f298925164a288aaaeeb12dc24b5773a65601e2bb8c571092d5dbe24e9744a1ef4dec87b576d80b65132bb5c49725b710b496d52ff89664bfabb4c25729d246daa1fc189019a152ca1f9560a98b0554a6254ed8ad21aaca76576785321bca42cc5d5007a13f4093816d252e20cc42c94c6aecb05eca7d5763824e513e0aa944eaec359dc49e575f8eee1e3abaed40d10515d6e0399759801a0802979c4290a0215bc979575788d6189c9915755806e4c84995966aaea7108c29a84a310d55d46391872108021b048b2574f8bf611029a9c05326a55d36235957aae9711ac30f8444ae93159c24e8b4fa3662d3aba3c25300765ab2a9ac4a12a6a54c28d1d1a3086d5d162e784c6ad5f06a425585cb0a6a5ababa1c4a12a615d0625580a0ae7f012c04d54e9a9d22312b9ec4e70a51515e13a80908e4f06a4a2b47218e4e1224390573b819a05229bdc42b00de4dea38ec7190e3a125a997c76f062135666ac932e949b1644b2a40f38f0a03cc52657398daa45ac0475737914e223ab9ac3f7059556de3bb95b6ae6708ac12c57318ed60c42b97c69923b55cb63b2830eae570d3cb94c77f06415c9e1ad918aae4b499c4ae572385063e8ab90c7730f1d5c7e3bf87e2addb021cb76571d8f420da2b8dc3ff0ffd5c661fb8376ae2f0fdc39257158052005c93d91db04414e669cc9364ab33056c04f54df8086566492694deae270ffcacf57118b1210e62fd84f50871527ea4f88d8ae1f06a47c05483806e016ca418076ae1b1e145f34c458e5e3112b85cfff04f24032b84c73120855c1e2fd942cae0b11a48d6570387e61062b80c35506455bfe1aa877906415036253940cadfb0f242c456fb8ffa1c7a440c89f11020ada912c78501ea4892b7cc15702e23dfab7bc1571ea55bd60ab81691cfd05760ae8f32ade7055c6bf56f1833a3ccab77c82d00e55bb61fb8370add706740d08e5aadd309f482256e78fbe1bc2b72c42b085a58a2b71c2e72372023a925d24b26d15abeb578598920f212c48356e18786106ab6fc171011d564eac9893cadbb0b841a182e2adb70634b6356d98306026aa10c04128415b5e3ee875aada3151425896d0adab093413a82e6ada70c54132821aada3176c2df56cf84e659f2b66d385055e5b2ab03d1712c0d253e0af819d0812049c4a7561989565862b65d50d05c15b1e02696c6929f253c0ed945526855b260d980cd290d5b1e14a809aa2f305b48bc56a988165aa2b62c35d04d15b0ea9584ccad570184b55893cacb7049cb2d56c183de00ca382c06b11be1c1449784810dfd5afe0329368ad7b0e040ef56bba61a15a2b5cc48f006554dea9b84c4ad6f018c0d180a0aa9b553403a56b5901a332a42dc01510b55ace011863508bd50e601d9438ad631294b3753dda7ba01cab57c90710960282b56c4a100b61324b55d52b00ed4e8e49e952b26754636030918d27464da2b54c7cb0745027e0ce81df10ca218c42e9171014a027c23d800b02755a9e0b992eead4b0c6c10d56a380d646b2b50c17d29f55a7e31586190eb55a7694095c28e0b12ec46f88d7125e23442cd85970332146c0578463054e18f4382569b8b8e127426556998bb21332b4bc49f093a43aaab9c49b2ae55a561a08312a5431f3c35692a0ad270f944525691845a193e2f4864ead1f0f143f3568d835230f2b45c1a726855a26260806b0cb6117aa87c03d11b2235c46d88bd118e20b4a878436ad0f127c26552e5810e15541b792e4ab9b129cae6568588d213742d29390ad071ab435a93c6ad031ae4ace9319092d5806afa9600acff188414c93b8a81b01948b888c7281a4622b3ec40905cd59ee29d815b02754cf60b985cb0a6a4cf2b3cc16f012159de98586d0aceb00f421a5673808610d2aeec46508814e0e2f486010d624e0c8a755cd918e45c403295cd0142146caee53ed80b64fb2b38c4910db61622b37c06108a159b63de86ceacd709f4046536182a64d82b34c7b119f9599e2739665823e14aab31c6210de959862328442acbf05c49dac569276a2402aedd5db012159763be8512acb7093403c565982e2576c047565788ce) (ReplayFast.packedGroup 6 0x5faac52c75b0c4a6292c59c7130e361a82c58c6ad0e0162be9e988ff3159616e01e893d11b2235c46d88bd118e20b4b3a985b086d62b629d84fd02c2159ac55c31901f962a629685c2b14f190c33a58a5866e089495686a0b1472434307585b807a616c03b491999222464948585bab821144bc1810b30b50ab61569034a5d70564093830d25d562860cc92c2b13f139c8a980f8b13b1714b29589b8cfa118ac4cc1271de160d60c3831b306a00b4a8c58978d5a129443554f38d5a129424151a3807a46bc3048277049a23148d1883329e5625647a9654a30713ec27b9182a99700f409393d309fa05b4a6558938636061c02680fd0202048c0168079048a60d28fbd3d323ee2282c48c3f50ffd623e03a807702460914b10588d80a243da156c2ad01854a660c1854b01364a642c4588b807a5802c44c2a70e41621e2ea9082855b0ab47ff55d1a7a613f40b695d1118162163db8374b1071174231865508ed620632f8462b0df03340e0585ba2ce23cc94851d394d2040407d835323a54a661389298855b0ab482291e51f490ab6822985b055a61bcaca928f209d619e13d967c855b616c1569595208d55560f585f8855b616c822804d0842236446f88d711b62384939807b117a222c41688692cea13d4aaa82ad208e1ab4754956721ee620a156c03d086e17f42fd96750eda5b6c2108127285613e4c4080790012017402f827104aa411c80686ad2bbe24d415686d2aaab1084aaa98670d5a3aa4ab3943f310709c436987bd30ea14ccaef80811e6562060938079048a013404d821d02a60c2cbf158678ab2619c8195555adb61084093942b2f060024819900b0d5a577c13d840902d614cc369955503c5616e822985b31024a3c81f5881b0b661be01e88d925a249cc45e9675086e13d42fd988130de40fc2ea93732019620681f987390b23aa2c2dd6990dee1564c3396db007a236446f88e1117a222c4349675086e13d42fd988130b640348208ea90b9e614ca1f8f32b0b7238443488df1116236493996db010a1514c2d827b081224d4b3e82a7048a61cc3de86d320521aac9ad58738b12054cc39585b8a8a620c3de8ea12016559cc2d935ab1071514c3a8ecab103049c8069029081224d40b5937d03b5619e24d806130cd616e138985ab0ff074c58e587d82b2078ac30c08130c161ee20887ef102d61e61e481009147137c4518c90b0ef1ab4369537384f61f3c0b993728f771fcc3dd587583121622c37c04d052a61bac39c5890b0617140ef819922be025c42d58718e36118ac37c187063661b6080802d0445036606c881ca91305eca4453e58bd24f94326586b889a24549485869922625043c55867807a24f4b5588d911ae236ca878249117a231c4168435086e59bcae0942b0eda453c648891991d62462c32c8db2edd618e489890ab0c314ecaef54cd86665332c28c60930a1617e0c68fc2b0bb011cb00585b8d561b4ac2cc4c925620b82c2bc93d250f4a1cbd4518186620702156c2ad0f3e4602c2ac17d029d2f6e16e82d917b524d613d8934b0a70684c2555a5831616128f2d1af0092182413b91e32b4a4792c28c6ad23c90fde1fb82cca69f127c356934f254d613e171937d83324df2c26c31b2c2d612e0ac92eeb09306ecc23c2c9254d43de042817f2586033408081b1036643da450c15b007a049c06388a0a5ab09ec96a584594d200cac1fc53b307d60be208982f2725610e0f188fb0ad95d6e43896fd905a5d6aa1fc92702f6152cab396fd287d610618d83d0b07f056c2b3583d8042060c05387eab07710442e881deb073020429d9531306f577c46b5835852a5a92c19c5d919a9089612e8224a6d754c49b588d6b063152c2c4465782d6078a121c657048516660d0853f0b3160be1739273110d60b6454884cb04b05b4c12582b8fde339ac14c0cd02f603eac13c0cd02fa5462c12c4fd276d608e0c1854b02995fae04097eaaf831544be05821a992125ac0fc17b2e75607620882e6acef59dcbb7581b82e6172c99e88fb25dd60663ee9336b02f05bc0ef55978d72565ab64c54b2d91522e2a5948ab02b175cc09c40d03bd51e603584729d0305a40ab81711d01086610c9478a7fb00649fe581184c20c6410e580f824e01e2c06c14f01a6504ac05c1972f820652c04c53b02ca15a2c03c1b5300b457cc01c02102a159c624886f0a1771bd4b3886f29eab054c0b781691eaa42eca7d8eccab9313f4ae493d2b003139c28757ff8122493421a57fd85225fee3ef86f4aff3544c26457f785225b9abfac171276d5fce37684910b055fc625295c0afdf5e6cbb757ed893a5fae29f886aafd30c6cbf3d335043a048c1228078afcb0c1410e57e3824e50ac00580e2afc320e44168835118e128c99d866f2cdd5f7e39c9662afbb0984be157db8a7614d47bc413d8a7e068409e57d98baa173c82457d7893e3c0a9afc051043a088c122802d2a32040409184f500f24d7cb3a57d5897e06d417480aeafa303340be97d0afa70334be8c051063604029f3c55527cd5f3e21a97cda50e1332be5c4910de55b2604292c302fe5b22be4d18b0d415f1e940808aaf8b11dc22f57c3862a0872be0c0cd02a15efea0986f2af7b122437957bb890e052a190c78306415ee63a787550c6d5ede2f28586af6b047c19b414387a2050c1ec55978caa)))) (q (q (ReplayFast.packedGroup 6 0x51c47544937913a30ac0648043011a24dc16a90590086023441c882d24b613d441085fb2022098c39e91b10d4624dc16a86551c26010c823900d02de64228d8c4690086023449b82d520b3384c0219029207646c2615c6c5008610c42108271113a4164615949f2e46022ca168955107217ec27a882d10aa40444748eaeae47054c0ab817102d23ce48258eaf304e4b0c0d885c10d91527e362889d20b230ac1388e1900b651c47579723293e0914a41572380b651c4757815302ae05c488d8f3920960984c13895d25854166064889d016a098c142827100864164045942d107217ec416885511d23aa4a4fd42d0bf60a14c77900ca0b309c40b48ea902e2055c0a9826320b24d7e806911b808663bc18d96a50bf600b421b9519118a048c4199430a0b3098c7058de71c2a63cca4598832fa5227649b8fa48933227412c40c9a0b246dc4628833107e126406486c5086250bc49d815304e20a14857929302ae5c8c75386c9048a01e409198271e61416624c80c92235404614497e891d3049c47444998192126449d90429e7b01ac12d865f26ad24fe9a1864f839e586a24cc0c90d8a010c2188271050a648479e9793324e41643278601236e5804a1797ef118a478c24c815302ae20cc46d84cd03aa045403c8059048a02bc49f8e77036a3ab249fc6c9202253ec79546c980a20c6cc7796a5005a07ac8f481008c9f09c482c9793324e0b543278eaf0dee1b2449f92a7205d41660218169024e4a4ca1688390bf620b442a88e980f223a4bf146c9af26649c02186c9285a5fbc0a9815720a253ec79c46c98d8a30ac18d827100fa10842fd86c92fba63bc9af825b02a605f4a4893651e724144bf688348c9f41643279595293e3ababc9c043094258048214f3d85aa0a9caf49927058a193cc918eaf10f24162327c0430c9e1804a1797932fde054c0ab905529f63cf2327c64f20b1649e70c91b723c6649646d9698b247010c300942f2f2605a478159218192648449b8fab1d1605a4a175921b24224dc0218fab0c0250bcbf7815302ae3ea4a7d8f16b24324dc0218fab1bf21284b0058ff851206149fe87eab107140c285861506de1d6a064c0c92069580e910808aa38706143f54879893e580c94944e1851249ec10e40c98192010c04683eb906e2364b4c424380d2090a114d133036a3e1a064c66b05aa010c142822904c603241f5893f20165a6427088d887d70b54021959507d6236480584e1906e22f49498437322a3a921f5d59511b220dc9b2842131fe010c45e84350ab6138421b860711b620b446b88c7126e21e2064d91b086212ec03591c3254e0fac06451c3858a0326823844b013a19ac16a80c8845324dcc8d809d0cd60b5411482c50c9e3eba114d91b013a19ac16a82290c9e24fc49b8fa08c9f24dc0218421093e63fcaca955b11b2235c46d8837117a231c4169365086e10d430384e110f20322114d91b00d64a9c25d843104520fae39986553106470c390422985aa19acc8d809d0896032449b8fae8193010c03e8421093e63fcaca955b11b2237c46b88db106e22f4497882d26ca4a4c21b843502ae181c27080c900be0fac47284fe819301dc03a812509fe238c47280c907d608a440e43eb893e1ab448a887f0c9e47ec37f83eb0569647ec7788bd281164763e4840d074d646e04480bab233155c24b59178f9261dabeec2892fb964562fd98eeac7b0d2cb1e5515a3f624bc46f95948daf545436b51c18caa4e44af5871f148e4702500ca01079d644e255886ab2231f1cc3b590f85120c22c86c7570fc1642e1418fa4b21340ec0455907a8a6149c23159058d5a1b3aaa6c05b2a99640e29a8564b20318243008fe28e7f135439f58ff80fa60dec1b9594b1fb0c2435082a70c7a47eac7dc3b5029d63e6016801b02014abe40992aeb1ef12042b2542788d2509a8d8c043236163d62a295ccb1e763bc70551b1894e46c2c78d2b7265650c2c77c2892d1963b646c927330ed506e2fd941ab1d7528489b58e989425fe281dc4ad00b620d441c9171105a02848c4903b00e954560219514b1cf4f9c0a855bfab7e1322950c17925416396c71877b0d511896312877f0439540e27a9502b1c71aa435385ed0c7140ee08483e9056240eac70c837117a4d82c6fc6250c2a1d6ac6ec06b08b9636e0b8895ab1b3055cc1dc1a13075256e3e3895ab1af010c2c1858709ea054cbff58d595ba136c56d58d38a9606142c358278636609ac68c17f0a96150ac18c17f306152162ed9484b19f49fc9b258cd893e5fe2081c00d02055dce126977328414d6625f85e526b1632e0b892d6b19309d413e8fe4b00f1544c0358c782fe53ea474c245061608722a0c53b0a8121de474812910ee0962c37c0cb30dd036606c8074afd7128cbf558c584ae4632c61d339254d630620881e28d6b10bc0f5803283c3174420881e08a7b1ad429e886ab17f19cc5bd58bd8a960542c58c77b0c71616e18a8362a37746ecb3551fb893e62c249fc937008601f4210849b127e0184bd8893d2c02616c30391fb0d92236446b88db2ea659cc24188c7105a138443c5513aa2624f2b41c0432c0147ee45d88c5118e20ccbc0933b2f060d240fc91fa90f34e8cbc09783069208b406e825909fe23ac43c46b38d665a0ac5dc34f066d62e61418f9ab16f12748a558b58952) (q (ReplayFast.packedGroup 6 0x65eacc3c6bd06ed63b62ea87cf31da1312cc2c061127a5f76a95942aa6af152c13193fd043a216c0c297dd029e4d5c15e83a90d060c22cc1d22f0611126619e8498b30306d405757ddafba4ce4c7f4877af061db43248877192155fe46c88d711b621ac45e957eaa3b15440da951cb2ff1f7c64740dd91b2236c41b88bd105a4d94b3a80dd2f05560e94a8055089217ec30d86cf266e560ab4ec5d52d3965f63de856ca8cf24dc03e804908460184a949573106e22f404693af2cea10dc414882d0c1607d446388db103a5fc4bb7810d821a519ab36c5fb2cd95e162a39784b2f735fccbcd5291d514da60309368b2ef0bbc057597586ca0542cb9c61f0881251e0d08946b2e30a4430f97ecb007600c057596f8aa206d40a5596d836a5f02cb1c03b32c565ae0669854b2d302d481a59679af21f3c6c059658a76056c4ad596384a64632c36c7c930d964163e39904919b190c1298603119a5ac2cb0c34b04b1657e3e7856cb2bb17bc361595b8efe0c9acacc5fb26c5655e30194a0b2ab055c0459953906e2364bb753598a124d62ca8c63503de50142314b7b8bde1b0c3a7863296774a4c75449c996f62c740fd8b3a9387270c0fd89c881c71d5c3f14045808a05ac0714c61986a2f340fd8c6081c70c34071594f822e14baca6d76f21ad652e1418f9eb293179468f5947a01209fc7cf5945a616528211cc085058208e2ca1c60522815ece02497b2b2835e448d7585180926142c9fcd4927a636ca6d0c1591b4164f60ac8d9aa237044ca074faba2363eaa539c75314e5323e0218837117a022c21b843502a6323ac9dc6bd0ff524de49b97aab27307ec3398938b26f044c0e0593583f63f8ac96c7df31a55b5e2d3852a8faf1f5cb6b592b83f624e2c8ec7510d85646e2ec90aeb1f7140c06780faac970c6cb2558f59a1634143388c06ac970144b2558f1a1fe51247c24f5982ae05bc7ac589580b650aac36c40d07455416a82814e9da305a40b78ed0a6c3097c2ed883511764d82b7fc21d27fa63ea85fc16f02e242fab25c437086a17ec27a986ca84f0eb40a8511b84fe404a85dc437086a323e2fd84f5217531d624d84c691c708e411e8336820f041cb268e12903f3a8413f8e8a820f041c75442678dea59c41338586820f041c82144e385225fa212fc4b10bb663d2083d9273236384c12f804331e24adc41a883924b620b48f1843711c6041c02198f124b64adc41a9171118e20e44169029008657b41a4805b094e5874b3794dd22ee042c11683e906525134c4a410784be649c709873900864adc41c91e3086e17ecc78882d2bda0d24122925b09ea20d4091805b01ae1084044807d08d2509cb2586a322361964c8e828d05220ba4b7f8195026a3e9412381fb03e6323c63a881d07be138c083881eb23b1bd4b93918b05a70c2419582d291c7035c8b888c70eda1564471992b2051238e02195ed0692129cb0e810b19226474471592b8e7245c402d84af08d213742ed944d2081646ec8d9034b23b016c97080a104560fa4907591b9c26097c312588985221bd43ed9410991f17ec17d82f917e2592c0fd96ff191d5c1e3e592d6a693522c96183f9234f5ff41b992dd0d7a1bb288dd27b01f940ee2488588a023127c73646c98bf64d22312c04331d1097e82199270e7209c412f805104c61884bef956f043e604431281e903d6646c8d386c884bf09c412f827f324e384c16a816f285a17ecc444ff38f9615b212fc25f20191b26364918b08d219a4350495589565532133c1532e0d097ec8d82710086108416a825f04ce1cecc8e911b12aa50b404584f50bf620e49df882d2022010ca4181f920763fca88dc271008610c40a9815702e264b4028992b118a20cc88d592b886e64ac2fd97fd1f1564b6138904b0fbe5ff4bfb96710d76511431b591d84be3862133d91d04bf646cc9a824504be099cc938e130e7a09c4021992d2bda520c415815302ae05c445e8437086a17ec27a956f0dea1f6c79a80cd30aa4d9c1b597b52b0964d6c938e13324609c4c8d82d5326a50b4a4185fb03f262269df98891fcd64d6138992d326705c481f592d8e7a062cc96531f8bb64c7ac96d7ed0fbe64b2ac2d56f2b0964c60ce967ab25f4b7437a592dafee184430e96712f42125424785890a06502ac95c0cd086e10d42fd84f52ade1bd40a79929876a0402c93c0c92089648e31098eeb2435f3421b511b8086446c12295ecb23b032482b59098fbe1bcac79c739278962260219908aff700b4bfd5883895a14fc0d595ceaff7006c07d57ed8e725feabf4c7df21755f4e0d494dcaf2718f4c444a4dabaa5874a6e9177045e453c4798a4cae4749ec3c98775044150561fa87249277010ca0a42bf857e24ea9acc18b26b150be0be9366a6bf5cdc1b4493b85860cda49bd27f2ba5227621b84350bf613d402882890636062cc3646c98f261aa2064c0c9126e02d48db88c5106620fc33586c5086250bc49d815304e20a1444e929302ae1b2402d92ab048a4d7c75446c99c163744364824500f2048cc138df0a93f10bc2f98496a5bf462c3c987770b1130ae961948b25be60c249bc0c9016a24dc6158e5d00b651c477f4c2b9856227449b8043011a20e4416925b09ea20842fd9011107a22cc85a8e5d02de016cc47830b323924de06480b5126e384c8d8c05b20b3) (ReplayFast.packedGroup 6 0x4d5c03584bb08ce117c31e98dd23de014cb4388df125e47ec15392a7023e177c2958505088e19e467a461588ce47bc30a95ff0b1a127caad959511b220dc9b2959b02ae3d5440d8f228c2b01ac25d846708be18f4c6e91ef00a65f64b4388d911be20dc497936523f6054c15391d3254e1414b324541a06a017430a88670d8a1bdc87b93811b461264b4388d9117a235c06b8421007a15029c0d6a1036a5f04ac492a70eaa4e0287bcda3318e127c06b8421007a132446c88d7117a1506b3a84370bfa181c2a08d5690cf017481a86152b2a43dc2ef88671b455366004800f2bbd219e9ab88e110d2237c49788d9117a035c01e9675328210dc27a85fb1ad6219c6ab808500d6014413184bb019a4deca3d92a700be2f0417982c105d2335467a98fd30220734343833715d2045c231547b819a01440cc93390632040407f815328f543deaca8da311b222f406b9675328213d46b5805121ee355c433c8d9117a00f421b86070bfa59d421088d70a8302042a095de8c2b219c24f955b01924354a6c96a10192565446c883726ca566c0ab86151e395366064849f2ab64354c63959511b220dc9b2816f02ae3d3a433c49f2ab60324433994d11b220dc9b2959b02ae407c7cf94d91e59219e064994d11b220dc9b2816f201108e61448238882720d4ae9425b90ce01e211cc06b0976096cb5296b30c6a118c12d96a5063612ec21580850a4e148c11c936f0a9e10ecb1f95b1092e04c43db84132a89096e03584bb04b60984b7f57918a124d8c0c5854528fe501c2c485ef0fad5526029806b097610ac042850926c6062c8e984630c6a5522bc6d16f316a0044a395305819a0dbcc2a487782e6657a30ac18b00a2098cc778289063621dc30a96a50a0600b43eb80f907b24c1417992a6a9b3609cbe891f329b15bfea489976abff01ac25d846708be194c32c98dd0a4e10ac0428053019a06d4bea803332ee07bc3138238ab1312ec21580850aa206d4be0978d092d55268e391c900660cc4c3792a6aa8b0a24c20517f850a645a02ec28700ba40d46d788791dc91bfe37f9406952f1794ac4405f85ee4a9a02ecea9206a017402f44998baa36ca02ec879025a049c2ec805d02aa1e7c0da8d5680bf40d40938499025a21e4a7f805d0f3e5a1c46d882d11ae12ec042805f2856501c004800f0a66577a3cfd2a705ee0bcc54b81c915a9017e03584bb0d8a1bdc02f8463023e1bfe29581dd8eae551202fd4ff2d0e237c497863d0dfe36d202ed68711c221a446d882d11b201ec9398039024e07740f1819907c24a9c17b82e92856531c03c97e31562017c02e83430ee21e7c1c7917ea9ff173c6da537dad0e237c4708869125e07749be91faa6af17542e78dbc95bf47c42c44aab8be6198a474c401254d126624c8ea3093223a481a46ff893e1ab43f786fe893340d424c849f007a0324b008db6893340d424c8ed911d321e46d1479f83f607dca5046d382d62a2224cc0c91a9200f424f84c911b222f421b85fd0c0e59d446d882d11ae650406484210d5a50ac27c800910d664fc6b5853311b620b40938079048a17ec46c807b093209c436688e902a605ac0aa8d9b025a355c9ab96ff15bd126609386ad11b620b446c807b24e619ac16a86d30f3e12640b581551b360a240968d5726ae2aaa24cd42b00be049c03c84992fc5536603584bb05126374231867d26ad524e28294678a1a5042a19c0cd258605fca19929a90fb17ec43e5359806e6332998d86111ad4056a0993a0902f1f2c206881691cf1874aff48d38c421aec10f81e90cd24cc2143c0b1050d21f63569760850f65ec2529035050e35fcaad959110fa234c894487d894a40d46bf955b32f60a1c43e861f26c640fa43ec4a5206a35fc01b955b050e65ec43e88e7103644ac7ef8d7985066332473c0372256239c858487da06a35fccbd828726c6189c6bc86f710f935e601b8d792b2a236441b9365011a05bcaa44d799fca239c7e14d63819a0652143c2872039239e14298cc90ef01441448263063621da469c44b29b122de214818b0fbe47bc284936327d6121c2c4489d8c5a4d4a43ec085031614249b186130c464d6499b94ff280d21de080802d2d49206e131862731dd13fe8f793630c4e11d2143c0b1007a65ec06b82d510360de4cb4959110ee1b146bf893728ce6624ab98287117a21f4b3a843711ce22dc3b6860f0e9613fa43bc877113a519c0648fac913b21dc6b199411b0d21de01e84a5113a6454a98481b807a65eccb4881b1afe24dca339573106e022c0b78f9c9037564401e844b00a221dc40d89372ae620dc45e808b2cea05bc0ab84f5201e6344795481b851a1bdc6c28d7904c61ce4bef8621043e1ef40f581e90cd21a843c485d9081a565440d88d311b921de01e8877126e0324ab98837011605bc80a487783e2035c25282d51b0e565443b88d911ae236c2ac85d525a222f4463882d1af2659ca6d92c690ef564401e95952d56236446b88db117a231c4169675086e5e0443b97f0913b0a24a499591007a2274bc8549380c255cc45e9492b22b2364b5588bd048a645421b57919b7e5654131991f11b1227601e97911139623e1319922a9270c6c01e8437086a592c2fd84f502a6623c9959450847312fc0289811043e216c9fe81e90472524acc4c03d011a20dcab9597b8162))) (q (ReplayFast.packedGroup 6 0x1ab4c6e59dfa38a5d7c9ba59dd88d64bfacedc50933b3014cb3059d788d24bfaceac46b23dd535625694d4b3a71b94a4e59d188b6673eaf591f0b39b169c8f859cba4f603e2252c6430d5a129438059c98e26671e1ff87fab38b1dec90e8638b38709d413e8feab3830bc497d594b9b46652c86d59bfa3d666fccdec80b337966fe4018ce4b37b204469859bb900a335acdcc803101233626b9d065210613f475d4d719ae218043028d72b36f5b2c8c454b982da52e2cdac509287d66ce2a5817f0b091c5e38b823f155566c641f9556a60b15549825929b2525dfacd7c18305265e22cd6c5fb2c8d66ae20681e2b353591cbc486eb0b11036601c80d8b34f52d48ef59a5ace2161acd1c4e708b96686c0595b2b33f1544043977588565dd2ccec29b2a11666e1968aaab333550ca035911adbe45acc8855a58bb65692ccbc50509e5665600a806f238e111296ac6ad25a9664e0da85beb323020cbd29307a60e63429b9c5d52a622364968927326e5636e13e96df107a20ec94591b327161204c6d598fa2d65b7acc6c5db0a8a1f7c0c58586b0e316bcc38598b8b661c92cbdc5eb0d8e1e749e34b1f812e2c7acb4c1812d8d659e11d85f50cc9657e0ce94dca6e3023c41e883b251646cc9b886d4b253062c0669929291552ee3bb94bab2af1a343c8595386b61dd43c9594d843a1bd47f2593f867e037c189593d8d021e3c3cb8751065a198ac91c68d238961ae2f4986ab23f647c13c82751f7d647e82e827f1f612c8e26c86f087132c8c1c4991f166a0df459b591f871e0e0c5a04ff784fe3fdac8ac0510636088ac7ec5c90b9a445a94ed29d22314e7635d85f8828304640a080eb273963b6030849b2a1e1322c6ec7c725456346214959c9a9f353c6df81691e0d353e0b681711a9d16a62d485a1092d633e3168055043d61860b2808ab0ab058c13c8090b08b126caad58418bae6302277c4ef02360352ac5c04d2b155d0602d9740afc71ddc3c9558dab1a5e02a8bc0410506545c23e97f8af1b01ac25d845e8277217409d5311810a1304988915eadff128497056f7af36131ab60c28d04c6188410e4b0f81be2c3ab02d5952a724e12affc6b92b3957662899646ab8f187c2338444a5634ac426655898c3e1bb2aa4d50d05bd551626180c2aa0f062c3ef85450b1153fe24d95d8a9370b54060547b8072510612b96aa95072a0c0e781c716a52a0e56981cb150550cea86893499170e4c1c08c8aa70300dcbfc537d91b2571c46b536b81124bda9acd17111ae54c29abc8d72d0d4d3ea838834a5ef130c05d51f3906e22f441993ae9eab119ccb94da98dea1ef42b44d9f82ae654c9b24d9b858a130435c872f0e4535be97b84c696b72d6c1c38b409acf0a6c04d4d55818e51826a8c0fb06a6040240dc29104c61884bef83cb04391e7ea0887d90de9150603584bb08560214c6e845f14d21964b60449985121f7cbef44478c3a502a11cc263051a1884bef821d0d521f64b80405d847240d402e82871b5e127caad8447205600dc24f86ad0a124d8c2fd84c91af2236441b927326ca1b3c0ab87bd306213fc78f44478192406211ccd7f0932111c81a805d0a821e7c2c6849f0dee556c01b84c91af2236441b936502a6055c7aa94fb04723c8a3cfc49f0d5a14249b185450bf6132446c883724e61b3c3de858902a64d922a0c49f0d8a1bdcaad80c90a824e047b184c902ae633a2a0c0c9093e631c2a084c88933111c02e9035093236a46a885df1b6a1e7c6a88d5529fe01ac25d84630c7a36cc40d8d5690cf01ac25d842b010a219a6aac79f29fe5a1c46b88d1093e146c2cc8d568f3f354437b94ff2d0e2384434805300d612ec2158085019a00cc31a84630f3e35546b3817d23a62dc4282949b00bd359ea7f968711b249cc968849f1ace35bc6de8d9f050263b26b3cd6723e6366a8fdc25300f147ce99e828132ae36fa6b3cd6d267a359a6aac42b00d6014c04280cd006612ec36286b51aaa1414286875b0a56155408f84972e5a05426aac053010a03349bd94412fa251ec953805f02a20b0496e99671a39354637b94ff2d0e236493988d700a614249b19549286617eca5091f31aa235546b782811b3d3556356993d2f1935466aa82811aa147ce35694ff2d0e236493993630bf61b3c3de850911ae4a5430d93370b12054c6ab978d1b6936a624f86f72b2a236446f88bd104601ac25d84771416117c028863d23e635a46d4960504a619d28f9c6c5007a58046b88436a1ef055cbc644998dee1264029806b097610ac24f80852ab643dcbec85df2d0e236441b936502ae1e7c23186350066033479a479f82a6014c8e9850523e614ac08f805f0f3e071c5e050f78dee014c24f85092a9250cc264935911b20a1441b96f726c9282e03584bb0856021423b8867b1ba5accc224615a2a6118a24cc49f2ab6032480f80c900d612ec24c850308ee6534c6e845f11be14ac31e892f023e4d3a24cc0c90d5a12642ec96870a83236441b936502ae3cb224cc0c9311a1264bb788d9106e566c7cf4499a1ce545c7e74447a06a01742a0846723de185422395ff0931206e0ad849f0d5a206cc1c937d03320734953805f05e6282a24cc06b093212ec22f863d093e1ab4b4388df125e47ec15392a70332355c6d9881b82b64daa223c05d206a150430a846723de) (q (ReplayFast.packedGroup 6 0x6ac623291deb55f4c2c26545318b6a100408f87fd0eae14c245cc8b9002a119c9c886c108861114273935498cb00f402d84a10992568cce196ad11ae08ac1a4917118ca0284d56c87335570fa4084920ea8d718a4a355aa980b60452d53c5af263125164a2878ab54b055c79a5aa3885a10a42c38516b4f72dc4d3d8b80b2d71544cb55205a40a35fad50c17102d23aaad4fcc0f0ac6308274fc27d1d3d6a7681d96e6b5375e24b278132b5330fc4179841c85eb0fc417a841cb52f0c1c90c436787c60d9ad4ac4430c6d6a4e6c09a91a00209d47d35a8f813602e25c5ce8117156a363d991a090a345c44285a8b82b605b473c59f792861e2ace1c4a133ed5ae6407880518e135b6ce18dc104ee35b224ac4952d716a26249848d0065458e35491630d3d63262a5854701a94816c649204b4fb5da420e57bd89b6179aa82c49d340d485e90b815b1f05364e061964f025535966c982531ac949a627e8e7ea46336f40ab8f88971748c46a44b87891e1bca5bcd7bd2f9616fa5bac3e524d12d9e338867316f12cb65968b6734fa2dca596cb8b16ea20245c3438b96922e1c1c58b2c9b430b5c6d04b67901e20145c44b6396c62d9a5b0d50516c1243e4878cfe9f1b3e34d43c173216d3e3685b81591f196a16cab80c0b50707ac3ad5a81855a0302d3fd00902e6407a98dd31b216563f61f981c0a53b63f494e5a7d90062ddac40c06f097262025c2cb8310062e12d3dc80f170569e60f4821eb2c312342c2563d82b637a26d0c22b2c792526115996106961d8c4a44d5db4f236846ae5a7982ae05bc7ab5a77b4ee3d5c0ad90bcb4ef05cc0ac8f8a96ff2e045bf8b1c9a570fcc0de4b63962a19c45b14d0587ea62ea0decd2b0379243e4878d049a5334a453358bd832e62f40c75505962a19cc5b34d2baa0a0522694c6731379307660e8d2b1a5115862b18561145d69d6603866f1a0969ce1f78372b4af11542964235846a695a43fc8a910fd69c6ada8462b4df1c4c1665a6d8922170c38c99c6b3631b0424b4901b3622402d35c5af0e3d6516ca29594b4d31514214808303124d8c28499a930ea56c499f5a6780b65aba4aac1a912a969968b9944cafc35f84a1653618a8a4d82d31ca472b3d69862a58d26a7ef019425393f6b4bf1e3c8e287730dd94c0eaac81712605697635c81830a960a4c397848b29a61bc2d2dc4a1033a6966050917111ae5d0ad2bc231006569561c280db265d694e3d887f8b4a31cb426e570fa6de4e243ad87850445469604284c12349547e2ea951f2a615baeb75970f1be1693e1ad92deb49b15fc1e387e6b3f7692ccfd8fb8b497094c126908eb493182430190e0a4b3496486c5a478a1a591a31dc74f0c7569162f881eeb487169ca515a418eb21d542ab5a3f8bae17448935a3d8e9e1d5431c5919806207bc3ac87550bee6462d1dc7590ea2143ad1cc113346f16b40e04d27885668da60ecd27183619b460e4d278ce619c46935a37895e125a22cca6900661164090852eac9f061cb275a3586e20dcc0668555290d5da6198832b04d153be01e9768a8d710a4a72946a836f1544ab09489036e65a4a775a33a7f60a6431693cb09b2524ad18d4e52add68be2ea96bb2e8568b601e9920b4575374a9c8c74aed71f4c36d87d92ed54e9e01b93a72ba968a635c84bd280d689e392871f047e1992d12c54526c6142421484b12b4a5214a03877b2b621b7c3f152e3917a4b8ad11c0532b8d65560ab9a22b26f589cc9b55df808665529abd5df26ad688e92788352c65688624393eab43f0194d085a1db28a5a1ad0dd5432c8d554e0309552b4334bc4c685a1789225032d0ac7b1339166fe2ed84b109b966f63be8be6ae7f0b248af564f85365cfa8fed86102ca593a643d5ed105622f4bd44c6584560b5c8fe4c5f86a25ca262ec351066d2e8633e91c68b2b0e741c58c868b2712d426e45919016307a2c7c58f18ba2e8c2ca8c648b1f16445d0858f174916462c8859318bd0df61be8397071e32328f5d9bf23d666f46735a13865a0cd40985a11a89a54e4bb7518f8076463acffc24d33f7095c7f159cd82e205a476659bf8fda66facdcc80b33713fde13a8ff68487097412157ed85225fb2bf5c4232fd562e613e98b8af3b021cbce538782f64e1a8e7c4ad239d186630c99feb2af02cccfd593f86b6655aa5ec0cd297960063b8993ea8ff1534a3f57df8eee6002a47c28d2fbd4e0e08f99cc8237046ca4740a3894e028a95cc5452571181e3039382a90f021ca4353eb88524faa230d45308c11c162548704a98f00e4a635573926e55caa75c05129d5532624894c8b41f1ec424b44fb89f64f92b77c24d006e50844378839001a5bbad06c50526a94d6624d935924a929368b888c71499682e066817b0aa206640a553f78e4a1c7c153863d27ed68268b99558b12f108cc4b5a07a50e1322d02c0490c0a6482d01c03b049a01da223c611088d23fe21b88ff0ad1680602795c6b3ff07accfec65b27396626c229988b3f702c415655ef849a57bacfcc5d50072049caa959f7899254aca1859f581920ab29d6c03d105a478c9d695ecb3e722e400a95c6b3e30934b5555538936554acf7c7590c6567b614c86ee840309dc10059eb948e0b2acf4c6552846679e38f8a4726316796bae9190b3c7013cba559e18eb21d4428958dd8506) (ReplayFast.packedGroup 6 0xce48c2962307860eac1bc84170fe616dc4d689f512d2277c588897c86231ff43fd85b30b5a0c444b48a6e86230c4459a81d519110c463868765151e036c0ea831117d632e4448867112861e92540c3f5060e259c20e835b230a588c1e183ab159a2d2454087fd0b5a075465e4a81ac460fd41838967083a0d6c1d589f924ce1ecc53785b78f621ecc1fa8307083a499cc4885b7092d259eb1183c30756259c5408abf1762071c5a44abf860e265a540d62307560c1c1fa918512ce2b344cbc35b2431259e1fa8307230a2afc3fd870d33921ff4b1183c507860eac1bc8417083a0ce41ab89671502136c9198b03165e071c4cb4a81950232344078c8895032a04547cb4b101e2d0a540c76501b60c444478a8117da2e3c5ec822f35552a063b280db0622223c5888baf18ee08acd55496792d22a044b38b2f151e2b2a597c7090b512afeb1183ab060e0fd420b8b2f06820d3455f4b2f8f621ecc3aa962307860eac1bc830707ea105c5d684db083a48cc1968357122a2c0c59789690bce1794c9d87f30e892cbe0e38ba9171e2ebc588c76501b619c45d54b03966a2a045a38b03162208b433887650f1624e44a081fb35562d1459786e70e261d125d6d62307860eac5d68a8f1502073c5814a8f83aa072c5474badac460eac1e18b43175a071c56555fd845a08bc586529193822efe40789b495872efc0e38b6e95171d143a084d90d4924563868d012eea19a23b7c22d2522246cb498109021e2b0c948891312822454448866f03f61dbc18783850f4a2a2a91cc76501b62eae91c87a4961319bc9488915122622444a08b092bfa2eaa584c76f03f60c3c1c287a5161125364a687a4882f0d3c1de8416b6d71354347846cb6d31c7c11f8724b6cf18b43774d4782da05cc6a35b65808209fc0464907b2ce199421780328b37241c2cd5a498d721cac38f4ff38bae3fca7bbc5031eed3f368719a491f9952b69c282af095a52b2319c7310e5a18cab71c40902de5b8a946c2af204d31ce946959a989f313c6395aaf8ba66abc9c95b6389264692da5c48d36956d8633580b5020d6d7e0b78f52b53b1f7cd4e5b5da88a40eadadd1ad272200548e95b59a6c66be49b75b578a9256c42c45a9dadce5114d4e5a838faa1f6c9e5862d0a0a6a0cd965b5589424a0ada9cd1b1a3a204466a5b51a5025082da7d1c52ebe1122da6c72b2b416d2e24986ecb6931404c10d33730415e16bc297cab68f1cdc257846909b96d163109192b68759ac8b99198addf09d4bfc4d238a8e15249aa84410a0e348a692c2752ddd348e2438491266e194c2fc802308bd336e6918d251022336ada0c72f2b416cfe32d9554b67b4cdc28092f1280d6cee197832b03892f9e21d8be698df03841884c4f98de313c4018c4c98df202c4038c6e98e731cc628881118e16ce63ef9a9cb66f014c28499288927151c2498487088d6cd6a729a28b667061cb635b31869e0d5c1105b2fb6520a5c5c35b2d852e6452d95c77d0a1d6ca63ea87db25b56c9e24086cea9eb00f4a7a5b25849a00ec4205b23831a5fa2d90c04b02f66c7ed8980c0b63b06041479788a59356c49645b1b86620cac13648ff8de21bbc3de85fb11fd506e02187df2dce1bb4138941aaccb16c4b325b1987e60712d8bc22b05b60962d8ac37707a5696635c872d34bd4eee2509a5891fb13f4210856711f223f443591e30d564eec9b65581a5a2120cac08568b6270a4c04d59138a6a644ad0bc5c70a6a54daba7c55102955d262e385352e91573625e88bb342e5732a50c4f52e9d248613e94a1124224ac8b8883f23320004b355b118b360a9c3f68724b61f049c7655b0d84ee0934b665b0b88ee5a22afac4a12be96c26066817b00964b8ad83c4ed0b5e155aa9cd4dd2a7224f2d82c4b1092d6c0e48f9618b603107cb235aff84ae5ab209dd619035614fc063813b1085573645d91e32b9a236c2e28c74b5fb0614aa75af9819e6be2d7dc52308c56be6028818b0636140c0805af78962153424b5add8e6e1874d6e86f09713148c2f04b5d97122d645ae880916a52e26d7b8b89101a2dcad7bc80b102a2ddaa22c491288a5252cbdc76732f56bd602d93ad108a582ad79c46527f5578602195e0b5e3095cb6654ef80b653bad77cc552652301ad76c06f0cbe117a987c72d0e49131698784c4b5d713042bb55e1a81a5782420c05b2bda21048cc5ae98caa67422bbc57d0aee16049805ae78d721cbcbfb52f38a0e4bcad72c0612eba01dad71c46b08896b86029844928fe51aad6fc4772c5d6b763ea875ab22701fcc895adb87c245f4d685ad987fe1ea4acf82d10fca57fc3f15ad786b65f8ad6ac3f5263164eeaff993b0b516b4e20c970307de0532226c76309be1132c3fd87f15456b463b58393061d6b3e3bb9778ae031de4b805acd8ef20d5419255fd8ec21e2a090c1212bf96b2e3bb8be681e3139c0785ac9b4a648dc3785ac7893e54c2d62d4250c5a4f2caa185812ecd66b627a99acb34b0a6c0c687df33496b0e07d80ff06360652d60c57b0a1d235635684ad11a96afe131821cb57b45c4a535abba2e65d02be2c06b09765f12d5cc4bb00d658bc3418462b26b19bcc9a50f5a1ea4ada8f6c41123d96ade8f692bb100e20444098d22b18b00dcc62516ba56e45aca5059b7855e12b4cdb5ab5a6564cead59c411178d))))) (q (q (q (ReplayFast.packedGroup 6 0x69b49534bd98d7212cc9874bbd8b0603d42c34bbb82e65c1a5d8d31319b12ebe34995ba975b00f4bd74babab0223625d4c05b288d2e56295999f0a592e4e2e68f04971f2e3c330498b931605bc0b9816b1a952e3e2598b6bb6d2484c38f4b679bae4da46f14b638c864e9a5a4d5cb26d92d1e2a6969e968b153cb4f4b43a85a36da597d1c531e92c462b8857f29a52c266348c6d1012318a581c25718652b9e906832b05a12b96d9a84448fef199433385f30fee12f439249f5879a27d2570da7519fd2b3613e99b7055e00048dd4acbb4ca4a4a561c46727212a3e93992d10ba61f1cc7b938a95031ea43b987e293eb16049d249df86ae0c0c90c49ad852a5e224cecd4502da36424cac9dd1022276a4c5d9cd1a8e36724c4c551097e664a4c2c43b0f02535cdb5497789d2143a4b2c113080216b40e08a652916178a4aec7630f1524563c08be685db0fc4176841c837b0d6c0de8792912f1dac0fb830f2aea1e1a189daad04b106f63ae87790eea327468181bd06c225746678965181a473468786811a1208b417a8c81112e07ec19e8313111e24540984965ae5e343a4aec1bd0eea340c3bc8c9d0ee6345419d839312ba225c997495d837a47344ae8c0d0d32343a4aec88f122625745dd81bd239a1dcc68a8779193a0cec3ba8d030ea607ec68786811a125a44116844b35b658a40878cf292bb06f4475c36112b9225e06b812c837b1de464e877719e22b8406f87731a2a1d743a981bd199e569c447889723f223ac0ec81cd19f625945dd4967902633ea4b2c2fd19e6137c085851f192216342ac85e085fb047cb6b41bd8ef23274570877719e2037c3b98d1506b647844b281bd112a24344bb896717760fcc68782fd0839259e4b389798786588a4bbc66b0eea340c3bc8c9d0ee634543ae8c590d9a07f430785e91a121a04344994c92cf2b840e38b6a92cb0de41c38cb707de10624b1cd1319f620546674915820a044c48a920e929b049cb16491587d22eea3c3c2d72e651dbe3ba993e8e2315142c346338216483a290c32911ea14822dbda0f19f9134e013801701f10c46a3780ae837b0cfcb984095837a0c1c1fa91852c460f141e183ab082e10741ab85b701060a6c14a809509a61d1418885c50c660534537802f01f217942f387f30b124b6c27a878108521c44214901b1fb625343b786091df205547be476f93d2259c4db4711899a236445e901d086a57cc0248e948c671684d6a4311860e588c2db829b04e20fd420b83ab07860f1418881bd052a025426987490e8a1c4438487130e1a1bdc041841d06b60d5c19c832f230a18cc347891512c612342999ad52b3a030405780210046016407c85f9351a1e1c27a89851312174c4b284cd12ee23644bc92d10ede159c0e38ae49313175c4b2897720f63f6c1268978930b445c77d897d8072049c03a882d324925e658c81c7153d25de5de8b09172925965618ae692c71c443848713029a16ec2c38a6f26224a74b75899c922b1c24d538a6f26b63342319c3070e8a1c2438983f50c666a9c98880c08c670c1c3a483f5083a0d6c1ab87450e1a1a942fd8709010618cc2469ad50f661534ace93550182655c86d90d520ca3f2c126982e8c671c442dd8a6f23ce10a4d1e44d381060fd4183841d06b60d5c19784d909b6134c31995b312c61fec3ab87b30f6224542dd4963860e0fd48c2841d06ae0d6c04184d90c660ce41bc870d0e62258c2a2904316c625947ef815b1e4125961298b93038e2a724b1c7310e1a13645378429026630147f1894d12c626540e3896492c7259c4df923912c5259e0fd899f038e25ba4a6c97712f607ec4c4463387ea6b548f38d0131221d3c3aa87b114de4d6c398863308523014a7345b7860e06f42db9ad523ce62443d88713262202e22dbc30707ea10742db9235065e06f44a687b333921fec4b3801522be02e24b3c30707ea105cb1183c3230a06f420e832f06ae0d6c2db84d9246a253426987b30ff61c343968731339215342a28491075656cc05c8967015e1d6c0108023054217e430d80f9171625e24b3c35b06ae02e4057802100460a8407c8967171618bc4bccb631f0644a486c91f71dfd25364a6848f2cd1253626d84d30b766c1421689159a4e14b22dbc307018506f6b1183c307560fd4183841d065e499c2db8915037a6c6401785b314dd24562db871307ea0c1c20e926706ae0ce41978311230a588c1e283c30756105c48a87fd0b6616b42da980712fa1c4c3868a6f0b0e00bc00e842901f226b44c58977130a25844bc95fd12f619c408583e3129926b65c5829b32ae6a2c76d81551ec525f61fa83072c460f0c8c2841d065e16dc48a87fd0b5a16cc933835b14de25cc4c881d5149d25a6b7a8da292cf6cc415049158e221c243f992e5038116de1fa8307083a499c1ad8357065a0cbc8c29623078a0f0c1d5841731221fecb0985b70b1a16cc2da874f0eaa1ec4017801d122a34ac0a780f90b0e6a8c4b389ed12e626445388a3d146e036c3b585612af9259e1bc929112ce1b9c14d8b8b12f626245b3992a92cf10a43a28741151602cc3358639171607c449c897a86232a044b383f5060e1074933835706720cbc8c29623078a0f0c1d58379082e0c443d88969038a070405692e492d30c1c1fa8967083a499c19687550f661ec448a8a8106ae) (q (ReplayFast.packedGroup 6 0xfecce485a50ff626540578a3d0e1a043c503822f056e2734175c4db05fe025c05f42b7880a51bc1fd87b5120a3d8c408926106ee0ecc0c089ed06766b6c0fb84db248a26ba15ac2b9080a20443d08381068a4c4420782b7120a10147b182b506ce273417584db06d10d9ea378905080a0ffc7b1962d31ee26bc16e84db05ee0b3ca6682cd055a417c1968d92856b0adc48289a307c210147b1842f0856265426d8561139a0b641b388ab115a220c15a8227045e19a450342b5913e068c15a42b7920a268c1f0946f080a3d8c37b870d0e26281c4ca822f09b615844e682d906ce21fc15b456185fe0da604b80c2868b1014408946f0572268c1f08f63068a04241b4889f0ac21c343898a07045e26522b0c2271ec610bc2158669140e08bc1168995135e0ffcce0436990220ae44d1838107c222ac8ff42b9a8de24142028f63102210ac20093a72bfa16b42988d010dee1c4c4fc8a3d140e265463c87a1070208bc3008561080a3d8c482946f0b5a10046808a07045e0f7c0898135038a0da404e88ad2ca2220c4d782db0571180640895fd13f24e9c3898c79085614c451e860109b62592300c811045e0e042b0c973068a042c42688a9240104be408812f0ac218040e989728c03054c2b0890528de64fc40883df0392268a2b0c153003a00bc2b09acf24f604022b0c153003a00bcce543df880268e21ccc40122c904be4a985610c022044d1e812f145e27b2097c153120a51bcc9f84051ec60e64408842f085210b4215833b2e62223c0e993112f4628f428a874f0f02672452d899507be69944d7924306ba281c097822f241d18060a98811091a162451b85631d5515864a9815300620074cc99a3d24f6158430086910d2e1a7452c8221146a27ac4de81fb0ac63a5a300c66b24f6054ccc99a3d0732289c34086990d1a3aac3e387c50ac6279451989b314620cecb9885e903f6628c44a456192a61584d3e9a748ac349ec0a99993347a0e6440984050ac23b34783860107a569f6214842b1e13135c2364601ac5a10bc216932f240e1dd452086010c0a3c24d978e96b4eb47340e9896c92a7254c93d84051ec6241451794c19fb6327626a85e68a2f1e1428b4a2f82a61234214842d1939254e1cc815310221014b16848d085e10a4216842b145e15642c3858933263d8ca3789ed327e0cec3b580db26225e8c51e85150e9e1e04ce48a5b132a0f7cd3289af24860d74503822f025e483c452888f12a6246c91a86090c0a1f448a787a10dee53044fc412f820a04bad32c3df067607ec1159235111e483c082810f13461004d1b4a2f902669d4d1e9a6534fa279c0708a2eb4fb649450d80e113c569d6408842913da03842888a36b4cb28d407089eab47b10a428859cda65e286450a8805140564aec958a0cb3631dcc92f5993891a10a421685890eee1452ca6ca6b1026292ac9fc48d005e053cafe814aa8df51bc408880b14ed327664e8588b2771df4214842d0a1d0ed63bf87af076a1f8a318c42f08521dd4346863094cf292c40a8a66b25729b44068a4ab24b10a42158697323f135423642a5812e0a92948c42d08564a42c7bc3ff0e266702c56c42f085207dc0fc89ef14ba1e0c31c57af8eee143abbac42f08521dd431c55ab8ee656aab99c48d08520074216802f132616244088991359e49ec3bb8a74ae0f299c536880314d55c0e4048a6699fb00c400e877b19f95b5e99f86a0a82b0fc4a0a566985e61c92529c17b02fa05fc20c970307de602a4eac01d05f6026a4e3c9c7136a27544f3889714a558b6214901cabfb16b453252e3885e10ac97155bb939629643668a6a9a5334a452c431d885e10a4018801d026618c418e821a94eb03e428a4a5794ea56ec52b880314a556ee404880f14ed29d65388a75100a293aad3c77d0a2d55d6217842b0e1e455a4e1c9c303ee07e44f4550d93f654343488f62aa1f54347b18691144d5436347868d1fb54cbe9978a77101a294a997c813100e295a482d32f14e22054529460d920a1832a73c77d358151be53a880714e1513e20082d0a74f4cbc40888072c2629d29cdca151422200c4078a192c26280a946ce0d251a3fe282ec40d082241729b6c9bd06ae2832997c8111026293a988c973102225aa987d50d05c94b8e3868660a523169429450cfa19e299a933c66f1379497e3d492daa46b0cecd6842f5891e12144ef835705ea1ca28ddd1bb144548ce26c846c977f136426d8d9913822efc4df4d998ce228a26b4d91f1b32362c1398d6893a328a45158803145926564ca89d0935f26bc4e051f7885e10a4018801d2b761dd431b51bb8cda28a2867c6711379281e5038a62935f26bc40889be940f29844088a069fb727ec514881114553df62eb85d9219d3d8e5358a671022283277cca4b14d6203c5334d9d94da201c5354d4b80c2543a6a3c1a9288d35161ab9a989a5762b4a2781cf2735349e91d86ec9a136ad4b3c4d0389b227ea67fc2370cd133f63bf822099e70d5cd3e4cf189fa0392668c84325c62112077c57d01de144265bc5fb2f3d32763c28514991b10ac214846c9913095c4204c87a70a09f48b992b699031dec3184c7792fe27c41c68a14981b12fc042854f33612d6e1298c8696970cbc92f439396b60dec1c98b4a97db021c2a5942281c71d4c0714beb964611b25f3c4bf0a46) (ReplayFast.packedGroup 6 0x28342b0896b020a2784246801d005e27ec0fc89fd0b0603fc2ae80df0bb2340c779422781de04bc15a40ef825e03bc508880f1406498c7b140ef825e28444078a03020a27841a08f630ed6096450c858d0b4a16b44ff8999021e0c3c4f887a1070e0bc4077896b1fb6089c8b389fd0afa3272113cf6309aa04bc50883412c5a1234216802b11de23dc47a88912d26252cb4a9249044e1e9430289fd130a2812187c10f025e28447b18259143210bc21687b5240e530cce486f70e1a265450383e9045e213c194891711ea56bc8b38a050f0227f2077c12f04b22864508880f140616944ff85ad1332043c2c6810513c20d047b1842905e203bc4fe916711da23bc47b866b089a5a4c9718641140d0bc61b2812f133228444078a03020a27841a08f630ed658b44bf83d316ea22ac44984db2d2a31bc85780492f9d041612c812f143210bc216927b14221d7c4078a0305e225fc1cc92db240e1e644f88c7707ba27fc082858d0b5a26645ba810f038e22ac4b588f1061e459c4fe4105825e10b4217825914320e6490389f124f628443af880f14060bc463b92db0f3264fc7b1962d08da26649cd840107be06fc37b87130e1a07044b5809d132a281c082834d09b60f8c11788a50bc647744ab855905aa1f4436282ac88db04bc93d8a110ebe203c50182f112fe3d8c24681c712d6136c18785890bc50f762168259025e286493d8a110ebe203c50182f112fe10ac2d2853122a626640e3896a873304bc93d8a110ebe203c50182f11ec612343c2858929810bc60978f6304b22864214842b0a2e27f47ed84d5252227fc178874f0f060e645028999021e11b40978a111ec6096450c866b0d3626bc1a5878b11da25042c6891307ba1fe2178ca111fb64a444ff8f6325b61e64178866b2a1a1a6c3418a05135e281c2f4834b089a67da178c2f11ec5145e214842d01ea15f428b456186c249d44fd450f8aba037c77d43a9939a27b4018801d137e086c16b926c86cf0d3c1f783a908310c3e214842d12210bc6214842b323d096612c87ed2e0e295c214842b13a21354237425980620074178825906ce0ae451a927b0a1e27bc3b891e132a619ac1878a2a8a1f09641b382b9146a1da41788031003a4784ca9866b144e0c3e9298687044229ac3cd89eb14b226f452f833d03f617a428796e51476137c413888f12160c3c3e4860e8a1f27ac27a801d005e03fc4b883fb81be3a521b3ca6b100a292a12cc2f124ee28ac19d880504b22904c928a2284b30bc493b880504b20d1651082b91435096640282f1085a10ac51091e10cd61a0434c8a25136208b493d89e3067a07ec12c8a1d0a5a5b94d21810512da266cc0083ed22f909660fd833d045a1d9c3cd84df068a209443d830f04b20de416a841a868b17a43a642f18fda04bcce682b5941a64944fd412f880a04bc3f68807339a51bc6ce9925145504be202812f14ee0ad47b18a71068a2974178866b0cda4b8c50342f1825e29dc15a840514e20d1c1a28a5d0ec20bc4c3483dc85e304bc53b82b5120a10145388347068a29747ed9291147e3d8c26a87612c2626941f0810f1136089e7b1842f0856089c1b38669135e281c34d822f0e8e0bc44ca43dd9ec61bdc389870d132a281c117914e868b0ad420283451fb50da633c92e286cf3d8c116822b140e55d44ca4345856a24142028f63085210acdb542b5825e0ad419d994d14561a44d3e42b5825e0ad453542b988520074216802f359e1ddcbf182b906aa29d215ac12f056a0bae34b8a2a856b04bc53b82b514c624cc515925313de2974018801d13820884c9a42b58d024b8a0fcc6972ebd04be409812f056a07e41a2932f329a67243a7926f05d50d160fc812f056a0fec1a28367324a55d4516929133921d3c3cc87b52ef249bc4d88a1b144625b450e89f3144a0d0c11687690216137c1ee963486cf0d14217842b1b3a28d452c929122b21da45138a3b14be494c26f92670bd226f493d89eb03f648d44478895104e24343df860e868b1014217842d08561a4c3ba92152ef20cec6ce8a35137a25c452f9291240e1da41a1822d147627dc08583dd0702483c447924913d6543c49941f9825e0ad40fc834507f60d9c1b48d9d324a28b21b4c48f090a10ac948961307321e642878369242a0cec391450f890a69f4c9286872ea10da637b8a271362286c5118a1d0e1a1da426f986b14490d9e9298a2d07321d3c9378a26868b204c1a241f9825e0ad440981f9068b4cbcca6972f05d70d141758a4106770cec1b34345b29a1a5c51042eb8bf626d4018801d12664b8c11089e7326a290a0fcc12f056a0d14b97812f056a0d14175827106ce0e5cc9283690cd61a040fc89d7136e0d0c44b927b13d107e63b386cd03f10fee214842d0eee0ae4b99850e83f326c44e98a2505b20d0c11581f90bd255aa1b4c12f068a0bac13882b506ce64948e6893306d20e5c51689b113a6278c9718343112e19bc5124369933e07344b743678d261a348fb4345856a36744ec89a1252228ec087834514b21dd4bbc81cd12e10d165139253137a49ec1a1822b13d607ecd6d42eb825e0ad4c928981025e0ad4c928025090a02bc17589c486771b9c31842b9885210b42be97ae856f10bc2158a25248626c215ac811080a009424289911ec62414a3782b913460ad44fc87b514ca))) (q (ReplayFast.packedGroup 6 0x10ac04a841706760a6c04b858325b210549308101065a053c483875f34ee264c4bd89611306261c06f855d1e0d0d1e2478c8d06ae09ac591829708290c7615b8429085648cc12c899707ea07e4247848d003a00bc37686f1082e0cec2c1834707c203fc080831d25b10f862fd8d4f16850d1e20b848d085e0074017842b0ebe19941968415063a0eac08082ed131d09660fc8258868b270451c89dd139e12643b18da08573007401792a8854b049c78041f98f7e0d1415b84d709b20f8492f83470f7e0d1415b82a509b2135c3e883e107ea0ae43ee925d083633f441380b736c207e46b543478f7e0d1415b84d709b20f843d483470fa20ae4018801d005e1f9cb4787e132760f1c4e5809b0ef604041119205060207e443d42a58f7e0d1415b84d709b20f843d483470fa20ae4018801d085a0a943f3968f078e272c111809b240a0c0433087c4885b10bc2148c80854b1efc1a282b709ae136415c842f085a1f5c1f087a90fa20fd43f1925d0efa33f43309961054a1f160fc8fe2868b5c9c3b9925f0f7e0d1426c82b6868b1efc1a2992a890b0d143df42b98f7e0ae41a2c4d7056d0ae63e287a9109a1f143df848f085e00ac24282b709b21f4415c932736520d1243fc30104d91f163df87c5056e13641f047c58f7e0adc26c887e83f307c43e2972b03f1220e0b581591d0521feb93992a90f73a547ef93d71ad5213e74684091d1d21363b992da904f0f14b11482585aa6a023e2c42f085262c219fc33f24711efe15b874d885210ac2374673891e12145c592e5131518e649190ae8a3306046b343fb8086505a1f0c7c514d90d1e217842d10490d1624796230dde1f9a19dc0ef07ea0becb7091851696264cc9f8975038e68dc4d242b786760adc1a28347336204ba1a3c2b7067627ec510881514510d164fd8a21101a28b219dc34506760d1c1fa9185144e25b4018801d005e025492f89c50efa1dec3bf8a1b01fe288c11189e301be07f474a4347868a0adc5108a2d10125c9c514433b860e289a15bc2b7144d0bd6180835724310ae63bd925e856f0ae44d8972f14520adc0778a2b07f60bd451191bb13f61d841a3880b145a45d4683925f1336274c28c83e1045e2874087889a85eb10bc2159243060a136c20d85e705ea1f7c3a242b989b6007415c8a2906760b540778a2b0c7227ec20d85e7078a1f7c15696108c73202c16d8a2d1a0e274a19dc2b914520cec1a283fb89b61dec372863924be28b440589fb060e693406196c708350cee19d80ef0f7e28aa19dc33b068b03bc515433b857228a450d8a230ce60cec4fd880b145a341c92f89d30efe1d344a4433b89b610bc216830708361f5c2f342b9848a1714018801d005e0ae419d927b068a03bc51189e3044228ac0fd927101fe0fec4b648258efe1d6a31cc42f08521b9431c47d194ce28323e4c7370fcd1f16b818a4a8f7f10a421694e68f6b47e48b34661885e10b43af8d290cc21dec905474d83f6278a330c42f08561d34330479b9fc63f9c3218fd28f33010ca0c478b9f623c647dc98af1d191dae0808b8a863b0f0c24786f106391d7e8678a5e8e9b123c00e802b004a1214017842b36d2241c38f46cd865e0cd413646798a5a047c2df412f825e03bc50a425981de096453b449983e262b211cc499047119c62489210869701f41a5466f85366c8a320c77118dd18c62169af686870d0cd8b4607867e49222cac33f34a90d062618340872f0e5c2ca46018a8a56922b0c043086d0d361a6895c8a7b189cb2b453189666942163c04b3051090e16382428a2f1dcc670450f89da599226ac4b935d911b61fa82d081df1ef4077444d88f6536a051c03701450f7e25b979087bb12e48e043a98a8e5eda1ccc6ad0c0d0e1e04e936a84731ce411c4369865e641a1a5c49b26810d0636299f4867b00e4bc34329808235e2187c4a90a790c0e01d92ea85e3108ca7942b589226032113c173302907de3989684820b03bc0978a15060e29aa077c0ef020a089c77c830700620bc400e80ef020a089c77c8a5713be48641a7821b08360de419c832d07ea69bc15a870d060626fc4e689db13da293c53082d7112e07dc5df85d91f690ad6082822714ae3be407783f524320cb4d37841b06f20d3c19c82f113be10bc2158669056a0c0e40789b5138e19c452142f181de04141138a57012a3be2176c14f17150ad61d489da844f089c214842b09ae11ba113ca2701de0964246842d004a1214017842b044e0d5c18189df05da2d2c20e83f307de269c057815131525baa113c10501de089c15a89b106d228a4512834b1b320c1c04a921908360bc44e2834f06f2274c44b89e285e3486419683f534dd0ad608289d0844f0964516822701de58b404a84db01862e1cd424227860e03ba082c0ef04b20d6c0828227324a6a5c5164227820a03bc1ad8259091e12145139a7d0d0e1e4c3a78a6d07ea1fecd4c872283f3270c4db89ab03fa26a20dec33d112d04160828a2701de0d6c12c810514da48641fa848f091a10b4242842b037a4784b1487930d0e1d3c8f387fb0b761c8c08982be837b03bc1ad97e304b2041453683f5083200c400e802f037a27ac49983bf077a1a7434880fb043e6b320dec105091a160c525830b003a00bc07f8a350a1e25c2082c0ef04b22afc93b81bc81df04bc07782271406) (q (ReplayFast.packedGroup 6 0x27ec46d882d13b927964f297ab11b2235c46d88bd118e20b44fe905f02e6422c226897293fb130c218846f13ca17542f3841b0822330a4f2cfdf210627944fdd595225927e60b681731d9d27de2998535345227a484a49f3a0d627a487049f1897a468424b49ef8f7a547a4f6c1272aa527ae7f189e9af5654ac8c743a784e60c343e583a693cf279c2b485330a76125c25e92d71be5279e0b9963c93c73f8c4f197ab13cb236c416919093c767ecb5549e1858e249c1a9972893bf1d1c37a481d81025442086c10d10392776030919128563af24edc7df0dd9275639789d493b30a349e5862d0a02550c37987d30fa1275e067999693ab0a443ea95a093a70a5cd4186f2803b007460649d1803a4fa24e7c01d36ad273600e98208b6f00742db49cb803a4b224e3c01d2ee1271600e9b0491c700744714121803a04824e1c01d35b106de00e81b6846b007411a4111803a04424e0c01d2349116600e8458937f0074d1a49bd803a510a2d4c01d0b5126de00e95fe888f00742234219803a08624dac01d2d9126ce00e940a8e3b007438e40e7803a039a4d8c01d2d0126be00e95b093570074ace49a9803a521a4d3c01d29d5269600e919e93470074a2e49a1803a465a4cfc01d14dd256600e8958933700748ae4497803a125a019c01d006526662a894272e9d26564ca82713311265664788d91279264e14b966291df22f42b04493803a1cac8d2849311dd2646302827f0f31263e00e96c9015a4b0a219d5cb0865247e48f93d4930f4cc4aca496f894225ba4c2c18301a655c24c1c5070c46591a4c0d1ef128211d24bfc49b0c120124bcf497b89fa159a4bac7cb345d25ced6387cb0ba65aea4b8d39726f125beb03925492db6cd4b23496b803a469444b85470a9252d4a7849658f720dd24b0c5350b8e15a24aec01d252a130404284450886186cd7592f33691225e00e86b9234a1cac26080832bfe225c24986510dda255ed319a4892a710dc2b485fb279d25064a0956692970a3ca8448cf919247cc46749498e72366c328889692831ccc147955103124d8c8f7850905d2188c309867d0e424cdc9138588924700ec46c88d711b622f44168437086a01dc0f980d882bf057c09d491780fe126c21188d911ae236c45e9171118e20b48bb9781089a1be44354911803a018446b88db281a24144168487097a1c743d48077048a2442489c2932a8d24468f38308921b11d4cc8490b87ea567a483c5fb26a524160309171118e582cbc997808627563411796ab33860d2418948f5a9220c42426c28d2d82523c39c8263109a0b14cc142398526559c237823891e3126cbcf95bf127a63b4ac696ab0bd21db446d822d105a55ac1a4978291a7013414987392756098cb3f88d2842f559c2848189042e4d8a477c29d2add22fe18788a2915b102c5fb48aba3de14240c49363344266a2454d79f2b7e1db49f2489f8936108caca86ad2afd1ed6b2384f52f121bcc0a9997c8217126c49e979f2b7e563446b88db0eda17a411688c7105a183c9f297f12f06242c08587b4913754acb4d4897803a1ae4260808536c64f8a18ec109063922563a9855691274a3c440c40b256521ee4078c0a90eb0a649fd954708e92136260872b0d725b0416287250f52623c90d47d1843e08740f587850eb51f1600e80cd00a600ca3dfc37906ea0e223c3cc93194a202c653477987fe1c6c168476387925ca23afc2370cfe484a3a6d7631ec11a3ebc492252c8d1a0e8418673816e36ca330c6bb280e68ea2d5ca8303a207340e48a868acb021c2aa94d68abb1e0445f44998312559c041854b02250826233978d0ca615020e2d30d0ac90476206815916a5044e00e80cd009652240a594bd038a6cec089811d283e082407c448f8afa15ec1ec448d8d5a52b2242c065094e51840029448885f00740bf854b019a534ca5e92c30096521c2c394f90b5610b6d9d911b038910ae61587df30610906a9095948477007411d8241006510a600e9319341e1ff220cc749180d041624d81051279105eaf1921331e90f860e08310868f055c93543458b664c6219dc4af08ca1174cca845a863b0fa444042ebb3fe425412b82531f750ae601b9279011d0ade01b9ae483f305c46a3412f8326064404b83d0803b58b40fc801d025d096624d8c75020b548c22840efa22239bc8a39a1f224900c601e99c2805f38cc0c38dde804b0194b57401d81de00740fc802535ae29c2012c2b7004a13643a6402583f21e242428ef8803b10140fc825907ea0074335802f00620094082833b083a106c07789cf069e4db41bc8a71244627ba082c031005e07e477c40258062007433581f906020bcc17d802501de0d145384031805e09640fc803101de265c18082fb004a27044e7849900560414b5297752b763eb2082c1f904b2007433580ef132e00ac09682fb139e009418089c109320bcc4ee8a39091a25d415c83490f0e21d4448980113de1de41df92db0b1227543398992805f007412c81f9012a0c1c07782eb01de19ac0fc848f056e29c434d86830d1e1bcc5458713068900ae1fa835b0831007600e842908563c2415b401d803a09640fc802b1df204144cb402b860e48a415b401d83f20074012c48f060e0bec378401d84b20fd40fc848f085210ac15b8347063a2fac4cb83f5091a00740158025005e) (ReplayFast.packedGroup 6 0x59d240cc451103227742618a5d0526559c0968a672aa266bc535ceff29523e0a533c46f1db24364093873915b9298e04e80c094bb027447949dd88a220640329a110ab229744ee893c94bb156452748f3898603022ffc06534220124d158c7504b2068c46c88d7117a45c44638435086e45dcb0e85ff0c9b08bc8b388f30c99206640c904494b3130c72f913914af0a1c156481990322962521cf03050e376a520c24d2d9d28fe030918f28563aea4f1c411081a417a40cc4c300c220644f182930536106c520847514ce477c8f786e1025a386453085e5147d2906149829b083601842618a410bca4074aa5812d147f403451f8ebb0bb210340938ad294830a4c2618a430526130c520818914ba03024f1c8190986295c531847513c6018426187473592299c0279789369e110ccce8581083647aa533ca3f20d5298e2618a6300c2299c027861f1306591cbc4850128264e7a533d5671481295e03084c314ae11d44f195670106130c5208747009e53c4bc484430b021404bd0946a94af01842618a5714c7554471d828721b9295eab384c31482290e0608a5714c1206652182931031290e2ac956714862062530c08314bf151425f849694bb151404184bf092e296e3719b5c94b33f8c2ac8061149e3e7caa58fe72b2a236c416942b1d15295e30f9a1a949f176451c4a438986290c14385d90092292eaa988e5824e374240cc5591486176463a881911b222f451d48198076126caa98c75024e236446f88d711b6277445e8903118e20b4bf796752b82463c3058c9120be239420687ef12862062521c5d9123300ec030849b2aa6096463a812711b2235c46d89dd117a231c41697ef2cea570403b860b1231290651f8eb520de50aca959594947f176451ed6c3340528ee3ef829b333a063401a90ba9473018424d803d18ea0964aa988d911ae049c45e88c72cea10dc227876d28d122963ef818d0e21114622888a51afd20661a68818946f126c2ea84cb11c221a40ad983a944b54fc9dd8199144928d603285d521e253fcd159a112a7e3c540cc914b2ac63e62519c1132f1128b680289e381623862452c8a5145a278a518db1d018128bebe994af267928b65148fa494573a4478e95631f9d28a6bd588d722e245dc4639781045e126cae088db105a236496895350346069c0329a110baa00ecaf6943104a2071ca314a279d363c9cab18fee944b3b847b4956321d1278e4f188a49447107ccf08a218d86125a50ec7cf258d278e7d289e3143702c47094a1989ea21da48dc17b122f0334a5e89a891ef02c470048a5922e3f7c895874b89ca5a6228fc5bf2f6a16e2272c065342200ec03f849b11ae236c8b888c7105a45dcb5b968b2f025704af6822f04a2229448d88f70a3e1d2c27298970c9928560938954941b49541579432922f3f7c48b8a0c9423591cd239376941b54b48c79082940f1024c3e4a05850e416a4ffc061007a554cbc080772af210da4f3c0b11c11254e92b81cf35510c4e032959511ae568c8b8831329b9245e0588e58922300f4aa996750a6f5164b2a445192a640fc6bf853712221cbc261891308de279c24d84512f5514de29b8fe313fe126ca9880b11cba245c89b45378526126c39c8a050a6e013c30f978908921bd44f7c15309ea27ba29bc73901620a4c29b4a058e72280e24d84c308625eac237845191b620b4030803d28061142488c293277e17ec7f18a030e5e56843bd87bd01621ae404197ab13ce00ec48888d92f12185c968815313e64b5c7354a03af560124bcd49e78e5e0a4cad087bd01621ae404185d509860184bd588d911b64b44416942b0d9200ec4888dd52c9e6c844f349ff852602c42ea849b00c25eac01d955311b2235c46d8127025204949689171118e20b4ae08077048e27f4bc48153005e5a2cd089462805f054c2618e711bbe00bcd908df50a7625ca4fec4c31c823b7ca9f9b211ecd14de2ea849b08460184bd588d911ae236c8b888c7105a5704a1586c90076554c03b8129024a091c706807f27766844b4581c7114a560447b85370a3d1b262618dff1d2254fcd908f1c88a3236446b88bd118e10dc364845093ef049c77d49f3897a26bc4f849dd807a018424d88d911ae236c45e88c7105a59d421b95c12f0650ac305957c92a7254c4ee903f13fe020c2ea849b0986280c7f1847513e627dc8ef97a513fa54c431484f509d2236446d851325a220b4b27856702e6463c82f4a038e561ae424d8a03009e187caa3958908920a6c3de84f5201a05cca8f4a039f9627a483249dd92a640fc4ee903f13ff35ac4f48d8e93d705cc7f949e59e523fc474e9765364127764ee89eb210d27764ee89e393d23ffa4eec49b2a62236c41688d925a217547f38fb71f960184a159359009e187c74a8e010892593c27a900d307e05cc79093b72eca3f824a9c9dd13ca55142ea94ff0862130c4a9964f0bce144474a846f19de27a46b9495392a63f8c02489e3210d254e39597ab11b222f496886b9098627f429985d5201a00f40b9895293fb270406049e593ba27946d949fb8ca24e724f2d12901061ae44f2964f05366d349dc87db0faa17ec30889f12fb231d446c88bd086e01240238e9693cb1cac2619083216210242f3841b306527764ee95452c9e27924eec9dd29fe5eac46d882d1d2a464475d49dd9fbe)))) (q (q (ReplayFast.packedGroup 6 0x5eac12c9a2b3422236446b81a3034e22f48b888c722ee58741178910889b0b4c8968313203d0b4e72c8e1d1c1a126c2ea968711b620b446b88c711b222f49688423307253fc6e885d500c259d4b0784f50246624c1638de9089a2872017c4e500064bdc017853705a627f48a68e6f00ca54fc9ac8f952132562c0bd97ab2fba3c424fec4c30c5a53c2169c5d50936130c31382d32c8e13d4a9888d911b64b44416983f0c9227f40329359200e557ca158eb093fb130c030942b1bc2206eaaf80c08c93126ca9888db105a39cc7cc806128564eecd088f150332558c8a54537805e44a4261912b05a7189c0268299284a0304aaf8739291e5b04131881b245e48b4d3c82d2805f130c3248a250a6e03bc0f894251506687c72094ff005d14de29b89fd145a43a4d0f8e42945b126c21194ff2f56235c8b888c71c3601fc032953f277668448bb95d51f22066478686f9294a5582512c649144a14dc7329a1f2275289689e9a1f1ccd287e8778e7129fe54fc789817b1f2d27f651a8e728a6f130c29b48d3949a3aca324c58d03e2130c03086492f56042c46d882d2856234c29b89fc91a728947214649a252130c895853791a60302001c4e50a6e35fc81f86490006126c21180612f56236446d92d1105a50ac8239839143e4cf480699691e65287e058908526e642cc4d6818732d23a0a001c6c50baa108c26180612f56236446d92d1105a50ac50f86ad14ae408499e95d70006554cb558123048a3a8cc1a9008943f5eac46d882d11ae231c46c88bd0d8a17540f8902712ff130c4bf82ac8c93287c81f84c30c920184bd588db105a50ac8228627164a13d4a128a4b02a65d247564a1fa07e29bc2ea81f10936108c26180612f56236446d882d285629fc50f8a83145a17ec8118a8b807a5fba516d425145a3abc0bd8f389507042c8734a7f94ae409250fc49b2f56018446d882d2856236496885d503e2108c26194250c42054c5168a7f25ae1ef4bb386ab0bc6685c2378a1e94ff042c7b2817b1db929be05897ab11ae231cbc081f1098629fc53790ef115300f424d96ab045a22a2537c0612f56236c416942b0c4229bc7814a7f855a43c2537d7ab11b2175424d8423284a28b4526c17b1f0d281e46c88d7140e236a525d4250532189c59292c5348e1414a3e4a07917a276e463882d13fd14de2728d7f0a6e276c058849b0846130c49e998511b24b449398a0714961754a7885fb14ce29347898ecf307265a47424a4db6665d945264a678f9e6c9c50e4a4d8936108c86198391ead292e2619143211e3c1c3569b3326a642f42fd827b2ec1281e05886c532ae281c87049db93b6189c59284f500c240fc2ea97ab11b2236c968882d307e21dca15900d32d26ccc73f49db8162276ccc28a078d8a655c24d8423140e3b8c75a983926e639e4cb48ec6940f1b14cab849b08466cccbb28a0730723d3c9b98f3e940f41bc9b990a693b71b14cab901e8a6f276c29b84c320461926a9390568a6f176403084bf010a126c29b8627164a13d4324912b2a62236446d92d1105a60fca158f85036e3c02324c49b098650940a9903f2a62547c46b87bd118e5d9cae086bd0a36179c338453780c2163424d84c3149643c487182872a6241b446c88d711b62384ac692d1118e20b443486492b8250ac7709b332eca3e3485b8f6925de281cc1f819b033e14da525c62100c212fc042849b0846133446c88db105a50ac80f8a2d1ec206dc7514a2da5a250940a9881d0a761aac2b487bd2ecd276e2c681f1021525260938d4889271ae43958949092627024bfc2d513fd17fe04289b68927124c47389da89cb35fc228c4510bfe139453788f69283049c0b5830d1f0224360c18a7e91ef23dc2728fa5145a293401d897f121a396c71185cf1282292a4bfc061225e299c4bf490d89822934541976f11b620b448680b1147d2a0e0589084945b38ec0588a8a9157020c455497f898650ac23a91ef1dfd24364c1804f01060624284936323a6273c3099355266e4ffa272c8f712fe28b4541901d14ba013c4a5808313561b0425e89b70a8a130c272890d2c36260c2e287e326012a2e526906495073f8c7e58a5d1282661474a497f943625fa53ac0b11c7525fe47b8fa5010612f4526908720ca260cd0c897f330a3aea4bfc501009e15140c4956734d2033cc3c987491ef23dc4bf8a6f80ca6844820497f945a25fc7d24a2d810626dc82248f794de23dc7f191e5145923de26188f723ca286c53a4a77897a151404189ab0d8206247bb956894eb2a0c71148f791ee130c5418e0094df29bc53a85590dee29dc48c85cf225d2a0e44b82ac94ef1bdc2ac89190b9e396c44b913094eb020c4db99571cbd29be7f18fe5112e3802533c82d30c9214e429830293cf3ad479f885f20d1254e2e784cb25ea614a43ecfad136e3ea2085c03d02165aaa3a5c29313cd17fe2288a670bfe411c43e874b12a521f68238a6f0bfe130c526998514e221f46ed82871d7529c671d828720c929be82385ff12a766147e58e9510fb559c9b1827110f917fe2ff99411f490c4e4b79941007a0c4a2ffca6f1fce18244a985fe94df1b14cab8e6094db18eccae8a60949b00eccf84115808e0194a158127105620a408a9645117a2934af94a6790324112478c04712de23c24eec06512a650acafa8829149a) (q (ReplayFast.packedGroup 6 0x41404e89ff12fe126c261844b102e297414585d52a626844a9f88d911ae4b4493988c72c3a146c4f293532f126ccc0bd864913af0bc48064649810619247c8853726de15344eb49e5aa7e562c0bd8f2c902f041403289ff12fe035c24d84c30896297451485d52a6268449dd953f11b2066451392d124e628ac9a982f1201a0a3c0c39a9a8d93236c4169438820b019404e89ff12fe126c261844b11a6563c082942502f60304a989a112a7e235c364889d034d1b2635c872f287a503425e8f64820b0194ac7809d0096035c04184c308960414d89817b342254fc51486c913ca3c94d9a9352820b0414ba38fb6820b0194ac7804b0986112c16a893d2b26041446f88d7054e18f44819171102e026c13897471f3e4d4c50cc2570dce281e23a9aee902f593c03280d702f61754d08995f102d234e044844b0005205e4698f371e561ae425e87290fda205a501d8ab29ed27fe044844b31da000a4edc0890896276c00149fd80966c7a4edc49b1a9654c24bfc089089619ac0014877a4e64e4c9c68a8e8a6f12f429b484d8a9e125a08ac1150c4e4d8c189d9851d5108e625f9980822b01342ac84c3109a0a2c05895672db208e443b897f089a0c4c08a8eb292ff02c41459567330a374243bc87712fe3b84a548f6892ff07c45274905b12a3c0243bca591c85213626186af0d63030426182ad20391abe2ec86c50ab207c451c901c8d1f0b5c63d4259ad4265b42a881b528c900be200950080071394001802f04b2130c270c09d017509662728003005e361412c97ab09ca000c01782590d621abc46b88c711b24b442ea868f09c218f4bc044e184c61ccc31386a109c22c9450c900c8d5f236c41688d7118e236445e85d50dee07c424d884d1a7a0184a1589ff2f0634d49b986af024634ecc138d36909b236c41688d7118e23640f886c5117a175437b897f1af51ac62728003005e34fc2728003005e1a3c4268db88d1f1394001802f2a89096627280031b6600be81f86b100ca696c0178f392f5654d4d0888db03324144416855128565584757402f84b20a2c358903f009a020c24d873304c600bc313955f2c8e6afc20f868f0fa254c418484e911ae1c74482402f84b21ccc16a903f005e1ac40329a5b03e2562c4fe8877145e280c0bd89db33f23a8a4edc5d50dee53fcbd58ead11ae236cae689da94070194d2d8f3293fb65a4d998f2d29fe39da43bc73314064022358d03f005e096435880b11c320a2cbc481530162175424d86272abe591c27a9531252e547c46c883300c250ac3e792d11ba660fcd8e8dcc8d6302c40f886f705aa17547068a072f55096681f802f04b2126ca9888db105a1ac424d900500c250ac9b98eaf3666404a358c49b2a62236c41688d925a21754313964709ea60fc43b86b10d8e65a4750806128551b1ecc28e768d636ccc80646af893654c446b88c711b222f442e92d10baa108c0ad853b103a60fc51b85690d5e1ac4363843700020014227967b0336460a12cc259005d27be2619a8092230ab46e842598d8a130cd40901c81df0194d08849b0992235c8b8904932be5374d058f34805f126c0178259122203bc262913481df244401782590baa027426189ef21da53fc0779a2b2a7e3c440cc95631f2927be488802f04b25094032953f34223ce44de817b1e1653fc8734911805e096424d89110c4e54c446b917122ee0a9c52e828b0e66098cd5f868f0611244601782592cfe019424d9531277654fc46b819922e2231c8bb95d5054e18f479d89111d6253fc8124911aac26cccc0f848709224984394425984b245040329a11227626f47c58875833a54e229bc54f0d82125a262c6b9284a18b49e589ef2ecd00be0178e192cfe397a017c02f0baa126c29b8875226a2704a1293cb0a66054c27a84c490eb1304313964709ea175424d953111b24b44c1f88db105a4ba4b3f8061285621d485b89ad030e06047434875ac8e13d42ea808302e6159c29984970d8228447804537805e14dc26184710162126ca9888d925a2175437b81f105a61ae44e08299284a14cc0a985690f7a5d9c37888752c9e236c41688d7118e0184bc0942b11523b7a43ac5d51382130cb1d89e31986178c40dc01d168d14deb3f80b105a7130c15690da805f00bc733967f1cc900be01784c304b221d48a04259acfe44aa017c02f32ae438a017c1f12cfe293c870400389ca000c01792f704b20b4c29b806522521754d2d881b2d0e236496892731e7265a41789012913f6614760481b89363e5ccb490c326e6426cac5817b33f23c4a29bc49b084639c473298390baa54c46fa88d932d24b449398e3305e3299ccd6887685a73864032904b34b60b4c2ea968711ae45c4a6e819900fe2364178853311b620b40329a5b0a6e5584189942b1dbd14de44f8f6685a7175403290ef143e3e5ca7f9a2b34223c4c0cc92bf2291096624d84c304b2189c59284f505a614dca9888d925a20304ac58153299d14de032807f225a5654ad188d911ae0abc17891710a66657ca6e81990a6e66147554537aabe55847a242d38c4e2c9427a849b098639642ea953111b24b4443b983f103603048069b1d330a373212cc2d304b20c4c80e444db30a3a8a12cc2d3089a0194d2d81a780ca069c7b597ab2a6a684446d819921d620b42a8942b2ac23b8a0d3c5d500ca) (ReplayFast.packedGroup 6 0xb4e15d88750112126c22588d30006175426386cb14ba23cc6a5804d05a614643ce942501de3ad41f48ec691a70aec3ce86c501de27bc7514645b1163a8a15dc9d710ea022422582bb00061b2c3ce849b0896175426388d7118e02c407786451bc250f45b3464581de126c22585d5098e235c46391710cd6130cbe9806501425874b5f81990a36549ccb480831e2a3c342a88537097a170ca78926126de131606981508577275c43a88d30d9665a43ce849b01de130c5319591057642dc2628ed28577126ca9888e110d2235c46388df111603bcac8966f2b82191415d8ec3098a3b1215dc1730baa4bbc2048257021e078c09482ba93af24f446c92d124e6275c43a86cb32d21e740778ea092ff14d42e396bb2d3525f66ff93d31b9d25be6a58e9090eb21d44694911b63a403243ac0ef330a247a363c1270072255220cd29525d2189cd9e8448820b1b1c0828875330a02c420c489f822a227a478c6052fdd1abe75a8e8d00925ecc3028ec52fde26dc75f4105820a3ffa228c03d16b50416cc280ef1cfe1abc24d81050992237c445897f08a223c4b6d80ef11023a82478c0ef123d114622580ef01121394b6d8ea10936254c225808909ca013c07780831d5e3ab408a862708a11abe24d81050992235c8b899850d5e1b1a440c25730cd1abe36282d501de130ccaf89111d4510660778dd0820b25fc077810508325b6cd6290b708121abca3d9ac51d611abe4bf96db216e01844408127285605ac41792d303c6173c89a804f0106112c08a862722621146983844888330414027844b12fe03bc044845111e21abc85b950904e251ec20c8e9a8d5f51ec3578e9a91e3130c225897f020a022422882d5009e03bccce80c112d651ec4788e8f32c63b4a478ce950d5f09cc20c4105820a63b4077947b1d4504164bf81052db607c42ac80ef0d5e42dc4be896f1d0e3da46fb88f113ba28e24bec1050d5e0b54169496f92de253c70d496f81de25bc6f046af8d5e25fa082c061089625fc07780890936114433589e512fa04124f2c4c305aa112c044845104ae19ac13584710896022422882d501de27a40c68b1502aa27924f4c9e3143d04160828e7893cb3a2cc2b8ea292df03bc758896f2cfe3aba4b7c96f1d6525fe81f86cb8d961b1e07786c68d9703bc36580b12a7e1e746e8491faa5e3a2a440c0ef1e011b2e3658ffe8f3b00e42ea89ec8d97234ca3d86ca8ed31e0cb2346cb81de3aa2364c065123d041673a9a071d0903be07781890112112c082958b09ca54bc7d246b788960224272952f1f3504167ff80ef2ace09c40c480890986112c49e88df11b6222c41686b709fe041426182d50d611ade22582d509861394335825704d601e417381d308ea2c5220cd18f083220c231fc5cd14790416077863f020a06240259b1311563fe2082c63f020a03bc0c4804b284a6674ab382710112112c27299ff0d6e50e40c4942511563e7a35bc831111659f4806463f81de0624a128089089663b427244dfa84a3e92082c0ef0312509422580890cd61142077c105016204144bf89ff01de234c70a8a7501622274364849b2a62236c41688d924e64b44365958b02a605ec806849b2a62236446b88c724e64b442ea842313ae37dcac895c12f0214ec40e983f0c7e15a43ce876909be1ada365c6cb1101227614781872f112206a1c8e088d93126c225953111b620b4261889d01620496a1c8df8820b041480081050d926ccc807897f024a130c225810511a61b2444e904d127a09ec12b88808d9304144f288d2824b27fc80f810581de27fc4bf849b0986112c46981050d926ccc44e812520be54c446c92d124e6401c4ebc5d505e104964bf810513fe03bc46986c90896130c44e9b33024a24f446c927325a21b2e2ea89d6824b6ccc85b893d11c221a42ea8173081204940f146c99ff21b2449e88db105a2364968849b0baa23cc16993732012095cc49807909ea048cc1f98271e591b26b27942520120fa62ea8153127a2384434840903c624f447088690baa0496b53810911ae231c46f888b04ae5644bc081291449041646980ef13fe25fc082812507d110664458418824b126c261844b26a617ec09295310d923e6a092c49b084624f446c92d10baa27a4138978902a605ec0c389fd024a4dcc78d853b0d962072092c93d11c221a446d882d11be208c4458257216e01e4c53867502520494512c645057527f613b8273216d27a649e88df1116126c20c9aaf1fc91066127981c87d30fa4a978fb087d3130c225847104d6095c20c410591a603bc4ff897f020a593c04184c308964d4c4fe815302f60fa47cd849b0d9254c21f4c49b2a62238443488db105a235c46388df1116236442e89e904ae5644a20978100f200143228129024a0aec7e38f1b366a51cc85942bb8baa1024b5382e507d20aea4fec49b089654c446d882d11ae231c26193530c2e012c04d89fd0dc21b9c512806123525644bc08fbd0c7a13044e0872316d61ecc52880a9296a13c4d444a258986112c9a9804b01361b9c138849b2a62236c41688df111609ac12b8079163a074c1734105ac9e126ca9888db105a130c225826b08e20414a1c8fbf0812095c50fc41b17e10416a1c8fb081df04140774a1d91165b3a4f2d52f1f4d205e01d819d04a630f2324c533092d041603288d32b1e))) (q (ReplayFast.packedGroup 6 0x175c66a49ff88220b8ca4081de93fb000c81a49e5af7227924f7cc4f05ba33a4cdd8cea93db40e481b901b29a23a9a4f4c557323213c401949e5b482155c3a9863693bb1fcc2f049db819e03342ab49d7b482125a4e9c087019a00ca4cad9eb0e4525be14c80a2927b1bb444ac9af112a1f9242bcdff2996373a023d3d3118246cc42b88bb22de13f402394d11a56395c4de8dee926f181412994f4923f346c26b8d0a9233021ca5b849691ef67fc82f48ef80a203fc6b18a0291a7591c376877d0d95233ec8c88bf806613c406a48a9937a1ff40d9973f0042052244fcffd04e63e8a426d9ff2102094c7da481b90362702357c03d29d210da27fc3312426291a189ceb92996418a082d4cb1ded028e316919c80070c4c05180030986112c27f810485770a14807410585760412312c9cf2711126e35c829736cd1136ab293fe86830a5c9dc40dd810e037208ad2952a4e1134146901481bb033402a82890636213435a861b2b59028e80e8105000607c424d80dd2d060454051810501ba03241a081151c450376357855901b9028e31280a318ca23ba085c8e3062103760308105008601f400181f10936108c26495bf2f625634c7688d701ba1db445485e9118e042c45f9640847708ec3344875807e090240cc16f1031213698295652fa120660b48ed28f3b4f2c2868505282618b44e946cb935e1f92357c6af20391ade13c90088d6309e480b46af820a24dc81f46478a165252069c54b00aa0a240c298ff0fd6053430d802d01a60dbcb8746458a126cdc615460b8a124cdca8d94068abf14244e79b588ab71fcc9fb44e58b8e640a226c5012795106600c961e870f1af4426434b89da14a2001c003020907d6138958080073e940fa8002865317ec2b041f584a64e8a086c0412ddd03be200973e8007041407782d50006032408681f52ba6293a0fac49b106a20e4463882d23c659bc99d97832ce6158411683490bd21db4ab5410d81de000c083804300fa126c2618423126e0a1c0309989119e55cc48c9529089e20dc45e85cf2ce615849d7860b03ea043441440039f4a000c15dd845207d069e02290b68007410c1c382bb050609c400181a70652551c82243298696436a0d3c0ef05760a0c0018329098628140d3434b89263832194c329092638ecaa595291bb50ca616a84c30652552ca948a42865329c486e42bb8082544a0d3ce5f06523982092c27f1c1503be7ff8105024a000c07781a7126e6a4a0d3d989024903be0d3812505763f8c07789950fbe6624bd8827104f217ec9dc8fc681df126c02180ef1f590aee24d812500865bba0d3c49b024a010c077807d09925fe41a597b12b7e09d415d876d0936108c0d342bb91ae231c24d80432b7e5ec43b6807d08460374ac697f10216191c45f41a789ee157c2ad86b32a6d049600181a71b1e069c092908b034e3edc15d81a70082126cc4384c711b20fa641b955721050aee0d38fb70576069c84383292112010430f954b083209c413f905f07d2054c12044198082023441c882d147d0fa6c8495432fd10aee0d39064855b033407f41a7820a4fe47d241259ffe049480e93f91fc6126c01b81151fca551c13897f8824b112c2724115893600dc0774105800635fa077c27d2ff1000e001811501de013414596d9020903be08a844b0112139405880ef127a236c4168125312a247a08ac1a7022a000c082818301de020c044844b05760ab4a1284e50d5e63b4a59906e8577069c08a8003020a060c07780890986112c02782ad0d8a5094cce881920be19ac0968475057605ac0938a8485773b14cb18e8c855b112c00181050306069c08a84c3055a0aecb6d905f02d60fa4335874308ea2d921f4c44b034e045400180ef113d0aee08a86b6855b112c0d38115000603bc76286b72b22227a0d3c11514ba000c082854b05760ab408a8a5d000604142a581a70577270471141a78006130c06081a70106013c261844b098210644ae4115822a000c082818309860aeca1286b0857704541f480890986112c272866b04d61d1c261844b0cd611c494f42118306152cc9685870dc6122ca69411587d2000c08281830986112cbc482bb284a045433594f10e86084423a929e822b000c082818305765094225978904e20fa424d84c3022a53c42fd90570992236493998ea8577000c08281832f120224261844b09ca0aec1f4844b0112000c272866b09860414a7881832f1209c43a18257140d0fa6001810503061914a12844d055b130c47982ad07d119162268a5d000603bc24d844b11ee24f4a97998512dd113652e8003020a11342a589c11c251136001810503065e24138854b0106126c26180c1307a130424b81a72db64a5432286cb0899106620c84748d97125c35f85c5367a1612322d2950a96020c26084970d7e1aac02784c911b249ccd9e9298889b42dc20484c1099a237c44582e3054e457c0d989a901a64bc20d3c003020a152c04184c30306030426084970d7e5e2452e844b11ee0a7c33594f1271e069a169c57b2b110aee138866b143253c20d3d49d2efd000e81f82bb0112112c169844d00061b2c4ed80ef034e1e7432241a78936175426388d7118e45c409a80ef2fa65afc0d3879d1dc226f476e444d85760224225844d000519160588dd4889b03bc24d83e930ba19121f4c0ef0899) (q (ReplayFast.packedGroup 6 0x56a48a997fa82c73eec13c90b2824b00dc95b97f9107a12744458fbb05d629fa013c4b90d721cbcd7381630f7609c4da093bf0fb21f4cca381250c2e52d415f93370a02009c00b9a9509e6115452396fa8f77324c01b92b7106a20dc8b888d90f760494c7486c88f77058c649872f17da37fc78e96ff2c320a9c6808fce82c7324cd73872f17da12e435c84310f7609c4da093bf0fb217ec31b8561285a17b445d872322e20a9cb7f8de502c637f23ddcc930e5e4adc63d8839106e478c46c85610bf633f4364d76f1c0917fe0d4816f140d0fae20585cd25690afe25c86b928464f8c3149336824b6b9c39786b9136e151467e8d01004e007c31486172dda33bc3e987ba821b0434528810d18de049424980bd0caa12e4d24872b0d72291c4d8801f00524d1c15382bf1b06127469f805b2c1645c446b9744824b0fac092810d00763614129976f11b620b45f543eb98de324c0614125824a043463780bd0e5e36141298d390942016c01d95ed105245c48c482a71a02360a092c10d18de02144db8db4821b31bc092810d09260fac4fe86b90cd61cac2ff849d00761b24438954704e2329a438ce37194a4182364c49d35ce173436492828bff127401d810728363fdc65343eb93fa31bc092810d07d617fa364c27104fe551c84f45ff8e561ae487d89b7002e00a480c95890c3e1f643e9844913f655021f5c4930e5619ac01d86b9020e299a086c12518de27f41f5849d0d9217fc45a89c110e20434ba38e20916b32dc086827114de41843ef97848bff127401d85fe8d93127401d8a750d925bbc83b46c9893a17fed738a59194d0fae0928c6f07d617fc36480bc90e341dc6528e4c8d9327f404289c1116a26dc29985490a8e3dbc83a910b219252d4a1091bf27e64d4c41a82a700b23ba48b7939522bd17fe1f58125007631bc4fe9ae714b24adc41c882d0bfe287412995ed1c1d17fe04289b70d9243221f5c12518de27f41f580bd010a21c44db82ea87d76b9c52c92b71072478cbd4910b0bfe041a092cc6f024a0fac05e4ca580b64fca533d41b1fee4adc41c91e314cd0fae637812507d612744e08ca5021a32dc1388ff70fbe5e147fc4cb780765fe2652c49d00761ae465282711fee32dcc844ca5893a173494243eb98de27042a38549010a26dc24981250d720bac43883eb04e209d47fb9069296a64221f5c3eb256d21c604289b710e25074801487180764254a1082752ee64fcc41e925b02460034445887109ea07fc18580df1e16585c53fc2e7081642ca092dae7192629fc6528125268e67cc1539947256e20d48b896ff1c190496d738d032e8e127401d81252ff1340e24e803b1f56329e2e69282994b324c3978ca5136e007c01482bf19fa17ec65289b7003e00a415f9ae7194e094c68197470249340e9f793f09a0333f44db801f004e151425c86b92a021c8c3f9865b19de1f64314878108ee160c2d292f899fb26dc014801f004e1ae437687d90fa667f4677c5450eb6148c97c84f30a0211da15fc4b90e5e4d1c32a82c334920da423187f322a20afc291923b0d4227ec9564ca79f564adc41b88d92bee3972652ca7f35ce42ccdb28839105a00ec65282532bda385a652db65106a45c465296ff054e4d1c8284ca59c7e67cc7354a7fb5ce041c53f82530c0a0494a7a4c9389721ae43978bed010a366c16295970b66270432d92a72a02151c4d993e3080218a4648c1c1023e6b7a646c8d9106e58ca637cc6f1f4931ee01b98e88b671cbc25c85b298f3565c0834a75893a29d2637cc6f207d16ce16289c1254e16cca804c778b6a6b7a63ac5b508c531be6bf80412aae319641b88d9251d165e28d8596981b174c51e41ad835a004a5f5d5ed1a71248e3e5897e913727f487d4251a4fe1332123c89b2bdd07ce02d81f8835f016c5df41ad8356171ca9d4013884200ec02d807f0b8e5a6ca9d88d911b6248c0d681af117a20b4b3a84372bda13dc128824703e6004a5dfc89b235128764fe90fc92a7056c0ce84ab0b962194c2948c3977e230c7028de51bfa12744a948c3809218149d8824f2fde230c50e90b2977f37eca828e2690cb2194431885d22e247625c3d53f2e864a1c78c4b7593ca1bcc4d789e896cf00a4c8c4b65865e503a5a4d7ad27612d1e958967c96873e8480582731ff52c8e20d89e3012e2d4a52ccfa114b235f255fcdd51c7e0e9c71649e993d2155c2769880951f13f45a44a839d1a09e47474a7f894229d602186052f3d29c61398d7694df3fdc7d982791f81299e21b85fb2eed298e14e86f494bb27f4814416582ca3cba52cc27f2015295e4fe90f294a327f46be4a4b8d72501cd9a8a4a949f12742508e4a89cb236496884e4949b5ee427f87fd16d5292e2a684492cba1bb2521c2972f8528fe4d7921a947317ec9a44a378a760594aed4a358dea55bca9248b58a9627021d3c17708161f2c96b88b5074d28be2a68a2e940f1744c0946c98e5e0b1426095011382021435c8a070dda10a42ba8401089200548af40058d92493c00293cc945f14dc91d93b8945b0c9c3c287d90b1128ae14d96e69453121cd6a8724944b4fd424947c18bae1f042b44a1f824214ba4f8c53713e1286620885d703bd281e39784c1058a1ae46cd8085366a246427f9213066a0cb41f046cb8d724ea436586f2940b172cb534a038822) (ReplayFast.packedGroup 6 0x4c00e88b5284601ac1c8826b0d72284432d95a90b5e167c38f86e90836677c04b88ad16461854cff98868dcf009c070804f00d6004c0419423074e23044679b010dce064cbc448cf804e020ca11801300d6013c1d384b9135e1ecc3a788b507221ae4db48725119e0b2419784150f2a47aa460c0270106508c009806b01c2013c1d384b9135e1ecc45a839104d6177cbec841b33be22b423c8c17182a20445f948adb4ee1eee1299ab6874f12e44f440e181c2009c0419423002601ac1c883a70c7f5f1438792a70b626b7a30ac41b13c62c4a1d3c8b5004e106c0419423002601ac1c8826b09721ae44f285e313c222543798271012e23043029a77074e11e6cfd82eb124623da1d3cb1f1632204c58940e1804e020ca11801300d603841c8c4b90caa692423187b3360d03860138013116a020ca1186b901c200741ca8271072269fc49b9a76872b1bbc9159670872309ac1c899ff04a640121c8c09716390386041942309721ae44f2893c802722d406080270026013c45a80e10e5609ac04194230aa212e435c806b1232178c3658097253a2c8c1c8839533fe094c3dd43958836278c5f94391809e154c2aa85511422276cad4915316ca2e52009c0e10e56009c04194230aa222d41c88395002629fc23c83a71c7a419c86f805b0c7d004e09a803b002609c44fc861534965ab44e44615807627ec30288d30f75004e01d8a750c0a185401d8013049a5ab44498e32872b09ac2a8839513c10e9e1d39747157e387a1d3d0a520d63b7c1d390e688f327e41389023203e5d1c70f88931c590e562a8813500760e544fc847934965ab473295051cc511e601d89fb0bf61814be580130f7a22b427e84792be127ee2e9992093f3012c0bd809a872b09ac01d82710dd229d430283950c2b692c4fd43958076004c1268b1f2d5a1f2c7194391916a0384395826b004e020ca1185550aa200ec35c89e10722054c2b186150bc6106c135803b14ce1ba490d89f934962874528860517ea30441ca991a93f3174cc90860513f1299e3798271118218144fc8a1da17a05ac783456380d612e42b18a1c93c3178c20d8a7f1efa41745f9439180760e4430ac5fb08671764c904391804e020ca11855101c2178c45a841b0e5609ac2aa803b0a6612e421983912f961ef490d93a513c21854d258a5114ce18145fa8be318220e3cc8d4a67a17a09cc8474a518bc631845e1991b061a2e4a30ac5d312fe6484ae486051e150e46035826b0aa214cc1388097118218141c885638aa615542a889db0096507cd4491870c2910ce0138083284603843958a1c87232944d25913b0b9a2c62070c027116a115435c80832846154c2aa8551026a10cc07085fb247609ac1c88a670ef61e04378827114ea29fc80f84771816158c5ff4a678722009c041942301c222d49f385ed0106508c2a884b90d72154c4ca8927866a14acc404391916a009c04194230aaa1ae42a980e1247609ac2fd845508661544533877b0f061e04378892704e2230453f9a9f0721299e0138083284615542a980e12476115450edb0b27cd0e46851816b1db5038601388b508aa10cc25c86b90106508c2a881350dda55bc138839114ce4f9c3be877f13c267a41358a1d14fe303c5f280e11d8e3b6c4498eb4943b00ec53a86050f76093446989fbad5a3992469c8ad02ee4f4cafa8e32915b377c1238f0a87231ae401386ed0106508c2a888b5097228743be877f13c229bc2f1841b04d622b41298bf718262f941c8991a915b106c3dd824d13f222b485e47bba11e417c0bb8ec088ab12e435c80831232234a219c4b90d72009c04194230aa615542a88135116a14cc22a86ef2ce217ec91d877b0f7a4f9c2f68723054e6c2c3dd843314ea6bd44e4ce3104e6389222ac0270106508c2a88135116a09c44fd89c90bf611549948a75012e2c7453fd9ff04a641aa53ad4f504a653d4cff801333f527264fd802709721ae404194230aa222d43768a6727ce1dfccf4826b012e2722009ce2900264252533c4b90cb617e40f6899493f7009c04194230aa222d425c809713f61bac50e877f14ce29be9a3865505924c64d244a6784d62722528c5d32b922c64cff8ec0943b15543f249fb804e020ca11809704e21ae445a86ed08aa4ca44fd9a4b163927ee2a885fb118200ec4fd969b11b221b481182532eb22efa4fdc2eb1639230601d94f52fde0baa45ac02710e3020c25c86b90e5e0a4ca119671135e48ac37747bb8d7224642a993e7247617b439182a70f76128402d918910862114968882d2352439c4b090e08f7738f44bf8e3e886700ec21b88c123661ef4219896109ea13f44f08f0b16b637722d9c72f09720b142d992a72a02124e200959e88ab187430882bfa7ce508a0b1cbed1ee9049660b88071831009e0139034821b1f2c113840d033265d41d1402793fa04347e9810d1ad631bc0138493021a02f4cf9866b18f23e7a013c10d18de009c09280bd006e2fb404289c1136e15242a3845504e2058c3ef97851f3d058e6b48163296a173424e93632f8e0574541412598de043401380bd006e1ae4042806b138226dc2a3812508aa09c4c8485fb057e5e7a22ac0372ff20afe24e8fa8824b26dc01b8bed09721ae4092827102c61274bb785cd2f3e56fc46c97c70bf613d4647815302ba4c9c541865b0bf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dc07041ad835a009c09281af018106b609280270106508c0d7854d0a6e12e400981ad072a0e9e041804f296a1b2a1cac013024a009c35c80830a6e508c0d781ad0c7e0e520d6cfa704e23e6ccff85d50b8d049601380832846230409241778106508c03588a9072104960098fa702ee06b409280c1004e5e240a98083284614cc0099b410f7a17542b491b311ba5d0c3644125804e05dc0d6978902a6020c25c804f0d96508c35c806b0162246413585d5074e1ecc4d785df083611e409241ad804e0a4c13897d9035a67fc2e3c9e3256906b6013829300263e6a0bbc0131f4e009c43880c102ee004c0d68f9f007a213c2e38fe0909f5f3c27e8e8a835b01ac0138083284612e435c804b0ac62dd20bbc027002621c413881771f8a3ee4cfd83eb1fd105de0d68027002621c47f18083284614cc4278857007a22542e3969b02ee2364d7f88bd12f922567dd9aff1c09215e7488fb11bfe00e4d7f4177a0be05dc746484f835a009c138801310e23f8c2ea9b2110ae230c01e9aff170d06b60138271002621c40d6884e82ef05dcae4484f8baa215c42c8e8d109e67fc95a48579f623efccff8b46835b009c4388083284612e42b1889512ca025cb1185e30ba6278c1358bf3195e2d4c66c838d11ed0586d178856802705840138013053606b427284bd13fa1ae4491902b0baa020c24b854d251e2364968946b0f69248e49191051126431a491d64f12464a3c46c88db117a20b4bd491fb024e3b52491ceeb10b2432a47fc6b9010612f424b829b0e5e6d043ed89f30cb669acad44161802606b4123802705360584272c6b9010612f45178496848f009c35c8083097a125c2a685370536593c02793a9296a5762101c6b9010612f424b854d28d64efa0b0c161225223fc80f803b16b639620b0c03b004e1ae404181ad097a125c29989bd00260a6cb27824711fe139412996ad1246387c6ea8deb0ba628f49478161001a236446d92d110da20b42b3856923f61ef406f97cb0bf6080a491c03b0c0a27ea272c4e520d6390402d8c0c89cb216401d8ddf09ca3b0247fc027002606b435c8083097a125c2a68537053601acbe2865b0eb61f6c378870f254e16c411e424780761ae404184bd092e15342998537137a0a6c39780b136821f6c3ad865b0e3e16bcad4801500b26c4c0a98247235220b446d928e848f175447f8e412a7e3d9a0d6c02700260a6c4fe803b035a091c881849d0b9a248c88295472772431c2fd96f69247593c773976f11b620b409391fa848f06b40138013053627f41239547277217ec8168bad20310e16093805b2971091e0d680270026593c4fe8247009e14641c248d3a2163dc442f8eea870b40b4752885f1e5d091e0d6803b004e004c4fe8471048e09ac1c2824d0bc6174c60042478536593c05893bf0bf6234c5458e37035254d20d6c0270026593c041942302ce230413581ad0bc64a740968247349627dc54f4913824e3c12123c04f0a32020ca1188c10a660a6cb2786b9048e09342e9978902a600ec0968a9f1226133446c88db25a22174436882d0f6a159c8d485fb001a002c10180df1dfa51cc73f4913a25e3e0c42f8efe848f013c28c8083284623040b385330536593c35c85d32f12054c01d824704a64a3c46c88db25a221b441687b50ace47ec8d485fb001a080c06f8eba848f4254760885f1e9106b601380130106508c46081672c9e06b4d2589131efa3b6c12384cc9227244c24e9a070992091c7834913a276224e2ec9a04835b009c0098083284623042f185d302ce020ca11964f0d7209ac0d68a7f1126244c4f281811d4605b458c491385362f343798c1103fa2f84b95841117e5224e75a8763ad32091e0939630835b174c01d9a050ba6593cbe784fd1d5d059e041942309720a6c35c872f13aa4efcda099e70fb6195432d863727ce1d6c02784e9074e115cbd24013802627f48158027035a06bc35c8083097a125c29989bd00761d8c00989fd1686402c123816709cb0934b5641679e82059c4ba42479c42093444941af8d72020c25e84970a6e1cbc1498394835b1d8c00989fd122606bc815872b004e27f435c81ad0c3e5624b2387bd09ea40b4272969a835b27f4707902d048e06b483041af835e40aa489c9fd00261d8c0138293277e17ec49191031c9224dc88289131516431a49bc03b04a630ca491c02705266d043de89fd00261d8c8548937149e05cc2ea8923127b392ca9e8f6e926f009c1499b410f7a27f40098763215227e40d78913149e05cc2ea88d312472d3c96b48d39dd2216486441af9c1e40bc0d7902c8ec7009c00989fd2056402c0588ffb049a2d0c4494385a0e641dc8308b4920e90dfe5e88bef012e2c741c2837f071a2f945fb8c21069e1d8a070c083284612e435c93470e560382467c0832846230625c86b90e561954cf348ada4c25c5c1b948a98106508c2a9855509724d1c395865524760b24ab79a4906e6025c454456382f6158a373c06f132904960928bf2802722d400980c08c2b306460b8803182908f623b92f881c319541c8823d1329004e45a80270106508c009806b072209ac25c86b901c2013c3739849366a1534b2386151496144c09687850eee106c1b1865f08c60da42d784ef11c61ca232fd8490972197c38788f48c2b038401380830972013c3739b350d96) (q (ReplayFast.packedGroup 6 0xe0c6514455a15e1764859845512fe2384766886913c658da10cc08500d622fc4e040e981d20862277c8031a3d0afe04382be89ab1ba451f821c88f3310461a837b1891115626690ae886713bc01943fd8972080cc2343d996ae2c7416d8b3287270e4c59a8b3d07022cda1d3c40108510e5e02197fe872312e43869aa708c50e3625c870d18e90df666d99b91a42201c66b4313819a0582184cc97070632c2123cce30cda337a101c40107fa1c920d6c77d2415009e01380c2805f1cbc25c82c3017600bc9534163858a02ea0b0d3e7029504ee68f8d1b1016335209bcb1d317e2e02023c04718720e5c64c83831965024e1309453133500ae39782c30055011e202837d1871009e01380ba805754041fa8308804f004ca1e872f09720b1495395010802009c64880130e5e12e41629501254e50f463b402780261cbc25c82c52a024a9c2008f3d051a06d499c8261061200ac2f1959f004e004c79e84b90e5e0b149539339051a09841849501080258ac0d88d05036a1ff4a1e91d711dd009e4c5819734f5004e0098a57004e020c35c84b9008e024c39586553492291c4d84093804e011c04194230a921ae4bce80932c9e0a6c0c687df321202641bb80e181320cac1f7920907b102661eb83d5069e4822049c0470d72009c049979d1156004c857931d012602640098027008e22ac04189b701c2058a04cc027002642bc0238125109a09ac04194230a8e152435c979d115652d44b2964713c6106cd758507064e2f7a049c013004e011c09286b92f3a020c4db9423013225947d18093109a09ac23b803b1e622fa409b8e11207212ac61e4093909a09ac0498f3101c33844753813b2071024e0c480928133009c0238013215e0494426826b0132227c4f1841b178d02660b080270106508c35c80472f3a259400990af024a213413580e1004e011c35c979d00260494426826b08ee01ac04184d52d1258bc58a81ef09de02640194161808e009c0c4808328461ae4bce8965002642bc092884d04d6024c070c4770972020c35c968917d24c9c1c68c0a812711dc58a4047804e020ca11804701260a6c0d64093804e011c45a80832846024c1c8806b01c1024e04194230aa2233a023c0470182009c0b0964f0026011c426826b0126091c2f1812d253a626454f4093804e004c0b082032c9e27b403580270536593c04194230d7214dcc24854d2f8a0ddc32d91870eb61f6c37996710f06197c1eb832f01260354019420382c2009c0098519009e020ca1185512c9e27b20b3c31320f905860b080470406009c009884d04d6020ca1184b90c72059c29b854d074e278c20d80971625059e2ef81668407004c023884d04d6278c20d847717e1058602380c1004e020ca1185530aaa15440098047109a09ac0b08455334e32740b3c9e308364a745f941618aa2158c4f6404780263e8c01380b1002622d4b278167137a091c02381611ebe52a476b416180762d6c082c1052241011e0098e391caa011c6ec401393fa05847d089fd02c2004c0138433112e020c4db82030d7240b431f824d00761cac51596ad08f238ba31fce210b8f016cd0842038d721cac5158897010626dcd2e82932ace176449e8203035254ea219c9fd02c23e840b08027002627f421986b9053664242fd9509009e00d42ec9921203110ce4fe8161004e004c2e384330181171e4fe8027002605842e3849d0c7e681c4b590188c7f27f40b0902e8b8f009c0098161010626dc44d4433810626dc0589a5d0526559c2ec803b11a6094c49e8c330407375c42f8dec82c3009c0418013136e508c460802700261ae4bce8083136e0584101964f05365424c848035009e17ec219849d2f3e3c7442f8e90886710cc7e7420382c2009c00986c50406127435c979d024a3e6c26488e110d23e7478b85cd30a5080e041887c82c3009c00981610d720a6cc8485fb2a12013cb27979d010626dc101889320423cb442f8ea28407080c272cedf21ce217c7b3420380765e7c24e905082c305840138013024a03020b0c0270106508c35c80132f3a01ac092826b0a8e15244db8203009e52d422485e535d6141c2ba975f0836026c99b86ed04e256a44ac87bb09ca09340b044e58836417c7a490950b9a0472101c0270106004c09289b70406094c2728ff90b8e09cc80445c78bb2417495a44e584a600ec30294f52f3e12748598273200511e613983ea8407009c0418013024a26dc802824d02c209cc8094161a0a2173c2e341258106508c25c89b70d721cbc1499b41264e196ccf34013804e27f4009812502c23f542e9964f1d260a6c04186b9251e2364968885d117a4f4c7e4804f0f6a1464d9a8f1f298a3f5a0b0c027024a0a6c041942302c206b627288c082c306b40098027024a030404194230a660a6cb279b4102ce080c47f87bd137a00546b3815302c2380c74b94a91e4506b601381250162004cb2781ad33f61d8c74b41ad804e004c05881251fc6020ca11829b2c9e1ae42e984cd035a237c4de8537048e153441197c50f1618f432d99ff0cea1d6c2fd83958fb61bca0d6c027024a004c2e980b109720a6cb2786b9099a23640d699ff099a236c41680792c9e06be0938e8a835b22f49688fbb1d1a4f4c42f8fb11e3224643da412593fa004c0928fa082ef1ee41b94125804e04944de81af035a) (ReplayFast.packedGroup 6 0x5a48538ee3052213ba0e4c14d0392103c3f7849d0b9a004c26588d9106e5834138838088730a4402184cb2f8e23640a988bd045d103e0a681c9011202fc24e85cd0026103c26588d911ae238441b88d110d24a4c21c8e2d1baa05bc50381992586085221cc7ef310617fc7a78ec72916530cca4440f8fde17341edc01305220e06d649948839312742e680130392010c1c08e2b2f8e6d540b7816904e2417c2778ec48703010c24e85cd09965f1c46c815302de20dc45e960d04e24034117d7fd08726ce20e4c49d1c8a132cd0881a926fa00040b7816936aa429c77181c384e213ba0d2c5e5325905362e680130bc6165c3f78d1f0f161ffc9e498910ff248dcb8d833107b6100465d9b530eaa34746418bc10cea0e040a692a70cd2103c0d281a11a325c74117982c829b17343f78d1f08022f043d98089017e523c08281c30086072412041058eaa1d3c195814d31ce602c0668291064a04122cbc01321ba004c8278043093a561a254c4bb00d6173425487ef11be235c382892f11a218f49a884630902165a3fbc7df20191f1600190188f831e2c68f8405246e56e4da947bb8fbe132c46c88372c1a09c464747b58026411a3c5cd1f312233523c3dabb256d1dbe93d91ea86db1f2c1b6459197ee16446114765a38a47aa1c6c773071a0e421c1ccbb070632823b1cc691016312a3a5c6bb0cd11cbe09d872f102a2034697472f8276339c4048ce28e57320c16b8c128e1f0a3431693cb0a021e7a379ccc91a16202c68746f1892215242a3969f0dd91b2e6858d0f10063432364d3e702991a3e0bb8371010e125a33ac7ff0ff20cac3a787908cbf121ccf345398a721f02325c53b12a518fe2488a288c73225c512462b85161d2a20bc66b082d18662a389848a2b1d9428a402fa38a00ba1cec27f14e10d06310834084b312fc12c41bd873a06f2307da5900250da625b83688c0f021c3e245dd8ee2181a2d9c61135b9158e0289ac28aaf17b45c7451582522532277c18b3539139613c96e288f30cc43fb44618eae2f9a22bc4671a45115603f88d4836f021c0db4395891269b21c7d90124b10e3693d918b04ca08721b6c17927690c561ab887e85bb1d443aa87e4857f258c1c7823d99ee330c4058962844b2f6c3478bf284472e2c049416788325462092c7510f21004e0098a5c802f33ec67c880319ed004e0098017024a12e432a9a490f521cac35c8a470c4218640b38369044a1a8493d877328be6bec3ad41678e5612e435c865512ad049600b872b0d72004c31086ec8177160c5de970c802f02ec00b80130c3212e435c812524ca4c9a092c013002e02ec35c81252ece030a092c0130c3218ac99b94231382059a05dc017024a324c05d42198a8e145210ac1c31c7e06747b241c3835206846f54167810602fa082c7d506da0f42015c1b51331009e68d84ef1a39005e2f380170026009c14b86190d7200ac37786f30fb61f543ad84b90a4615342dd935b0b72007c1c6402b8056005c009881b018101b62a68b44808f0d5c521402f9266476c10e402b804e005c35c8013287a18644ea93bd2d3e18ac29189f1003e08f200bc5dd005e00ac00b8013004e0a5c35c804701065094026964f0182508c1e38b4b35aa5d9cad082190bf618b43b7820700da088c7be97d9020a095c074d2bb100a203c613406d8c2a01b40b38257020a434a036c06d345a095c272406db45a279a023c0c3005f005c01384b90d721cbc4ea91e72cd1005e2ee80170057004c01382970c321ae404394230aa615549f3969f0729005e0158013004e0a5c35c802f0de61f6c3ea8391002e508c2ab84ed09d24f2c23b92f9002a56b4036885b062a6c6c2304017802e00a444c821f3636567a017c02b0026009c316802f0faa1b94074969f284613b4d6f80c0805f00ac01380470026009c14b95a1005e508c315802b018211540e182dd042a081c3668218838724cc3c883d106561ee41bb40e9ae2a2822023d64f018500be00b8029175e070a015c5dd00264ef401389d52d3e00bc04194230a663114a1281532c9e186431582bf0f7a17ec14b85b3287a1e3c02384f10d7212e439799e7037e04ecacf802b1336115cb758bb8808f5f642e88046805f158c009872f277a009c4ea969f1412508c278802e812711e45b8402f8e5e004c017809301d1158e00993bd0c561e3a23ccb81102a2d5a1c8c93323a20872184c6cd0a550b76627837d356e088c4f782dd3372203c6764223844617242e9907e844742342e6907c82c7347c68e880719a903a60b1990e808f3bd488f8a8f21a1009e00982230c56009c04194230532509430c8309018201ac40d82bf032625941c886e52c76115407485e3008e648c85785d906f9115638988e926310e46009862d0106508c14c84b90d721bc44d7969f09da6b7a184c0130446009c04184b9188a26bc9154223804e020ca118013009a0a64a1284b90d725d9c9de86ef0f7a26bc26a93a50fca486cd8d91db0eba56b411192dd072207a448e933506110e3e40496b486131ae4377963b00264ef40a981f113fa1b1437b80c1032605144d092a70bc61c3c22a830908f2158c3c3838f19a50c2618488151012314464d838319690c2630789e30611183e6268c4306f630da2b1c4790ac618e42f4866d0c1e618c325463999720e0c64f4563997a))) (q (ReplayFast.packedGroup 6 0x152c0c1958b09161fac5168fdd01626cec1869ad3166d0386859816b024e004c8918f79034a076c0ce80e0834b218c8b880bf01c302c472b4099807e085414995670092004c04c854b0306562c24587eb0162553cd9d83f9234e48242ce90b335a610345ab8c4b0736325204cc5d90526559c04c90b3081a220c07085d92b2a238443481e3024e3a0ca9e80b11bb90386058830081330a4cab387df2fee5ff4b6d818d01320384cc340bf895a529a01fc049223208540248013017e0694859803f226608bc0b7816b1a9a4d242fd849f070700f4bcf422f8092004c10a80bf034a42cc01f8383226500fe20685d91b4e43ac0b795950482238401f88691dba6284c0b40bf8092004c11790b3017e41541c1816f02b2356a1c1cdb50086090205fcda721d605bc05f422f8026012410a8291045e44cc24f85d90872360a117cda721d63d94277815710ea3b7210ac04900264a742f18215052608bc868911f070627e477a816d09fa049c5b88181216610343e598428707004c89197db1ef2056c1c18ef52c9e42cc3e580b10ad2395c47c84ad35790e0e0ad897b29322282117c293045e27e41d48381095242cc2068cd5247a2ba41c18d1d0f96244a1c1cc63245e0e0c1f787af245664ba254c29318c627e4cb4818116e202c4aca88db095205b47318913006112a674c93ad1bb90ea6b4b90df1dba05b409384cb16e223840c08869335642ca117c22f2c9e012c8599b1302a602c418083a912e614ec79b43019f2654f4736422f85260c041c08a45075208bc0ad816d1d050ea67c4953d0162398a117c49f084208bc29d88591d050e0689f88591e1d0c06b4b90eb21be3d94d4580810a762924117d58111b2565210ac049207208542f1929d0092004c899849f045e42cc206878b070236f40b987cb16e234740cb8a7302e62dc43f8840d19aa000caca897311c20c04179853310d2304c6418a53044e078c115832f0672042429585211a2d0e060b797c700864082117c0491b06012494e85e3042a004c899849f045e010c1208171209108be6d390df2d3a05c476e817d16e108562f1929d0092085498d819516e108560098049253a0a4481c9133093e08541178dbd1ab6056c29d803d098e5e7c46c85fb25a236a2117c043048205c491842159b4e437c08ec171017f00dc1204049a06a004c1d48049017e0b542e6811d03431794cd2840e823b012420880bf05aa173400985e3148a29242078cd52c9e0a6c5a58c63023a5dbc46c92d1034265a40e4ccf3029a1caa0d0d8fd178206847c798251d110536d4c83f116a9047624e85cd21ca3b8c29a953102da2eaa082da530ff21ecc24b40bf80920b542e68105000602fc08e976f11b2237c41b88bd120605342cb987b0f7a35f4021960d28a209c40a986f52ce25c420a6d76f11b220dc16a8411093a1734009814d0bca1e2c2078cd50fda1f7cc9680271ac20d6c0d0841d07e62f020a6d60d0f761ac208ec04905aa041400980bf023a000cbb78597203104760428003093a17346d690cd36a212ecbb78fd111b2238441b8869252663647718f6b0a9605fcc469445092d041600985e32ede0e0446c87ef106e409c6c495d3209d0126009814d020a072410a822f0752030424e85cd0026167482f89e309520a647de804911e2047484d459d8bca6692117c0131b2e02fc24e85cd0006132c2cb8d8c842b0854058814d07b6004c1d44215839204142e68013042a0a4cd648a970526559c24e85cd0996236446b88e1117a45c4434822f0b3a1034bb682871bc51676bb68e34845f0a4c4a5818d006a08ba10ac14d002608541d4c7ef0bca0e062e687c0842b171c6a041c9829a004c10a80c10bca072210ac0130b9a053408282150fde35ec1498380823b004c1d4841b000641e425d85e513c6417c04b811d16a63d340b589b51d8912a6ab38ec5024e05ac6b743a9810628ac3ef818d053612241d484470de90f6e0098d88850f049c32b42159b5a41bc14995671dc600e409380b112aa3912082c14d0b9a004c2f1810503920a1c207821521260f6c6cb440f8836278c66a42878b9a085414341c98b9a07246c5906f0fde347c3c59ac90536278a0e4c5cd042a02c46d641058b9a04140e482158fde1f020e4c1c90b8e38aa0e1c5fb33d904162e681c30fde347c3ff93c931221fe491b971b08021eccda98c83178219d410a928d291e04141499ac887b7593c42c8ec4850f02c46dd41c98b9a072424e85cd098e236446b92d122e25db47348bbb1c690726148849d098e2a2c46b85fb22e21bd4bb687bd1cd23504ae8964f1bc5070e24e85cd1c8a36b487281a92686211c969822722f2429cb278ee2829b12742e68013029a07241ed8043050e103c1208003099605bc0b488d90b2e417c41b81c31d6d103e02184cb2f8e23640b78169106e417c76281c383865832143c043093a173400984a9050e577c12084cb087205bc0b485971d92103c7a84597897601ac3f7849d0b9a202a254c043093a10e4be3816f02ae20647ad840f94722a2a1edc1c9029a12742e6801307b641bc3f780030996418446b806b097616721edc49d0b9a004c20787ef050e132c46c88d7106e23441ed881b00d612ec25485970e09206e84f816f26c9202e46b859d89521c144688597854e18f4953859d08c5103e01b97c702de) (q (ReplayFast.packedGroup 6 0xcc067838b216e0e24499905716fe472409b438bb5c251aca33436980a600b431a96b308c60da429183371aa2143421d9411302242dc0f783890bee1fa44998497071616bc5c240e18ab235640ca8053097601ac04286f701c200cc53484630c4e61bc19885f58cc62aac2fa46278976021437b92a72b6a1c5c2fada41280d0bde02991d30a0a14aa079c0530dee03cc0a982612b8e6a1a130d4fb019a01ac3038053097618d423191d30a0a14ac19981b1137e0522079c6f700d6181c079826108ce5e34b178659230e4a24313850501ea6afcbea852b065e0ba4c61426184c2234ccb687b7333d09860358607093e03342ac97d9098e236441b93650bea01ac30386f70976127c2ac97d9098e236441b9365019a07a413098c326720b0417482f71b7218b451a42618c0e18d423180cd065e0cac18c82610a5651b43ab85532aba23a22fac6f70976127c2ac97d9098e2364968806b010a0c4c6c3804909ea1434282856728261922024c05326ea69140249a1301fd0c4e197832d32a103ce035860700a653ec07084672f1a58bc32c91870bea474c2e383190a1a4ce418940e1898615642ef97d900a612ec03588670c6a118c5b791d30b8e10ec079893316da2a1c5b9812901c123a631a8463098e146c46c88d7106e23449b2978f1b8904fe0cf813e8143028470942f1a6161b3a050c4c325ee0284518889d093e54fc47c953081431cac97b88e9093e02842ea953111b2236c9689273105a0bc4c4a8ea08143016c24f85d52a7e54c4d0888d911ae4b44939917105e202848599a0b1e5523e646d882d11ef625473b48e991d2680482248e9893e23dc474958b2a7e54c446d8f3b105a05ec48248f7809e6c4c0a988f711f24f2c27a85d5252e20ccc4a8ea891f3410cba38fa491ef013cd89829309866c8447b93cb01ea51b418288be91ef410cba3953f1e2d23c6282947e91df3a2cba38eae91d3415cba38fac91bb1ce42338f552b8e187c148801531e6668cc4448d5a8262462469c1b532da5a84a4b92a6919f014c9ba84430c3e11d23e1c7c3119e02c46bf48cf98ca5562461c0dd3541230689a82531fc91f0e3e1901c8f9b410c306c7cd0c1922e626188b5802641123e6c733097a119c56186550a4e148c45c871f148e1fcc8a893550d45183639984670c191f0e97b87c30f9a54fc45a48bfa79618b4a4947cd8f864a3c46c92d132c91f0e3e187cd1f0e130c0098f848f9b2304d8e84c300061f34461805b117e4454d908eee917f004c85b8eed02e64e1c27a850d0a0a52c44d1910c8f9b1f3402784c3117e233c89c95c736423c4a467c05b09865d0cd0888db105a46a44679b211e05233e8a58f151fea12dc0db48bf8986004c45f84c30026016cba195353422236c0cc882d2352289cac5817b1e011f3626187cd1ce66c846f148c39ca2004c72748c1916a00e42ea81272c8922fe1909134916b39843e6c4c30026397a3e1c7c31e650c8623391df0c265e940418ac3064214dc2ae47c39222109e2ea928f11b24b4493982f0884b154448d413f8d5a14ec24f968726ae236446b8427084a4b4409f856923fe1f343e148afab2a54ac8fd47c38f8622ba3dcc7b9092d22a696a82af1256223449a48a18aa2668244fc49d2265206e24e881a913709e49924899a2e6535244bd41f12ee03ea3a4c74900261d1a031c83d00c620d244ac4fd1d51224e8dc942083eb07d442148838f8e420a43fd59f0e5d21f663485c5102a203c5848c4b08da31aa41fc4212b7a14ec41f845488bb000c7b6443388ba5acc21948758662471a438c00321f1218e001910090af000c7d0484f800640ba426c04128ad206e2509010903346e416f480ba69e023a2e6c0830b991ffe0968adc8fe3049c75d47c1824e3b623ddc09718c50a1e20482868f6767fc6034063911624bc8b880628a7f06142a5853e8f5f00f4b56478b8c12380229fd2c3297a5e64c134159895614fc0ac88653095029642180a483e712ac0f945218a1214823b0c3c7029107ce01b81f28e57000c814470580f21bee0938ea48d6309dcb664201849e180c1004675800636ba32bc0031d49189630197592351183645c83dc8bc7008408045cd82f64f9c51945c794d2627c080459d8ea667ba2cbcc2f05b6312a290d2952c8e186c99b804f010606248e993ff0c49145e3019608899706a4c0d44a982d658e2081c1230205115e34f8cff0d5110e619a9a44881f00dcb2f43ed824e34921d4d2f1367d0e6e0ce984a84a3094498a43818a16140c4e6432188ce195425c99cf15850c0623391df2f4a58bc309841f0ab90a6ea668310845f12ec233806b08be194c29e804f0a81018e13e86ad055e12b44908acd2332473c92a94d52dba1c04116969100c60fb49e1421590122fdc28b8c1e8393115c7aa84bb333106965fb8c1f102230820d0c6290dd903863b085e90cda1832024c62d064100fe0249039007e026407085d9034103862ec8099007e012400985e3081e593c14d8c6301c265a40c08b71034a10440e48cd4834b42340b68ebe81c306942ec840f05366b2468f964f148a127c070841119aa565446c8a49029a320c37d9049103a3cda070cf4720d242340ad80e11d7d06962ec90eb081e593c1c040e18a7623f204cc0c3007f012410a803f0526559c04c8ef50b3a42cc206816b01c2) (ReplayFast.packedGroup 6 0x6a949b24115a03a01246bf872b0f9a384c01b86f7094257a4afb99c32d5a235c1a4824b22e20c749a140d38a12152c0bf9b370a85017e25d806b010a15142918387092e1aec38b941322aa4a9c3ec81b50b4e1bfc05d89a50282191c2ae818f092a015c148821c80bb12ec0358085088e148cc4d962e8093407405092f7009221c433a805d09860454001805f08ea47bc88088790cad017e001997114b24adc41b88d92b2a440202ec8630006130c02e90fe80934bdc050903f0ba6072402f816101a60c14024838b113e096a1c5c49f04b71764261808509760e2c12d85e52ada054c940936484b712ec042868f2f1a110412d91c70c4f4a9c303c33523010e2e28385012a8626cca0386170aea5efc17f86ec84b75e348e4844081a700dc12d84bb00d602141c584c72506236446d8271106e20b49b281530c0e0a943308ed100f2015412288672dea152c06994070362189c23186350be6087c361843b139d198612d838b098e236441b936502a6181c15292930e1e3c52303c4bb00d6014c284936323a6181c23191c9254d181e029850923a650dc330846284b7127cc5b41619b720c140e4805f0bb201246db8d491ad6049c2fa4049897601ac04280530a124d8c45b86290c2e26cc067803302c2012202fc1c9097602142c68545280e096c30383870d76550c02f9ae1033206ec0da86ff0ff658bcb2485c50d1e11ec24f8f0312a208a2347d3cb006e4a0c263827111b220dc9b2815302ba4facbf4881e8c0f44e424f86070d1d1c3e89a88af1fc9181e25d80850a8a501cc6388f10a124d8c1ef8b7b1eb2181c9b285c52501096e25d80850a8a501c6dc83870d76550c9e59ae100be06640dd81b50ff61bfcb2485c51ad636dc6a48d5704a6049c0aa825a8dff151437f405f897602142a2940700d6017c95382e90e2e118c291946b0f3d1bfe29185a713661f642c141c9810a07249ae8db922721a3e01b8f0102d20902330d36310ea61ba313c50f0dfd181e9c489af0b0517d6b6191fa8ba7198482345cdb19e1f4431a9afa8b47566c7d345199e0e5d1c74b430580aa2764182870e887f14249b1966d0b110ea6bb690488717173c89843258a1266ca18cce311f8a5d1c85e4313a4a24e22178c2f109990af69c4936f0a1a0ea4ab241c586320af40e294cd280e0cc41899a4134e10c6625d806b010a4a9c31381c1066217d4189ca690a5600cc28293cb16cd0716a6684bb00d60214166832d047e0712130c04f0a3205ec13042f78ea24872160db1b25f50af602986bd0d761c5cab28463279629a4a708032838b118c53488e2814302847ff4161b44612ec0358313051a18b445f83192fc903ce25c804f02f64e1c48d809b0a1a12442a882ff05d21c8c32d85cc81c30f441958324814340743e180a1016240743e180a10e5603cc070413b8f6e1ee2079c4c3014201742ea872b014203cc09d86f702c20664aca88d911c220dc434955922f235220b0c55909760214261805f254e0b04174838b208904ee26180a100ba174c39580a101e612ec04290450ab20a44d70837109ea14cca7297cb0f7a0714aca40f38986028402e872b0142127c37b813b025a41142ac88dd02c22e2c0c885a3254e0bcc07941618ab22374bec849f0dee05840cc959511b2235c41b88d1057a14d4ae742bdaab236d20b0c291097601ac042805f254e0af417b87592b6a5e3423187590ea629a4273816131ce4f2c1dd81ef0dea10fc01942f78c92622209dc4c30ab2177cbec84bb00d60214029879d02760bdc0cc86072c5e118c23384c70c6a2364019883710ba0314aac967b1abd181e08f8a69038214ac01983312c4e1d64273856303dd0bde2ac97d90986177c3ce813b00a612ec0358085254e0af416082f305d20bdcb17846308ce56d426386350eaa23640198377106e4b440658337062e0f3c1e881530f7a4d944b08dc485ef4a9c15e85590f3a014c25d806b010a29a4019860705ee654429581eb0eae13b4510460788ce14f48c3978c85ef045c042806b00a629a401992a7057a12eccbb855910ce2d9c2b1843b31dd04ee03580dd02fa181c347973b05ee017c95393c9065e461c17994e12f1a1d44233879502751e7602984bb00d6021446e879d10ce1efc3f4862703820cc45b3803314d217d62fa84628fd312ec035808500be4a9c15e8b670066033c53498891742118a3dfc29102fa1a3c9b3805f296e55ba347c17d03620bda1c9c3890dc60e4a070c66101c10bde25d806b29f6181c17b962f08c6119c31a466189860172324c62911a9038607095950ab2262c46c883726ca35fa2d1c4bb00d6021437b84c32fb2177c0558b310c4e0704198840116ee1bf42d18b6e8c4f0cd408f84630b47198c55589d6871768c42f383870ff616fa1b4c3730f6e1a3a079c55909865f642ef85ab160d038602980e12b8e4112070c55901e635640ca86f701c20da493e86270716127caad8d868717021403580530066033c2ac8d59032a12ecd70837101da168c806838b05f6175459c438b870e0e2c18387be8c4f49f402984bb00d602142ac802d0c6a5acc231850f06e242dca1a843b092e17dcab289af0c4e00b40dc9491026207a4a074627865a07bc18c981105f60e4a1b8c38735c21984ab2436980a612ec035808500be4a9ccbb82bd05820bcc174837106d2)))) (q (q (ReplayFast.packedGroup 6 0xc9c01882a52c8a55342e28199125a0da4c11824b05e10c9e0418537097a151401e818914ee1714b228f77024661d4b8f80fc863b44e418c8fe684c7012497b82c7023a559c024803d063a098c15299c284c70474ab384a1009200f421884c32c020c9c02696db2db229ac3998263069217ec21b9aa91176049c8b894a71cfd0d2610e97010d421aa432a846e864f559c018c319035e00c218ec03d063a10d427a8f03024e52a4b22989d1f0d0c7625088bb118a478c8b8883311b64d0c3279430858f4114159c49f2b2a235c8b8803d2c02650402d87af0062568c9a1810906920acc1588a16823b04740588e13009240fc08e82c730e50bfed088efc858f0b1c02d97d92c3654ec46c88db36125baa163c2ff094200f4ab1819915a24d0c09188432a060b1a18cc4a10c1246bcd5488bb23c645c446d893e861b4b4429d94ed10390c166ef97b31b9d0bfea9f8f32823b130c024811d1afe004cc93411d9afe40fc08e9046853701240648d7e8393054c0c689e303c505ae0c6804f0a124d8ccda91d3139e1674c4095a90fae6914305987535121e0c06596172c4e456cd8a41198e866d3c08285e508361cba08ac41b13c62b52079c2531f6d034e530804f00d60214233935d23be5e94bc6962f0c2614048c3855d0a4e00cc3d587b701a60352050d8c9065e0ccc08c829a809301247ff405faf8a11dc31a805f2c5d01260508049022a03cc3e2816b000602c4723416b85fe21c4027894b000604b40b581832b16072432b81271fa612a485442ff8986260443840f38092045405080f320390bee32a87330972020c02581892ace252c17c82e926961c8424886c11eee40ec54096d685e3382474d94a91e4d092e01d82a5049503ce027903f129603cc178812d060a060cb6c958b05fe0bec80681c9035e2b1a182ca1b05e2128402d84c911ae236c8b8882d2a6623da178c4b9009e252c058818934d2562c6fc84a10992235c8b8976d1f5103ce027894b0c1a02c40f880f3039204b417888e5060a060cb6c82ff05f20c341298aa2861b377c2548e32860b38648fd8dd11c16214c6f342f1ae8e410a079c04f1296183405884b9010603cc28481892ace69a44e7827105fe0be41ba82f11c3207c4129837f1c150bc602d9747342244ba15dc537050323c415e4115809202c408a41c9864e141c3b441158092028408a901d10e207240018e4700060a04cd790fe850305ac001804f03126c4c81841c98006391c0019101009e252c0b0812d02d6060cb6c82ff0cae049c369900c82d7195c00194a91ed905869b195670bf609c4ca241158092028480e8115207e05840e4816b358a397a0b5c16b11ca17646fc85f51c310726aa88e5e82d7013c4a5818926c64d74ab399b53626562c31d8e6f04e20bfc17c862b216e0dd4129837e82c3013c0b0812d02d60a2cb6c9ac5054a092c01c8f0082d705840b5804f03921284cd7828105763a54a548f208577128401d96f12a990a060938e7f1dfe205c74a41c9854a0724a18882b00f61284aa68199129642dc12581830fd6031475880451f59092e25096432a99072601d80391d3505ae027894b2aa2119c9628983216e0a941938f011fca52a40b5830d121a3e120b0c05b009e252c0c49b1302c268448294161896e69a208ac04f02c2206c0e4824b05020aec182828b2db2045215dc04f05760a2cb6c82f10617376c72d885f1be10bc602d9a112b2a235c46d9171105a529cc4a8e8285771ab44a582f12b2a236493982ba85e3016cd08912f2e8e3f82140c18926c6559cac585fb04e26514182424b809e252c23392c513064d74193812d0496013c4a5900d022a3f9c7818183024e12a2125d1df0bf6260c027894b258a0c9c356824b201a380472d82812ced092e02d9a1121663bf47f094a9128107260b0912d1cb25f64b4388d722e20ea20b0c04f010612dc0b081c9129669a42a2940704960a2cb6c8115009e12dc2a2828b2db2562c0a98083280e1aac4a59a690d8a0c64aca88d911b62384939807b105a21a48068ddb1be2049ca1594c7018e016427a833d0866591cac1830b0bf6171439f82f103c662146454319ab2a235c46d9171105a02fc47b424b84960c1673091372e8e3f9a162c03b00723a72125c6ab009e252caca88d911b649cc416824b057739748068e01050245a2125d89511dd07260e4824b225a3964aca88db105a096ec4a8eaa849712dc0db912d1cb2565446b9171017e3cd20e4d12d2b2a236c41681c91cb2625428c41c9a25a565446b9171093e227418c81c91c0602fc9a19a0b1e450726aca88d924e61ab414091692251058625b804f0106119c96291df2f4a17ec81f894b34d21514280940726aa1eac3db80d3201a0454ca282811f4904567c38f0329523982069d7a50306608c388954f27060084b124049a03a1cac02488b9009204540508d7f03920584069849d2081034e12580d30992236441b8b3a8497443c26080850496545c9c084c9050a236441b936502a6055c78b96f50abe3caa125cf831b3e44ba0b0d7d9099a236441b9365256e092c918849d02c1092e15d88c30b45072616292a7033202140da903f0a8a634498386ab0392545c1258f3302ae24a49b2883711b213342e295831f49092e26488d9106e49cc9b28153087e5bd20e4d10f2085058626488d9106e) (q (ReplayFast.packedGroup 6 0x14cca7284f527825efa073c1c904126804004804905aa09accff8241254e039caca88db105a047403c40e7837206ec2ac9a01009e12ec042838700d6593c1b89ae12aca16c4231863d230e1974aca803301ce0cdc46f80eb01da222c411978904e20b9c20283630f1219dc7f196cf20250906d0099ff097602141c384c3002601ac16a82a70482098c14594b523926bea145c559340212ec009806b2c8e6784ada84630a4659744ef4263893e09c4c2c4241893e156425d808506e26b8429994e509ea5654c2c88d904e24b44bc497cb02a64f02104c4c300124b0402441ff801243720e4c0092039034e069804f041100c632a84b9272257ac29540098012130c4128030834f049c777411d824e3aa2081d633033a226201fc183284a10ba004c72b0012090401884c30026040c08e803f2c9e5b6c51d88c523c620cc46d84c9093a5f5cb2d8ff0823b09040818009034e130c1ed88a514761714be641038012090401882d50986004c01f8103284a06242ec84cd11c221a45a881c88207002401884c3002642e426180130bb23ebc1268273168d00fe26180130012069c6dd4009849600c424f83830bf6090401e95bf09ea002433792cc801300c4120828b001200fca1281f10d8a127c1c1959511b620b446f892f11b200f4adf876d08420a6c0c48ea8801300fca12818902a607c4362849f07065654470886911b620b446f892f1116236401e95bf0eda108475484f9024e50ac996800900ba01e416d811c80bb613c0ed403fab2a00fc138956711b620b47d2824d04e66c3c03c403f893e565446d882d11be222c46c886d007a56fc01f8fa5049a680c03c800d03fe037cb678ea0807f1084aca849f070600f4adf88d911b620b443684f511ae1564a1f818900ba29840818f171f52173c01f4103849a680c0818078849700c4261949a8483130c009824b225a092c12084c30026098cb2788591e05098e149824b8482092c018803d0d8a127caca83832b7e236446f88db125e20b4131828b2c9e0a3c0f882b2851f3aacb2d8fa684c70a3c120c26304810ace3b684211d560a6ea15812709f20024996807905ae0472131d03f05160acc0f894250536064c01e849f04c656fa14dc28b056650940a9849f070617ec125959511b209c44fc827108420a6c79942b38062092c01e849f2b7e13f4159900d04e63a52159c03104965654145849f070617ec46c8271009627e404d8153201a09c421082731e2e0a6e2ea830c8497092c1204293834e0a4a125c0312c0a384c12582408527130c1ed424ba07e092c147c28b2c9e00f424f88952b7d0a2e0d38d7e8497092c806426389fa3e94a12817b1d51092e26180310496127c1c185fb258212ec04282d5002610c4bec85df04c63e94a1282990f76314c23b869b0d2e106c08284d506f9092e01e8031034e098caca88df1116127cadf806b0516092c20482e3054e08e40c984de851700f401882632b2a236c416849f2b7e13d41c185fb00d612ec042947f259a0e1c7d294250532269c0f5875b063e5f9a131d59511be222c520424b9a9213f46d941a78482069c018803d2b2a633446c827104f21fdc64741a78482069c01882d5007a127caca98cd11b209c441b88bd26ca054caad92933522592c755424189861ed208ec6b309061c0c38087a30bd24f1a058d24d2c9502662a5817f122d017e25e85230caa4c5a02ec18914b6559a01fc76d11a2127c04098b5061e17ac12040319ffe00c40588031023a012401e84c3007e004c02e800300be24242ec84c711b220dc45e8435086e13d42fd867528a258cc949815302de138c7648c2b1ea1017e25d805d0986004c042843100be176408280988483217c45185988133179423b978d19ea0c1cc9e823c80bf130c21887390131017602e805f0496000c26180130bb20904263928511b209c441b8c8f28a24a4c3ef816f1d91092e2618013318e17640019033093e117464684c68483000c965405f800636bc02ec4c3002610c402f805d2fda35fc0d3d00d0986004c01e816f0482411a022cf950c0a3c9a01fc29b208900c608e804925ee00c412581a70526559c01f804d2db6562cb6c81531ba2049c72d976f0b9e217c4708de910d266aa01fc2932ace00f472d976f11b2236c03d88bd105a10d451d84f5007e049c42f942b001601140c1956d09162c4485d40459bca01146f4403f8986004c2188de3060a1ce401f41a7849600c497b811d009210c41598271051e0a2c70b8a8b2ede381c46c88db00f620b41318dd1024e50ac00581a684c7385c0018e0f09320bec70e82631c350ace024811d25ee00c4125956705660134b6c830a8567385c545878b1cbd069e7008609034d098e21086ad2b2a614446b98b51bc9092e01892f7023a012402d824b0526559cd088efd007a049cce1424b80b600c497b811d0092684482982c70516098c02d9a1100061284159831931163e841258ff0858f016cd08956704c60134b6c82c729523e02163c05b05fd098e02d9a11007a098c09398952952591441585c5117a10d427a96531f220c64792426380b6684478683191d31092e17d8fe28063384c024811d25ee00c414995670496060c245974f033254ec56885c5024e0844ccf865684973ccca548ea88063012408e92f7058e098c147828b0942151401e831d097a) (ReplayFast.packedGroup 6 0x1c11780090092095c001808301420344b6d828b201a221c444888b04f61024939882d11be0fac95a807909921714091812708fa560c10b93071df9034611780090092001c12b80a101a20a2c80688871112222c13d9273105a237c03c84c9024e11f48b486d132b23a52068c22f00120124003800301a6028436280d1025a046404096988233034c004804905aa09ac12b84c3035e1d2455140d180d612e404183df02d5001e00380d1045e002402482570006020c050900d051609ec213888907d620b489380790a6e049c1408efa800f08bc0689b33207e00240248257023a001a068d03f014208bc0048049251e3e94040c8db105a2364436825704ee00ec3124007ac624a3a001c1190986028436280d30012012416a8743000602048658471219a095caca824111b2237c46b88db111620b44408079213e048c09396db1daa431cc1380071eb9020608c80d30012012400180a109860204a7885fb027e5b6c0688161034a095caca994511b609ec416980f1d91034626180a100120124362811901a2034c0019113215a095c8b69866827f130c0698119010253c42fd80090092000c02780a1027e6514138827704f654247e041a581a6213a09fc003023240ca040c119034a069c00480490006028404082572b2a237c46d888b105a220403c81272152565446d882d11ae23640019b3332d23b9c0038e7a810300240248003093e034c05091050baa4dcca9890ab11c226b4d99996910d2054c7758f7122f2020409f41a7834a04640698009009267fcaca88db105a01e409380d30006130c752890704c1069608c80d30012012400180a12226442412b81a500064a3c21388db215a20b44d68187034e01e20d2c1190006034c88980a11fb2180c13041198496072425d81ff0106034c004804901420b5436284c3009e0694b6d811934d20a3caca88df111608bc12b828a85275e3421991c904710a3eb6d80d30012012408e913704ae01e441881c591160a2a0d2c1ff09860284362800900920b5406984bb0e86020c13599ff137626e40d28161306e14cca0380a10012012406984c30d8a0b543a1826b025a565446f888b038a67fc5518b7b0a2e06ba0e2d9ff1fc609dc0e241a581421b1406980090092130c16a874304d607fc89b8fe70a2e29b42ec81a483ff07fc1254209b3fe3f8c3588e5c83ff130c05086c501a6002402482d50e86082423b962f2f1a18f4120804d141607fca8a82a7254e169c9528cf484830b5413587b284130824120828f225a565446f88db111620b403c80a100120124c338127201a6ccc77d428f81a6082412080090092095c825424184820a3a003c49f01421ab400480490a762074a6c800725cd0a3e94788df11b6222c4168079023a6ccc145c00900920284c33900c848300240248257045f034c82142098986028436280d30012012416a874304d667fc10485df2fb2304a104d03f0142034c0048049009e082413b822f08fa127c89b928f261645a2117c0a10012012413b84c910ee2362104cfe72b2a002402480d3014267fc26186c505aa1d0c13589bb1fce261c790976511b620b40d78078838b2f44173809730fd034e12080d31afd03b60e28c2c81a7092c0e480d3045e1caa069c20903921cac076824b0a7a034a076c0ed0495098e20f85130d8613a424b40ed83921cac0358083096e002402480a105aa1b1402783010642119c221853d088a23c422f85fb0c264d5432c854f135e07bc24b80330d561edc07680eb2f1209c414f86d107a624ac202888d05ce0934ca28fe684c3000c13085d52055098600480490006028442b8277343a40ca120c08904110286050872a8453154424b41c5a91a3122050c00900920b5405088f2834b002402482d50986034ccff826b0e8617946094141b0e21c72097c2d5240a0a84cff826b17a10286050904481cf23c42a782bc814301ac25d81c90012012416a84c30026039c104804f34020284d62862d27960a640d29b0133c2050423184e706121f42050c00900920b542618013009e6804433806b097602140e280a108c629a409795430a02501c295850f299a02ba097c04f00d6021401984bb2c8e04bc9f5822934890286455804f00d612ec042918700660904b2395430142501a120c04f3402219c25d808527d647248e382298306189a0e2d03f3402002402482d504d667fc26180130ab2177cbec81a5025a047454f41a5b402013c03584bb010a09840e241418c6a45543318221043e0cb43c28297064504be22494e30065039e0e484c3002601ac25d80850012012416a83870412013cd0080e7358a4f2ca128299034a1b34d8d82c1254e08e40a083770d6a4decab29155062a3174231812f0a4659720d2d3cb0c5a12ec042838700d61732073c2090392680425d800900920b5413580e733fe013c2618013010a0b5481f8a610a8a6674aa196470e8e6d3c20d89d10349039e0e482093402002402482d504d667fc027858d0986004c2ac80e7251e236446f88db10ba222c411882d00f2048c12082e705c2101415392a7033244dc13182c500ee002cb3d822884c706e40dd84bb010a0e1c035837135c255942d884630c7a461c32e867700660cdc3c480ed06c50906d0099ff251e236c416807911b24b44138978902a604742ac84bb010a0dc4d7088f10a1a))) (q (ReplayFast.packedGroup 6 0x683422140e78d82156a014c4b311e20acc15e8289063603d415d80e70fe6054c01484d32e4a0c4c2e1430b85660c2c6ac80f487bf12f421243db8a6e152c0438f77336503d6cec84b30e6a119407a84dc85671194cec80530a0a0acc22240c5818a158a174c6bf25e2146c22640f58a0a09cc02982bd25e2277439282ef05d20aec014821b01ea2632159c78109661cd426e860d271e4bc42f6871f0566169422d432180320c82185c27333b20c2c28282bc871f0664201438ba36a5b7a1c1c55902e226720bbc9f9007e593c08984b106f5044e066817b0096044c44b96272f3205da1bfc4db165909ee157827b126a221c939991686f7593c212437180a65d2a1a4c4112b310cf625881b6845312c4114433b89ea4c7a193c2cf157105de0bd80cd029605dcc0f4323b4124e12190c46b35c6110c30986230a2613acc73431f82d21c9a18ecaeb09b62bd218cc5530aaa5a7cab74313a3aa5a92038c08700e2274a187c30f15ba135c574430f89b26352179c28d117d0a7e40e88432a650946bab8251053d044e0bd8112829b0bcc0a6430d8ba261ea185c7570ac90c26341813e8567119415943078922197a01fd64f007d0c164b780128147028c009430382e6126a09cc13934910c065ec801285ff02d400942fba33a004a178c531002505ce3968012821b05cc08642e38a0e6cf2089c08702250b5e2d99192858f1ab46c442c5897e23d2160c05512b90a2e4d787e084e71d4c3a7850d27110986baf91c5164901c6088807084a35d5c02a84650676598499185230c5e144a020c04131b9093e91d919284971ab41418c72848318a42869374845f1cf400693a12b12107c14893a4844b00dcaa642098f7a61da0c1c285012104e6259801281432a2426c8a8480f735fc0b5807b0306152c050816b016e3e947ff811d0005031e204827305bd01ee0b5807b018e3e92072db0d2089031e06082af2ace09c412696cb2709030605b8ffe80f705ac03d80c1031a02dc75481391e86031c0aa80e5360613d498f9084818302dc0608ecb049e3aea060c0c10273049c00140c19e8640341818851017d01ee7908e95033a02fc09380c701ca05544218847360613d403d885d25a63f8419e813903b64c7c1bd985e8143559c24c9489297a176c38883b92571000e01d805b049a5002000c0011c26410c00180b701425b6c0268209044a060cb6c942504e20302112d6db016e0824112956704e20a64060daf1018108961048211042f00f464442119d7652a47a14209a0ca42849c28257055e102498741a5893212c404c40c1a1121ab49a2400381420304256958b030606240d28225045e000c01e828a834b0984a54824081435b6c37b81a5041202dc0508211055e4e14424888b042e42d4d628a0d2269085eb6d90ab358a24d48884211816e421a104c2092b160302104c1830312092a0d2d6db0dee069416a80c101420abc9c282571092211444588cb05ca4da420490a8834b1bdc0d280b70142082483894b31d75082605b92952db6020c0c4821723de1424b1391cb09b2133c26b931f139e4b64400872e834b0464ac5818303120942000ce130582410c00080c1058a6c9410484ad0106419401e996304a630cc61e9071210a06742ed81a504223d0a162cfcb1f6e67fc01e884084130824d92845120c908267f28fcb29de3eda000c6f7009e0004cce80c1014208247f19087216a093e157824d270a1024139954884136674104824f35e2658c13990a8849f658c83842099f6e466c7e940018dee03040508001210e082489a4001858a0b1c000824f21fe00ec8c642c7a112233483842c58dee3edc7f2879b091909461288225a9520892160c0b702d50a2e0ce954c84970a2ca54824a856712bc22f99d1002a598214fc4af08ca4c8c02a833b2cc2186c273852b066a198caf5429b822204c214ac2af24aa52ac252400d88d665ca000c24f04ee003400099b6801b093c157827700190a4e2ed8710851f2e64b8d858e82c305842dd400380066262145c0031ded0a06001911c84c3000c76b425180063bc2125c0031ef509060018f5e845f000c73e422580063cc2100c003207107fe001903c8393000c87941c580063e8a0d3c0031ca5028625780833562013c19d84652cc25acc28081210a560694cdf86d90e810036cdb82e1001a028444341a5896e151424b416b800640d20b0d44f0b7104fe00191168233000c83d40ed800636c2069c22501d902062a58080814321b410040818306161a024c18b0abd00b604284bb0526219a004c5bf0b7a15342a78312800708bc00480490142000c13e8037257a4e049578250800735fc001872a800f00e475440038012012416a84c3018200240248081045e095c00181c511bd000e0048007000600b406984c3099a5dbc2e29021010626acbe28a770e0e11dc3e087fe8103034c004804905aa00b4b6d826b000e08bc12b80a109860462016c22f000e00b40048049014204fc46f888b11024022016c02d000e08bc004804904ae020446d882d0f8201e2040c007027d00b6003822f0102061c0258007045e002402482570006034c05086c509860a5418d969911b620b403c989302465f1407c865b005a47a4c8a408180120124050813f01023e7a09fc009251e407a08cc6c5026611dc1c78c0281a35b6cd348520800f) (q (ReplayFast.packedGroup 6 0x537442392d301b205ac27180830966411435c8173092e14cc0128a05207d0096a6e8845105a210c968884b094e01fc8588f530b960094101815b007a679492b89250ad21474cbd41138096044a271d64f208913862638ffe8733036404e842f20890c66814901d098e35fc82081a907320364025817b019a0c621ccd4dd108a232c4168065094e10847ff8f3329fa00f4b0e966f2bda495c28e82490731131e0b58481816e35fa209c4210825031604481712f1613d4062993088ff05cc86d447b82de61b2226c95b09021132211c06d05f507d62e581f483cf004c25986b903cd07d60b88065094e108c03f81a90a6a51340fa880a8827104c468917132261aac275445b8f8e175c9b84433894e0194a1443fbb3fe35921b6c19d094e2194113433bad3e67b218cc05b19a25372155d40927790aa632893e6840710849bf41a3ac9e012c4fc82990405036606c901c82bb172c2cd40d985520aac06c815d137a39fc01e817300261ae4b7a819d2c66068c9cc883b1df6175c23d92d3276a0db450c87bd1d960cec75d42a9855603640ae89bd1cfe1ae40b980130966352404184c7092e3bec29982a91d760fec772849b1dfe114418c8e9487f7056c0ce84a707d7219450c436f906a22ec21992b6863301b4cf642ab80b651c406c815d137a0aaca5494cb1efd0aae4de86b9098e52a46ab415d82ba3aa2146d97b25ad05760ae82aa82bf0a3418c415d82be016c06c801309661ae4246815d28a220d48b8916f013a5baca26847f1f010cee1489b4082bf057c155c4f92996449a154c0b70025057e04e80d9002612cc35c848d2dd606fc096817302be145c515841b024e278c548415f802612cc35c848d02e65fdc80680b71b6a057c6ab41e7abc2503413888bb06520bea0d1c08928365e2c0c7833a82eb43eccaa8f6c81b340748228ea901b2410c8db88c51066625206cc1a301b2570c41d91b302ea138a06cc1e7034613fc06c873108d266fc81f40d9a05203649b093d7324e420a0f3c1a3011213820d1c16b0e620aa433584ff097a163404e82ab0346079c32a970508d2675c0fb845b004201bc2e2859f0e420facc578f3283cf13f4838812702da079a155c16b09fe0aa404e812d0e6219ac15590290caa5c1423481f700de66fc39090830596049c20883f115a90aae2c681a38dee068a154d4bf09fe05ac339866b0b1a1bdc2ed80b733ae36bc0d1c4a7007a049cc4a954d105620a40d188bd22e2231c21b843522ee5874b3785fd0c99079e2eb836e821f022428b40d9807a59ac41c882d106a231c8b8827d00b601fc1fd94dd2c3a0aac154810f084209f49ed93d91042496c06c825503cd13fe27f8ea88a330b5428bc09d017113fe27c904083c3049c0d4976d28aa078227cc03d142913ae25581a90b9614d4d88950a89c713f4a6744df832e262c20d8b5689bb1f7c2ba93cb0539135600984b302e61ae430f8b6b09fe10a2269c77d12ed133600984b302e61ae4d31871e89935d7c8e29646898f020c4d544c38ea6643225bc4db182912bebaf91c52bb912a697498a4894b5594cec422f86e208ba250c6b90966020ca03804f02e61194b3084dd15ca120c0d0449f8522568224ec46b25fe12cc02980f535c61b044ee945a85d3231ca06961d09220ba224dc73109661954234845b0e3e57ac9e8447d89661954373970480bf11a4ceb805f0bc111de043831913a111363e386ce885f11f423b844d085d11f623b847c893310b4a1644338ac209c42194495b37e1cd405c448d810e152c24b448b88ea0652241c8ab0bc11136041801309661ae424b817311ce1bb43ec844c88fb004c25986b90106125c05b81730312151c49389950cb64c9c1c0858a88ef004c25986b90106125c02581730312271c2a385490ade135ca1291d3060e1bb491d85ed088e6a5497c87830bc511d60b986b905f60f343764471802612cc0b986b908ba293414b95a088df1ae400984b30106125c0b9854512da068627481a088cf1dec2f68636812f1ae400984b30106125c0b98579012e5682217c47305e108be00986b9045e02e2169c5ab14f210bc582400d802612cc0b986b9001a0b4cba6445d96d613fcacf444d892e579418343dd88d20f72223cb6b0ffa0c1c1989212887f014c257846533b2111428286488857152c04384970c8e10aa0d0d65d0342144a101c6b90026021c25984970aaa26f40b980cd02f622b410144338bf60bea216c5fb2779080ec0f82030859098ecf08262885f048c0ec81d2834b2d4c26d8b5681a312cc0684113834a05ec0899a8e884f13d4cec42b3833a056ccb288fb143105fe159817e884b0eacd3941d3952a2ed40e98b068807021cd3043eba48e5cd40a842bd8ef6020c4d586bf0a6e151415e87e287b74c7ccde8292876b176c2a292fd2da10dbe20887c730850c4e2ed8a7685df12cc26b92f32f490b0e2a584970d7e0b8c30c92f0857b0634b6d949d0b110aee23482bb36b505fe25980870a9605fc06692c3291652f44d4836f2f323ddc07e83b530610aee259846935d10ace2ed84b3010e0f6a08fdaf90fad038e2a285db096614249b18601290a1dec4af80e30b721fcc99f40e3823e038c29642898d821afcab2844880bf46b400f801500424e4429386550e6a07dc02f872105860bbc471878d0d4d03d6029846b35c6) (ReplayFast.packedGroup 6 0x5db2040c56f2f49001e003809b1f4a566c41d91b3107a4a2c1418081207e00c40b581710182410c301844c818305c423599dd0b8a1f1ca6794a126e1026e00380890a2e00c40b584b3000e02243628735010240fc0f9955900b6410441a9059005209cc81480e705d10206003816b00620224362809d00b600dc0409041092a1194a3880e31d51020601884ab03522b2ca238ea902ae19147994007800e05ac6bf8fa5010240fc05b8fff04ee093404d90430c0660ba04dcfff207e00c40279ae30bf660ba040cfa5010600c4259809d016e3ffc177824d33ba09ac821860301020c4c32291ef2dd606fc26c8b96810304b475494a9024e3ccc5518aa1091a026c0404007800e05ac6bf80310106031429b86c50ab2030405b85d70f8e104406882733666106c3f08bb081a304b4064cea9024e0c3a062c0c12082132c1c2900d36663aa2014c0290615001e01886c5000e05ac0628d7f207e020cbab84bd00aa15149839301057a1122062c16b000e176c81f4007806205ac0038d7f01a240fa003c16b090235fc81f80310106027cbab84b32db64a5482082c3013a5bac255904304ae001c61e409f9d761b1c842409b8d7e674a02fd7bb00bd01c6025829105f501be09384112605017e0a5814909224b3a025c6b9123100c6002901c803f44bc7c191fd2251001602588b5000a007c02f806f00e200c435c817334be26f4044809d01725be4a28883b25a605cc02180890136027ca1694830bf609142458136813f05cc7c1853b033a175c9da82270f7a127c806409ba2524fb4a16842d1fbd00c632a803080df017c00f8089009622d400280d9013a176c2a299d731c220ac037998d0172041c806816f132250b42fd93bd1f4901be0219135324e57b412b908880bf012c00f805f00ca010c00280d9013a016c03796eb2df24e64a2884ab106a20e47c0912722e245bc41695f9054e4d1c89793ed1fc201d409180c480df00140b986b9009622d40439423093601bc897912727da05c47f0948302be095c842406faeda45c41b74065a26207cc895405f803e022404e806f000a012c45a801f013a03640ba805f0d7205cc1ee81e7106a45c40329955225e4fb47f0815709324212032d76d1f01017e89899551f09007e02588b5000a12e406c801f00be019428c831300e20decb279043007a095caf6882b10524b448b88f33294e40fc498900c80e3012c82240658096007c02f88b51afe020c05b85372112421c35c81730c62114419d8fb680bf007c02588b501b2027402f807100ca1ae40b981772c9e10bc02d803d0136027c12b84510d5e30cc0e18fe0813f44bc7c1864b2169026e01e91291606449a032d13100ca44d2038cdb51b6e019601e8b0280bf012c45a800501b2027402f8d8f2112421404181772c9e10bc0d4805b2eda12aca118f43201a0c2442188470a66056c4b885cb25a24b4cb5e856880bf012c00f88b5016e36e46da8db7007a5db44218c33117a094c1558d6a803f012c45a800501b2027432a873108d2007ccdf805f05aa02e403899d703ee171409c872122563e14153834880bf22d43988469337e195402f9089006307dc09c401f800a22d423493910a365c1400f801501b200c427384ed23a6508c6dc91310312699c895404b813a012c044806500df0b5405c40659ffe0324025c4e102d601940a7809b01b2012c16a8005013a1cc4b82865508d2675c23e802100de4e442e286c10d7e05640fb85230e420a9c16596270eb6507c0a98f330822027a0acc09d000a675c2e280d905765bac0c38f3320820564806414f81b20014038809ba9de410a038c17b08d2675c15d93910b4e558a032c51909c100962408ffe800b001401290292de2026a002c005137a4114814802502d6001480e809d01b205d406c8551008601c403284a7201a05bc1428183288e20f40cc88b32f820d9423d407180ca129ca1781993266511a002c071004a02740bf96eb029e53744218837000a5be4a2881b6800b0274b7594dd108e4b4c421883701b2079c86d90d708fe3d840ab800504e213bc2ff90a083cf58cca28960d1f0a05bc138817309de3d4a0bfc071004a05ac25980d9013a05d40bf90c521fe43ec87c8173082505fe0db804302fe05cc0f341b7a1b6435c86a847f03e905fe03284a7226207e48954175810e12cc0bf854b0d72125a038c09d00e25bac012809b029f05d4862409ba9ba210c41b901d2c663cca038c0d902d61b1404e817f004a01c413e814f013606a4820414fb1b643e204dc80b29ba05c4421893b21a901c606c816b0d8a02740bf8025096640fc03890c521f641c439a841280e3129c032901d2082010c0fc4025804a05ac6bf80d9062601c404d814f02d640a404185370966129c82286b9092e18c4299903f036e06740ad83ea836f12cc35c81731ec20ceccf28f20829f05ac06c80b7211241c41848f432c9e14ec0ad836d201901c604d802502d6036404e89bd00e236e204dc0251afe026c04e80d902d601c406c8313207e0acc799409b818205aa038c04b010612cc0bd80cd0aa206dc11483df0136053c35f83b101f2684c0f78070804b35fc18c84c709c20e640b580d9013a009486d90d721aa05dcb2781a90b963d840ac90a0804b0e640b580d9013a138c0898025215243ec87c864b1ed90096820809d2dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x40344548ffe800b10c42ac8511000a003c0b580b7013a411c1678ea91ffe04b4157801e808365a405b833d0225004661184db1831003e0068d7e8017002c00784ad0022002e29d86ad095a0a7c22a800b10c264c2014c029001e004600894608053067440e80a4803f049c27e8ab8801b05acb268ea900823ccc014801f006e016c258800d095a154406681712ab2511c41e883b033222cc96991b3285e5f04806836506d2589c08687cb13d6103408384f5074201445db4041805204d401b800d01ba6182014d03f003e12c4014964d006e0104421883700863aa47ff998d08564034c2a8f32808700a400f85db0082210c2a298e10e760034b268ea9203a0dc417999db01b1010600f84b100520034b268ea908560312014c04100864224014992721b500a6021805b0052007c14085db2c9a3c0400699db064a675487f8f85226a492c05f404382d646c400686ad0052007c02193630a1217eca42931f0c021ef40a9900d050a5ce2021c00d095a010c0ce81572731010e80e801f005205ac8d893610086054c0b7931f0526403427a85031e6640a43eb94df32d6100c2fb8fa5077217bcc8a4043a3620104014800d095a4e640cc92c3324e3d0a020c00d095a0abc822827d21e900a60b5800d005246c404580412256321c8414041801a0104191908880830034020906500c65562020c00d0d5a05c4256801f00fe108402195d3107a20d441c88b322e221ac41691e32d6e14cc02d9399270a4b84b4591b7033205d415897c1285e0d94806920301821f3c020408b8052649c80e404187460e9420381cd241e01cc43981fb068500a6b268ea90112027405c801f096200a40298465088a0104b7c8037001a022c06ec83522e2031605f8f328083007c01b800d095a1bdc0668551333e17bc36180dd0f6e245c0a8815303322ea2014c00d0dee03140299ae30c26007cbab84b10082021c11480dd0aa200dc48b86c302a61ec404591730051037698286c2808300dc00696f931e2022c41a9171017e3dfc0208f20818b0314b7c803700b60034256808b288e20d4463819d02ba410a062c00d018a403406e8285256e20f4945917e81bb00dc006912b226a42fc0ac40c5801a037406c4029803e021c114855100a612c400684ad0dee4d0c0cc97c10b8616fcb96812124a2135c221400d803e5934044817f208e001c018810f0e6a0034038805b006e0314895802902e2556487f8835094e51248b8944725c23e140cc82a7010e1544be0942f093a14dc930837308f21c82062d9db01c50036823810f006250f400f817f0d721cd406297f7201a041c0b7809d01121254232800d00b6023c41a883904be20b487e91a91fa5031681f9047006205fc062846505e2171400f89bd2c9a00dcaab883b23663aa47998427307d03168149047003e26f404e817f0062043c044822f020650f479984851fbe094c0624139aab2488450c4103a1fa3e0c2429128818b411c00f89bd02fe052c87c904702fe520c0a5816481830a14cc78186817b00c486e40719e06001c780406598aa135c631401f803e04e495b401fa082007c03280bd02d646c4038901d33aa676c060913521fe190c0af40c18a1212b41428283201a6cdc7d2984d024608940d58f3280e3019480e801f017a46c401b805b00e203048229b43050a403406e8ffe8183642c82240bd803e01948d88089013a030480e824106e2688caa58201119e072409f85052826031413893a101790316256807f256e43d441a88c72ea61be4b5840c18182019480e40c1803e03040b590410dee040c23280c50f363f4c0afc1a90865031600f816b2082040c23280c48207007c8d891ef018201c40b5843f01b33e94062d04332c640a2060c01f236200dc02d84ad2876030410081f9027d03069fd801f236203048218037018a32240a740c5b18a3ffa060c73b05e501c601b807080cb01948204071a07e47f4799406580ca007c81f803700b612b40fc4065a0825934754801f00ca12b415790f504ea0b540818f332e16027429f8fa480cb06a400f84ad273205bc806878704e21bdc0af884332fe649c7ff401f803e411a025c9252872420ca1e8fde803f001c01b801f2262019406c80c5226a2c0c844401f8112027405c86b902ee00c4259801f010e125c299809d0112070c117817300b65934a1e80710182403402586ed0f7a6d9441a8839107645c441691b3075205e42b584f526ea46a477f401f813a05dc0188089038608bc35c8173096600dc00f96eb037e043ca1e80c104a607d414895a105f6178422e846505e107d6b7c8089201a065413f8aff05f22c020e1c09d038507ce0c88b6083df4cacaab41e78bc20bc20e1c0c5017106de0189046831344d4a5990fe830f1ab414291948307001c822417f83fe05de00388b482eb00c48448f4320ca420c41f908a82bf4d0cba084ad226505769b48f6c82b7001c8234159a5422d8c87f414f88ca41c20a5c17309661ae415b40f384ae03ca085c2792cf1039ed0996c481a3021408540c181823f7a062c0d1018a039cd73900d02de041c0478139906a45c4bb69040820f09fc7d240e7800e44c47f2805b289a211441680d9235244d206cc00700b622d401899dd33aa1714152831f1e0103460038481116903160038031287a4112060c1f31fc1026e25581a902ba) (q (ReplayFast.packedGroup 6 0x1d4c2a8980706d60c44010996f07660edca17816b021a054c05980590046005406689bd017216944cf8593006211acb699205025a07fc3f882a50f82468c0d74031825a1e3c1b18245040200c41528079105620bc41b92d30406556489542039b8261046ca40318406363c0188d80840751c474f4201825a07fc09387f114063bea0ffcaaf151a074455440cd810a00142a881b5097e176cb6889ab2a3a24b438e86bf300e033409f41f9810a001403585510472136c4e29a15131107de3ef8737132507d60028085097e15142ed87d70a46000a042c0850009075e13e916a83a70b4c2d581d303aa075c54841e188be196c17141c9a1ee4eca0e2d1eb141e10a20e1c5853032162a0dfc2db180d027e04f957a836f00dcaab81712fc106ae30486d68353101415382db01a6136c5e84099b25202620d3c46b00a6110a0d1c1b5098906760a880212f4d064e4018aec83130cbc19983350b6e147a0c3c13b06ed060e26c84db19f5012e025891e82ff1f2c13c816482f706d44c492611141021e043822882ef106c0ca8b5282eb338cb708b8082cb175c0b8838b0ad105864d791aa82bf021425a849682bb1ae43a5415b82d6056600280b31afd02d6002816b016a3ffa0a5c66b09ae136c5978ae08243021411487170471002e26b800a817305ac05a8004811712c42a280030172022c090413fa63e139ca6441218a5a0ed419987fa822700f4bf884532676249421a8437045a13ea087c7730fc104361f783ad06d1041e332872080b7016c409880d1851040e25a808509220e5405285c281f3270435c82ff02e6021403f84d505f6137437640e5896a0214bb5858281c718c469340dd8b26001206cc26704e25834c6b88390922478c19486ec819b06141b440c7937a1f6c15484cc818b12d4042810481832e0c67296e118d502feb6f91b525ad02f623882fa816f1bb433d91ea813f05ac04ec4b50009000625f84b1000100b6232806b00aa00b4991409b87fe10a204bc4bf070d020eb8c837707f202ba040cc23183e200c610407f82d601ee059800480e32b3c66181cf1765016e5fe880517f5013e208921e809b1df4145404b89b2136c67b404382e655da020c17d01f900fe13b982e80631f1c2eb8a0316e20f1c68e402992025fd2007c41b189500360428a5e8017169cb1240018002069a003c021002a03e2002c0011c25000e00284968003000c007800b027e0134007800300160004003912d001a42c49c29b0d108a3f7c4169b3304b500360058001000e000c13d912c801702740068029001e002c03d96db000209ec806402982b600060148041000207c4006809d00f6411a014c03f0052003c05b8041208a020c00081f1013a025c01884b30d7205cc4db99dd11565e242468a2b04d606fcb75962313c6027c1268b90807f0104822800f010600a426884d7007e00c435c8081280d00fe020809d000207c4006802900f6176c2e2800f016e411484591332eda07844238f0325a6593c01f8f33073642e2020d045001e00a400080030076010401884b30d7205cccf184a1225243e4bae804a8083010c020404d816e420a021c029001e000400180b7364a420a020c003225900a60008003027e05dc0ff809d03e2003403d400182d600a400790450002000c81f4001a84a0a6402680b7013a5b6cab396d9012e0b3c02080010e6e106c4f18211055e31f2020d0b91e063e1c4a7908a800302740004029801a35ac0208fe50106000c7ef89b7005101060e2800d1ad602dc7f2804100863f847db88ab03c23a52021c0031fbd010601880298006003404e8fdf00f63f9a00fc28b135e6472002c671014a16e2001c003208e003c00f80830ab200c40c186b902e6593c0028537366a591c9d286ec800b003c041816b0966060c35c84970a6600c4cf18173013a007c0d18559090669041788465344e1fb404d90fb030605cc0b584b30d72003c00f80b7006202740d1848305e25bac219863d0e460a9ca0688850106125c2ac9a4133c61194d1387ed0a66593c002809b21663f8484282eb018d007e00f8007208a003c00f8031009e05ac25980830ab21ae42378173092e0684b3084d52c8d007e82380038006002e7ff816b016e003a001c003000a03947d2400380160abc00793850006093442481271116031c754964f2019002e7d2800580823ccc007816b016e3ffc007816b016e0014d99800b0062007c007816b00860abc256800b0532407410b802920861aacda24043801606da002c00b0ab214440188041001e05ac05b809d025a010c0028f611cfe3d0c9348127055e0c9a002c05b008612b40058d55000a3b62021c00b0062010405e8f0319e23e1a005c041001e05ac2ac804300fe002c37b800700e252a47c2400b8ab205ac0078041008601fcbab80b704a2018c05f800b1f063db414a8f42817f3c0ca548f8681731d5c2a780a50cf216e2052c54f0f62125a045c7590d8618c203fd7570532509418293fb0c5a4f2c0c984d7099e1364ab79b010dea59741e384e7099205843fc872e808705ac0079a33001e05acd9980b70085018e7808189227101060318041001e407403f8007060a411203fc16b2eae410c7548559208e0944a59902880c705ac0079969016e05eca128043a08a001c00f404182d6003c04e84310082001200fd045208e) (ReplayFast.packedGroup 6 0x3ac0048005010a12d44d780a100d61194aee81e105e25852004c005053e03ac03d80a133ba002425a809b02e6136414a409b810a02e400289af0e5e0e9c532809b085202bc1959b1b2c4e005401184490342088410f83c9054603e49d241a1810a02e40028015089226bc15482a113ea0a741e489c10d7203e400381a0855302143be82fb13960a2c9b1857714010a7e05c80eb00f60284cee800908362d2c1e08291078a242c14c81eb052a136418a8b09043a48120f5c00508ca57748f8962e81d7001405c80a1001203ac232978d2bba58bc2c9870d23e22d2c13d40eb810a001405c804300f60284cee8009096a0a5426c821105320c54083842901d648141508b0881d702e40428299020e10740758b4b317601545929b31043a07accb396e105c6559460e8d4f045d041e1f883f5020e505214cc0b9065a0cc420e4295817201ec05099dd264611141358053025a08d482180f315390a2612b9042846b0a944a480b90fe2410cbaa86fa83e727dc0b8894882ef578c82140df95e62bd43368af08143028406f4137ae4207fa075c7550d82689a050c005001212d42f0808525e5002600480310142014c26b84448143176c05040df89ae1102004c0b9006267740f98009164a591c9ba826b025a037c0c88b8b20863aa4079813714f62c5cd668b0e81bf021405c8031263e52144db818f079a0f2c90290431d5203cc54c8bc301be2f2a004c085260e001405980850172001401899dd03e610f4050850d0a0a5d7c00e84b5001205dc20d8b4b22b60a4414580eb046a0a2405c82852d1a0fea11ac271046903ae05c8177083603ac148c2fb02e61ae41e286ec81d702e40bb8b4b22b6106c0048031014203ac144d6e1077a059c15040eb8172001404284b5006267740f9843d01421434145817708360024282975f09ea007411a80eb050a5a34cff4285979a2f544078bd2846b02e43e8920482ef0214002803133ba07cc050850d2ebe12d40bb827105f60a2c26c821082ef0024cee81f308ca13d40bb80b9208636cc6c785d708220a120bbc0b9006e00c4075823502e2555c41d91b30512175c20898db02ee2d4c23a8f84851300dc29d8a370ad6204c95e9042846b00c4b7c8234850b095c5f94235811e20e44169043264243e2075c0b9006e00c41a3808f107646cc84180b9010a00c42eb94cf2cb228dc2999a291e9500260028085017200c4cee81f308ca10f4050850d0a0a5d7c00e84b504d60024075848b046a0a2c136835705121d6caaa8211248209ea004c0b9000a677436685c1363609ac0f98465003a12d4144875b02be555411b8c5d000e136414280ab0e360022142c005331602ba050c12d00f62e2c0c880a11d5104de05c904304d6136409b41f381720214cee803123be4c8c222844104d6014cbaf930720862e2c0f942818b2a5cdc1f3427faed24bea13dc37d04f6203c404881519d909ee13d880d102634ca13dcce9100a33aa0d8c0b9299a06c2139cc532d72315a133cc5918ae20146294147810a04ec0a3949f0eb5097e05c82a084b753348f8425981721024335825700f6096413593fb35e604b412d894909b22b5212dc10b04f2342441c882d0e0909662048bf108ca04b454d8949024e09e46848ee484a702e401b8fff1e6663149909755208e20ac8228303106e61548064251800a003432395068483001404284b50bb6151400141c982ae0722117cb851701033e06798de820f1afc083422d8ba23f3a114c3e10009089e1979474844b14d4207419d800a15440da94c3033a0b4210bd80500090846da982111026203c671421199ca20546964029806e00a20d8c005065e0ccc0d88310840742f40b78dbe80830c5c02041fb96422df40fd8b3e84030ebc3b041ff983a410a0d1c62d0c3e09aa0c4c4d909ae04b45c5819101423bec2eb8b708143049c05041819f9a6404ca18fea82a30a849028b0a82432bbc576880715a504360c383d080e701ec01c80050062033405c84450882494400a94cd047100e601880b900e604340028551036a05441908038821b00140da978d00e64a9c32c83f6819b00142a8815f036a12fc2e181032986600a039c00500d60484bc64039810a00140188551097e00e40fc84db131254740c494c3034614b201cc005007204b42c985c500e63bec09398d480e702e4288812d00e635cc3f88ae280e7556441d92d302e20474c2040399b4636cca658d488063021400280b9137a05ac0668031007206d42a882c9097e057c081811b02a20da4a17996f030201cc096871d13121c2c26b8adc80e7049c3f882a503fe252201cc085000a154401c978d09ae1c744c44039800a01acb828120806300140da84bf015e0084cb7816b0166019c00a9807254e03344de810d0062065c1b4817b24c21f9c12c962709b649443b780fe8063001425f9807036a02bc010996f021a054c0b580b300b2008c00a89bd01721544a17836b076e04b418880312a3a171410092052da600bcc2d82450406350c4a4803900e620bc96998c11b1d080e01b93dd0fe209f41524201800a05aca8e84db09ae31520ffd8db1df500c600281b5097e1544c03836b062205ac057802132de0edc0af86bf016601a40118015254e26f405c80311312135c26d87210cca5b4c9028c548063021400281b5097e02bc03392a70a5a))) (q (ReplayFast.packedGroup 6 0xaae2a080048487090c00242a9a9220012151d62f00090a8605c94cc853f4ce4002429da8f2001214ad80700090a3e04289b285074a9c002427faf4e001213bc0850e3909ceb51800484df02144d7426d810a4f8a135c085133d09a605c891c836706cc002426781724272131c0b90e81030e05c80c284c3457c00240af815e0012054c0a9000901a6034800480cf019c002425b89820012125c0b9212108d605c9088843f02e484b41f3817241920f7c0b91b2107ae05c8ebc83c3021424b41bb81721d120dcc0b9059906d605c8f4a834302e47a14193817210520a7c0b90835051e05c841c828b02e4151412181720a7208cc0b90231043605c826c81f302e413440f5817209aa079c0b91f7103c605c8fbc8067021401940eb836a0012070c1bb0009037e0dc8004814f029c00240ab81560012056c0ad000901ae25d8004807701ac002401980f65d5c00c8d6b003201ec01d99d51b6500ee06f80190016093413b80030bf601ec4a4981d0076221c444886d2df9037e00c807b0006187c6dc40198006187c00c80df33aa44aa06fc0190006187cbab8fe50006187c1528037001617ec1268275256e007641e975b107100660059757000617ec98a883d1076222c969801933ba171400e80df035e1044b6a40df9a4a3a540b498c0816727dc6928fde803b675481f4019800617ec00581d70032675489640198016000c2fd81d72eae04746928fe6801702e4001861f21120064005807b00065d5c2fd803533ba1784042800501725d5c00185fb00f6002c00c80350c4612d430f828b003a03d415092050fe204b44418ab4806b02e47de8d9721260a0c0b8845a803302e4005846b003266fc398908a8033001405c8085001602cc03d80030c46184cbab85fb096a00647de8d970506566c99b883d092e4a2c35586d08033001405c8085016611ac03d80030c3e188c30997570bf612d4b51933705c6125c22186ab25e20a849028019006a363c04684f3107a14bc945832f06662d2c36a879308521ef4627400b801602ce05c80030c3e4222005c0b900f6363c05c86ad08d6000c2fd97570c3e01ec005807323de02cc41e928b31721b42059c0b92b364a4c746407381723644848824b1f71002e05c80030c3e17ec01280372aae20f494599052111002600284652c5e00dc00185fb011a20f48de928b054e1b4495386ab0a1e057a001c1590166000c22280531d51000e00480032086002c0398465205102ce05980090006410c0058073006e035c09380df08ca01e40f790f881bf02e40968003264609ac54e40b381664d8c75440b3817200149b1812d0016000c8218009024e02cc1359323164a00b426c95b704de037a059d363025a2a8c26c8a9c80e700dc8c690468017001405c8003208602cc00480f304ae4c8c6c7908b029e00dca5993691d7623249b183e88007021400280b908d65d5cd718015096a01cc0578053025a00d400c84410166002400181050016140428380f101f21ef44d785750af6125cabd86ab0fc61f5c2f982a1240a1a940708cf301d503e60428005017211ac2209ae3002a12d403980af000602ccbab8019006a014c0048105001603c428385010242043407c92050e6e1bd2090c005017211ac220800b0a0e1404bab80b305421cdca099588821b021400284b50276020c0a383f906d2043426d98d281f302e4627841b1aa66bf411340f1810a02e493d97e306b60cac113848d2a86481415080f135fa553c4e5857d04cd03c624695430d5604b41b4848f02861ef407080eb95522adc4068aae81c30a9495189488017001425a800900066b8c029846b08821784abd80eb0015026e090809b15fa204c56c409b900a203456b400b800a021423580030bc212d4220957b009a00240829ae3002a01cc0578053025a02cc04d800b03220514511409b8bc207ccd1f8aef03260c72005c085000a12d4235844100061784abd804d0b260024082837e80070014d718015096a01cc057805308d611040598009037208e40dd80e1083e67840c88b8b0ff6000c26d800b021a19a419697e322c5000e002808533c212d4abd8593009a0dfc3bb94bb0136000a026c0850099038600280b935c6005425a8073015e06e423584412eae02cc00482410bb666fc00685b524a203c4abd86530d0204fc90282a10b0209ca039c005010a002425a80ab00e60384b6880a5338d03860028085096a11ac039844101f203840d084db0ade527c08641a1800a03e4055846b08825cf425a80092eae02ccabd80b9054e4814150828f2081038623584410012455c086873709b6038419682332fc61a92070c005010a02e425a846b00e61104283850101566b8c02980192eae02cc004875b139a04ec4d798bd0542053407082cc81f302e400494cd03d501ce03985e1000a01ccd71805308d61104bab8009096a55ec2c980f901d71ddc07540f9800a02e4cf080f93572455c13f86a481f302e412d4073800a6b8c029846b0882678420f80ab2eae02cc00484b500e606445c599c70342164c2df85bd01f252ec1bf41a1800a02e4cf084db021a455cb1794bb04fe1aa2086c6a30d3e0d7cbf140f989d25594b2e40eb810a098a050c0850286043204dc4e9266e144a004c0b900f60284cee800933be5d7c25791cd04c2183c11a844109b248141508ab08013) (q (ReplayFast.packedGroup 6 0x694c05780ed0482016409f92ab02a620ac15c98e104150db60a782c086c71d6435d861106c61e7a136c14f0fa60dba0c9c67d06da05ac04e846904da0c7c33486bd065a0cc40c9836f8ff60b021b6c6510d76003433e87550ff21bb40b5809d05b6053c3974363aaaa04821a9d2f102bd068e04e82e903460cc4332434b88460b221a1d3db01d9041e08383f3064d0cf6137810e83bb07740af430380fe03b4181827d01690c0e11a96e901d904ee09d808285df0e7c34a95ac83a3074416c8ba68597325449c8ce2822f045c0ecc3610261073638d869e80e307340388a9303a22b6a0e6c12300e207640e68bb885871a2416141bf98fe06fc66442c3846e0d7c08642c189b2135c39742bd98a231344048c48855b06e4057429b8d4a1364350428f85f21b8c10e40098a8a176c00680030c8e6d1c072948528fe0024371879e843700342ed818f043619c2146c0eb11410a26196832b037103b60ac80ec84e76a6431f4113a7b6044a03ec17100f9090e12184a884d3121c223426784b62932071c73701c5022e2ed808a84b31bac23b4257aefa4cca0d4c2d90351031e06382c8827f176c09f401f8912007a02fc36b00bd094e1b18470845f0dfc11741078662041a05fc171017d086e00183da808b6404022414184b60502106d2bd016905560aa92ec84171adc02a4207a7be02d20f9d32d0169002636f8008833b067491b41eb8aea134a0f2c25b2829075e12d9b68836f631405a41af8c0205aa0d3c25b0e45068e12d8728832f096c38f416f800216fa052c0010149054601d95a8827b03acad9412f84ae02d2035c03b00d6118a08cc07b05dd03c6181834302d207aa05cc5e10e5d00d602a826701e2182401a407daab220ec8d9883500fa06dc1469752816712449ff941281334f9c1144063a2de1db425197eb027a113c2f587a7114501560f98003023101262348272805b05ccad04019832e065402882ac80170aa42de40098bde3202001c1590016000c14480b4800702d400590430012000c04e804902a2006421d87810a02015400580030bf63c041f68fe5058200b403140558c2e0a3a00cc0490012000c2fd80550c5a0264bca811d2dea3e9401b82750031026600180b9025a053c04c8259361d026618e814f153501560248151006e0a9402a889b1da242dc0488409107a20e441d888b105a4b4c16f932103b60a9c87f81990505015602481510012000c2fd809900aa18bc30d844301664cdc26b858481670154b30818504a643fa04ccfe507da3c02024c009057a02cc00485090006027402486170c524cdc9ff828e80930024005804923de022426c812e80a7055cdaf404980121424ced80530112000c316809900924a6cc2681a302ae05bc7ac97551ea1068e44d82b900c213948544049800618b4029800b013a684c134829b06a601240a2821a8133000c316800923de1424029809d040e083410598f92c7e02640c596272c5664dc44d8bc7171a13640e880648167002428499db00a6000c05981a3067a653c106963e83470af400440b380060274ced81a303c217bc059850900161674a4e94850a51068e2a2834a816714248f78003013a0be426b85828013000c04e80090c5a068c23282b1054602cc02999d90a0a0b2c2958439058502ce00481a7000618b42fd80b2834f069c01b955710764b4c0b881a30006002431681d7035e61020ebc0030c5a185ccec84a509ea025c0148fe0834f068c23282a30562002400185fb013a09d41f6886f03ca3aa402999d90586141416541a38016410c01b81a3124a20ac41b9557207d068e87c8003001218b401b9557107a222c7e9827530390026822827d03465d5400490288347002c821415182a209f4baa80091dc9054698a8839105a603a093d315003b46e4c0e4019803a2132005c1590016000c30f86230bf602740a88d25024e411475481d70032069c28290470a664bc40f04151aeae3e9200cc01902b2002c13a80030bf609346928127006e555c41d91b3107a222c0b88ea9034e13d42b381d905cd02e605c81a2818b02e40a84085810a0e9a002c0c5000904ee042813a830f02140c340e78172039a0bac0b902e9003e05c800e8207040c00240c1817203020afc15f0009020e041800482f705ec00240e3810a038a006c00d000905860428160805b00b40024097810a025c00240e581ca0012045c0850115029604280a4803f021400f436bb2de0012145c0850515034606880048477021411d4363810a13521a4c0b91aa50d1e05c84de868702e41c1429b810a0a6a11cc2390009045605c811480930214024405d80ba00120a0c085028104160428104867b021450f433b810a0e02194c0b914c500ae0158004864f611c00240ef81de0012192c3fd00090c8e05c839c864327fc002431f8c72001218ec0b913c50c6604289f0862b021421442c5858a0012189c98f00090b061608004862302e4b62430b93120012184c46100090c160429326860702e44ce42ff81722d2a17cc08513a10bce04289ce85df02e490242eb810a16da174c31100090b8e05c918485b702144e342d5810a18c2169c08513850b3e05c8996859b02e4d4942cb810a51aa088c08502210b264e080048587021422c42bd810a689215dd73f00090adea8e8004856702142d442b1af1a0012157c085136d) (ReplayFast.packedGroup 6 0x436a029c00d000a0c0c029816b000640740478835006e018441c91e3118e035c0b58559086a1e6404d84f51e424c7c0318fe0801b014c002830300b600f400680b502b6055c7b693db1e42026e058960c801b003405a404580a605ac050809b0089028623482b10ca601240fa8292808b05ac23482b10ca61964024809d007604ec0298003000a032c15583cf07aa03dc18b927b038603e426d98e4801b05ac04e803b0276016c0298005060601ec001800d01360114024846905460ac4065865307aa1f5c27681dc813705ac04e803b0276014c18d9af900a20f3c1eb87d70b8e05440654045800a04cccff80f5179e01140ab8d70801b0274002800d0bb606bc19d84f50bde17dc2f99915056211a492d99ff1ae203d45e7405b82d6000c7b0816b00f65bca029c05b02d601ec02980ec80b70014181814f063a2c9a007c00f151a072c557400f838e07545d1400989b2030a002c005001205ac39b807f01da003c82181b72051003e0028173208d0026002816b09b20a8c158800502d61cdc0078003013a01fc0b9805b001a151404b800903f21b7436d8717155602ec10d828306620a64050405b85460ac4002816b0e6e003c0b9805b0506143cb3380e480b756d41509404801f136c002c15b016a05ac04e800f0fbe016ccdf80b3000a04148f5809b23b61e5c14481be8137036404d82a3001e1f7c059816b337e0274002810523d649ec001807f03ee04fc09897e30f2602dcbbf96170ea60cc430380d500ae034209fc2a302d6037404e800f0fbe0cac3c68289027e02bc01091c3030e0f4c2be857309e6504c0af413f865605accdf809d001e1f7c0e08143091a1b840c940b7816e1e4a06cc09b0546003c3ef80b302d666fc04e8005020a47ac19783350f2e1e4c0fb80b781f2095a04dc16b337e02cc002809d013614bca518067054202ba04dc16b001e1f7c05999bf013a001408291eb022e49ec001807f056203640fb8653016e0aac04d805681b3697cccd8796800b05ac00787df063e183c00240b382d666fc00782ff01660364164831f04a6151c08ac52b054503660b580b332a666fc04e800f0fbe041436540b382d60a6417f99bf001e1f7c37686f50086124435d8979349e2b7c151866908ae243c821405b82d6000c00787df09ae016c157948504a20904d658915031e084202dc00f0fbe05ac26b80d9325a02d4001809d0166041408a81f700b60bfc8ad80cb027e063c30e81b3161209d47cf41b3831e05ac001800f0fbe1b841de897902be162c0038218831f003c3ef86ed0dea12444bc8586827f003c3ef869106b65f8cbf9405ba3d6058c34e805b049a08b208ac16b013a135c0598105001e64b400187df053a032c8f591c52ebe5fca065c2ff029a63f405740b382d6000c00787df0d720b240168043063e183c18386f104ce084432d8979266e1e040e1409b801e191cb0b401b80064072007c16b001e000c03d801b0bb600341578097337e521414981b30c8e04fc0c7829d0472671c185401b8036053c04d800f0f2e001200dc09b00f60274007832d06560c5400d84d701661bc4164815f1556082c1af91c515c2410a059c14f0eca0ca200dc09b00f6003c06e80b3003659c2059c32d065e000c164815f0b062aac8f8806b08e5026e09f831f00f6003cadc809b01960ca430e867b11ce1e4c158815f065e14bc08a86470165032e09f831f2b72026c93d800f0c42598c37886ed04e21af40e2824504ca097410782052fc64b7c0a98111022a02d406e85c5063a053c03d809d08560dd407f80cb066e077c0478d7e83bf20f441d888b25a60b7c0ef82a7071d044608885c0838b003c31086ed0d7604fc93d831f08321a8c08a80510c8e08ec07f811705450456096811d0229026e09f814f001e135c34897f30dda191cd67811d013506ce00185db290a0a4c3239acb056e063a0c9c32d06be05743514005813a07148f5840107fe00143fa82830d720b24134804280371bc4090400f82d6006c3ec809d000603740a7800f027e0b0414e82d3015e513c1578492801f006c06e807b013a1f6493d972124a61a1cda38363016a0c1499b86e3051e03b40c9840b04f2003a0c9c0b5000642a47e193db2141006e0ff81930ae20b242bf87d902d602740af82f9029e1aec371801b23165c84196832b06be0da40d9828309ae5dea0ffc1930ae20b242bf816b013a057c17c814f0dc60a2496f801a8327176c0b5401ba78a0bec082801b0afe1cba00dc13f0326084c9e282fb0fb21f4c00d81ff289602ba00dc289054204c4136821d269a4ff4916801b01f663ec3e8426d84660432109c0692b5a216c1a8810c83ff04fc17d86ef278a1f6405781b3201a0e24916948b0c0e2aac08681fe83670ad41134193a78a0bec082872f027e4f1407a956f0fa617942bf807b09ae578c7f1900d0646064c1c491f506e64f84a6981b3004202ba0c9d95b08563574594413f827e05ac04e8003013e01eccdf831f0326124435d826d0af60be4371857f0d52115c3cf82a30a4a29a42e08b11310a084c1558c5f01fa015a109c14f04ca084c1c4900c842748b410980fa84db04fc0b5831f337e0014105c14f23d5064e04e82db3696057a09fc16b09ae053c108831f04da1f643e9819300f60d8c18f8003013a0c1499b86df0d4209141b699c70802)))) (q (q (ReplayFast.packedGroup 6 0x1ec001814f060604cc09c807d00825f440be87311182031203ecee100fa3bb209ccf731ed201f6aac883923c600a401b84f727b601f421b4041829e50bc020827282670274095c03b064103ce0a6828280e703cc125860900e50446c48816b00f600e4088812589b60024050801682230014c4880390bc2009e050802681830fd407340ad800a0304bde80ac81b700146e49143019f05c409c40ad8182021401c80cf0d95021605685ad0109033e26b816a81830d241ac834f0072033c097811101b604941a4834f01561014060880f190a32a40de8c6903aa05d2060c349069e34b40a78379080a32ac19f9223018104961f980ad02d613640928127824e20144078d12824f34444048d1481b7036c67c8d1d00fe002206dc0db009605aa06dc80301b6009c0c1816a81b70d241a78359025e044419c83f3015a02ac0a78379068a0bac6508c83037a08ac6318979075669ec65d80db062a0f8cb9885b5111e18cc68b4111815604445768abb158a2bac0de8803155e2bbc04a8ae882230fcc05680ab02222be44048af715fa04961a282ea822320144078af5157a2bec5648095037a2aca067c11100fe00141f9803901660d141a48359069e02b4061800309b2057c07386bf0d720c0c142897904be69ec18a80a5084a04f45c580fd2a32059c06791e8822300e4604887b180103de00280ed016a35b49ec90f881cb2da45a6881316bd00e601c816a81930d6c1a44039819200e407280f7022202d450180fb800a40fa07bc07b013a136c0b987130e621c24181815f126602d407480a701f6049407b945f04be6aca092c36108222fcc5c881cf153503ee05380b51266136426d99ff28be03dc1b0807081d303bc1a280ae81cb0324072805d09ae4c4c68688071a1d039606484db01f5032601c807b06b60b3c072834935320fbc15d83010042005401180e90922085c06440e9864e0d6c0f2873119c21d440d140c9800a03941f7835b05fe053c93d915b2fc65c8c07f825f03220f5a05bc6b90092697a03ac005220e438c6e080612a5200f492d960d27b64f644108835107209243b688c7105a4f94b37807508a6128cabe4039800a00e406484db09ae03a419583310bc21e5c07080b705066a64088c11f262500e600280e906560324bf184db09ae0cc4199807b013a04442f0927b03b21e4c3cb877504ae517cb1080390276064498983d306390446195809d029a0fcc057801500465c8a064c0e9066204440a683f507e60a0c04e80af002a008419583332fc6456c93d879301fe1d4c296800b01420322088c0e9065601ec04e811100ba041420083ff04fe5f8c1418021002a001405a832b066649ec0ec879301fe1d4c29680ed056e3a040c883d8822303a426c832b01ee044405a832b0666006ca618401082201c46668cc3198e33146568117359e04ac2eb85e90ece1e846608cbf01ae228a08fc4110169044619583310d02049433140e981ca03a404e80e700ba03ee26c801a81ef1a343ba8790803703dc666801b199d03de07b8cf9101a345207bc80712cd03a626d84d701ca03dc3c987970eea1a8c074823f037103a607280e881ef0a24074c4db09ae06fc05a40e7862a02943fd40e586b6051a06cd90b046903560d097d11d5103460b986b90632065c2f682fa81770014c9940b381d21852058c005365502860029a3e813700140a982ec80df175c037405d80ba058c409880d1a61023e6118c13101a085202ec16319ce2014672401b900a330a006c3c7029d001600d80b5001a054c002818d01da514441d92d310722154416883d111606140c583790822023c13e8127049a0954124811d007a5e0c0ed805d1eda066c0cf8ee502aa483cbb1877128ed001600280b500fe03b444d814f063a05ac0a28c4b09b2311a047c0052089022e13e92bc80c7194c158405b8d5a4a8a029c1572c066362022c021002a019c6a8813101f5003600d800d0a960014181815b008a014c2c24045801a152c0b580050606056c92d84f50b121ef42e28045025a00f404e848d0d560c3c00292a305490116002830302b6583441c882d001a05ac00183132586011426d84d700c65f44bbf805b01ce1f7409188eb03e6638c8214063800a0c0c029405ba9165714bbf4045801a0014181815b00a666ca006c16b00f603b40b5807b001a000c0228969000a0c0c01b808f1072215402d816b001a000c002830300c6022c4a38ed8811705ac0018f6080c705ac00190d680b705ac001931f09ea1d347544045800a0c0c0b5815b008a4c7c029c4f524b501160069041000a0c0cb06883923c600f40b58053236e410c02299791dca251c7b6404580920112029cf01128e3e12022c0450d5a072479940459f0e251c781400d82d601ec076816b00f60014006825f00a2051418d83030036583441e8835008a014c82184690142171c1514053ac1a20e441681f30246496c27a984c808b222c210816b00f60014006825f028a0c0c05a8053008a016c821405382d600140459045208e1ab479998b520810116974805135f20c6c0b5809d023e011402982f3309a63e4c6f81110441014e285856f06a5011604e833b0b15006e00d816a801b0014181800d00a601140ad808f107a222c82180b500b704bcc0e405382d601ec07680b520520014181816b0006014c12693db024e) (q (ReplayFast.packedGroup 6 0x52c90b401f800a002400392370f520b44a27819d08da09fcce383310076008400a8023016a05ac03d801f0eb21d443f086bb02be0acc02182d701a62b9ccff8667273a1b9443e81d117ed010e002800307920f3437483d9171607ac080401f800e48dc0b5807b0f52007c12f80398fb61b8c16a875a803f001c1688331246e09fc01d8669065605ac05a87a9338e00042368009003a1f6c3ad9a8d05aa0be436d801f33fe2f745e882d917ed007ebe48006803b00140018007338a56ac1818411178e0a6ccff4009800e002401582d0801305ac01c835106be091407a8009003e02d400e873700f619ac6bf955906f220f444584112daa0b2a01fc00500c60a8c5c4875a803b1cdc335837902b2007413a841105950076001801d000a583480f401f800a01ec0018245003e0a9c01a803f1ada01041708887106e49cc02190e32c1a3702021c209000d0106002807b1ada000c00387bd228a3fb46e181ab21c900fe03d8041008601ec00198db1b5a35d4304803e8087372c7fa84112ab209d440c404180f6010420882e5110e20dcaac8db88083001c3de841105ca221c939811930ed00d6002807b006a0104012823501b26442020c00500e6015200fc005000e130c004803906be0b0404e832d048a03d400f86850e5e0a2c3a8866905460bf4141403d94261e9200fc2c100f60ac407b807b01da027400387bd0606007c0f0853302c900e607a8009000e03e419a8331046208dc119816b013a01ec01c803d000a007c1818007048a03e404e807b046e1ef413781e1021e14cc16082b101da059407b401f800a007c003403d800e1f6c39b803d0dbe462c1609162807b027416b81e10eb2153404c403984be1b8c37587d50fb607849ce93e70eb61534114400986ae0a6407c4007800e00241ab8299029e051c01680f9007201fc4c98737018500e601c8009000e0d5c20283491a8a02d4122807f0606030c173809d0006221c44480af106e49cc416805900824aac03b803d1b55010600280b5262a0b1c9c58da5007a01da01cc009000e0d5c0a3802d1a8a0bd403f80c30e621c84344868b0d950026004816a804f009c130401b820a09fc0734009800e02d420880090072494c05a841119920026004809d000e136c26c801b198633344078ccb06be1a641368263005a0ba41a2826a80130274003800909b6136439b8173003600b407340098012001c01c86930dea0a5c07a869d199100e69898210805b0cc4195810c804f0a9c18182de801305ac002800900f606546ac8027063a2d5c26c80e4804f0c7400284d7001201ec6ac81951699002600280090bc2009a015c331065603e2004c005004e001c0b5800300f6135c146803129860334004835f05865f7c08b927b0f260ac43a9811b0a5a0dac19a801901f1009e002802702d601ec0bd402782d6009c003809d0056084418a810506620cac398810c805700ac34e869901b900ae1af91d1021a1d3c19887fc804f001c13d972f00b9001e0038039004e05ac015802d184a205460b84db184100b64088813096e307a015c03917f22fec4078bf709b62fca013c16b000e00e400480270422027426c802b020a039c199832b01c204c4038402b842204bcb844027800a02142f385e109ae136c2d282b3016a040c0df400984f647ac26d816a800f009c056800702d600ac26b816f0a9a12442de800905fe695c296819701e500ae003800900721b2a003c009004e05ac0568039000e0fd404e829901ce037400b82b3082e1c54007c6a72085001e013814f02d602741fa80e7015a003c13080210056005426b82e305fe0a6468280b5001201ec00180390082001c07f8153078613d4016839f06062f4412680ed072e3f2a020c00500f62e2c0c89a7a801f02b4013816b013a0fd40738017014a135c17180b5001201ec00182ff00721c6c38c82d5008262cc12180e30bf6097c1818bd1001e093407687991f9501060b58029800611ca00bc03b02820a0a004c0b5005205ac03d80ad0012136c01382ff053200e40208127002d010626d809d00720fd46828095014a672407382610e620e7c18199ff050900a60b584db004e0274056814f012e05cc39b80b5018200e40b780b30a9a67fc14b969f16f1009e0b5807b0072010cc488125004e010c05a989100720104056816b013a010c0a78029029a02bc0118021312201ec01c82972ce20e7cb528367077e026c1174027815a05ac014804331220a6401c8737029a0a0c99984d7004d010e002816b005201ec00180ad029e00e4164802d008605ccd6a830712f20eac14b822f00be2794025973b01e1017e02181730cfa1b2a025c02905926b5401c802d029e0a5c0b98041b3fe0202014c16b00f603b40028029029e02b40888303080a05ac05a86f700f6000c02090e32c1a20f4445804b220e4c24141404b8896081c03a4041800a449c0029315107a222cbcb82a704c20084202808b006e014c2e8904b1e6a1cc402f83c300c900a6202816b016a00e40148159006e0c0c046883b25a620f44458003013a175cc6d80cf260605c4874812902120104095910c8083636c2eb80370606023441c91e3105a20d44638061040e044c21a88ed009500a60b5807b01da02b4088816b080a556441d92d3107a222c2e49303024600a427a8171016a01bc01b805331b6) (ReplayFast.packedGroup 6 0xf240b5882700f600c402c830103ae02ac0318b8b018e03d4025803909ae301a031c00502a601ec003973b01fa0c4493882c10d52578c90b4059800a0b240a9825b000e03a4b89871b137a6a345c598f9273900c6002815300f6008400a80a702921daa00fc00902d601ec12f4011801205ac03d800102e6097a004c00502d601ec00482cd02e235fa004c16b0002002400f803100b2017c00882fb0d7202dc90a819680230014008800080bf001412d800702e60a2a02cc00504b6001c160805b0516136c1784031800a007c004816b0006000400387a90fc205cc16482fb0062003c26689e52e2619fc33e80b5013e1714022cc4b035230ba018c2fb059205cc00387a90a9a48ec07a8044803f00240a9816b00f60004003874f0efa1dfc3b983cf003e01640188a6480b3016c26d873101ea016405a405b8ec631b200fc00502a6096c5c5805f01050026002815302d601ec0008007078200245c5805b003e1df407e83590082017e01080150201016e002816b00f600245c580070782054c000817305920bec35c87d503ca0b8c0a380fd06ae13a491d804580962f4200fc0050023096c1458006801305ac00383af02a6000c000813d001e0194004877301921b22004c005000e00040b58003075e054c09e800f04b60024145400f85f6031c23384cc801300140b58003000e67141d78153027a242c09a829907820de43ae877d00120a7c19c835706b2003c6388c67187664e45eb400f801e00445568c3f0502316a008c641111e2244453894307ce2a9c5e28c43025e0d32007cbc3186230dc097894507cd002600383af02a604f44858135078205ac00083790402008415d804105c60ce4004800f154a071c5cd400f801e2ab40e38b9e801f190444788a707ce2e740e38aa680132e940e38ab6800305ac05a8009001e001c02280010822016a000c00f0012007c03d800100be018c6c185d10021018e13a80631f5200463f7801080c700142e885d71fd1017e00080070f7a018c13a805f0ba23fc2031c07b1b11017e00282751fe208947f6405b97e20f145e4400f800a003c0258001008a178404f404bb3fe02d2022c00700f6000426b84d9016a028420880ed19aa0f1c05d8b708073023c003400f800a01ec001809d003e002400399c500ca003c131803909ae0a2c3b982c1078a0a645848663329630747f180b5234609d46e34039801e002413187b30169003e00280650006001cce2809d003e002414587730536003c1608469053219a2007c0050012007c0008003000e67140078039013a0a2c3b9829b00ca01143348061053208f2022c0050006001cce2809d05161dcc007803b0082028411e4041813a017a01cc0050006001cce2809d05161dcc14d806509860cbc19681150cd100d6002807b03222e2c5ae400f800a027400384d7008100060028009000e00040b58003001e00e4ce28045009611a401a804189b60cf43544035800a05ac0038039003e01ec3de830b006a018c6b6804101da44ac01b805a80c705ac03d805d8bae001c3de80ed31b6103c29d8f8480970014032832d0002001c334833d05350116002803900ca05ac0018007338a0024007832d04c6198c09b8006807305ac0078001000e1f543ed803905f215343ad85ed008a00ec031806a808b001c01c86eb02d61f5436f800105f2153412787db0eb617c48e2804a8073001c3ed80450f1e05ac004801f001e01141ad8355000e1f6c3ea807b0e6e0a2401f80b500ba135c343830b0072034c030c005016a01ec00185d721f243541a18fde807300143ea8003079a00e41ec939d347663e45c5405d800a02d40b5873706c20d6c1aa832d0006001c35181930cd2464cd1d8411079a03f45608ea8807f11a401f9b46808b05ac004800f065a011402e829b0e6e464c354846902b901760b58045000e1f6c007832d0002017401d80610db613640af82a300c716c414480ae80c31bbca088aab0a4601aa02ec0b533fe05ac0228009003e003c19680070cce017460e859118362f447f183c103fa2f9202ec00502d6002400f800f065a199c05a99ff008a001c3ed87d500f6000426d86db09b20c2c16a8c050eb63f8c90b804b00460a2405791ed03320f1c1e080db163607ec37e8b0c801f001c8c5800f00f6097c022c007104e1ba43758060801f0014001801f0012001c0228023001e671402e91870536018c000805e80cb001417b800680bb462c003400f800e462c02280070faa1f6c0118001003e002400794130eb60b5c2f881ed016a504415499ff09b602bcd4c91ec801f007c004800705aa003c36d86df00c10116000804500ce0ccc19a80df05590116002807b0006000400f800700ba130c03283c7075e0a641a49a99027a0a0c0578303016214b4022800b1716135c5944065800e462c02e801f05820c0c05a8411188d018e160826302ed017600f8009000e1f6c02e86db0dbe504c007918b00c3007c00482c10d5205da007c0070db6124414c834902de0c2426b918b02ba105c007405d800e1f6c3ea800105aa057c16b875b241a012c01d80b500ba017e1a49a99015d0176003920d003e002416082a30b3e0166cff91ec8097001400387d5003e002405a99ff0096136c8bd85f90cce0a648f6404b800a021c03d80070dde307c2ab8c230b2220241e38c13163a))) (q (ReplayFast.packedGroup 6 0x43f382dd013a04bc0a7826f24561f943b9811f001a13641608cdd17ee091c8aa923f0ef20b2401d80e8801b00040a7812f17e233240028001000e02743f3826f0cd603d43f28773029e05cc37484db00120afa005c00502a635644c580511161000e28a8b58800300140068003000207c41bc8007001609c41e483cd001e043c0088013002a005c1258411166e2d641068938802f0054008800b04e2000c0098037012220ec8d992d3000e0ee41e683c9001a0de43de85d7017e14e4c04856d002e10440679841166e2d041f2935f0bb9005e0da813d043d00560028011001609c40018001002600dc048883b2366001c00787e10efa03ecc6d94cf32ca015427e80d4802700140088007001605ac1e6807f001a004c0f7841116ae13645a640138bae009420881a480230014001800100fe0044003800f0fc21df400997d114a9004e009816d00fe00446a14013800a01fc6c08011800a001c001800f0fc21df4000817102ae05a475597d11e69003e0b5809d04de001a005c005001a000c003800b0efe1f843d4800f00be0042007c00500060004003800b0efe1f8418187a90f561eb4007838d001a000c02d815f0375002e000800f2b5a001c0058015002648da00ac00500060c0c0b5809d001a001c137810f00b6136c05a84110579002e0028003060605ac04e8001001e08740068007002a09bc026810f00b6136c1858035322a4cd40f4835d23aa002a00ac0050036000c0b5807b013a000400795ad001a019400384c30f5256ac0d6827f0ff656b413f821d002a00741ae801722ea168413b80ae803b0b1408687130399006e002816b00f60274000800f043a0914ad6800d000e000c26b826f009a043c160801b01de567c00a801702460d7403c82a91062222c05a8411004d005e99a8017079e074c0759160802f001402781910aa209da00ac21d2b5a08c411999150472013c09d83ce802703bcacf400f82d6001400180070ef61f843d587ad02bd0036002800300ca001c261800107820f140b5809d001a0584ad6821d1a8a02ba006c00502d6027400383c50782000c03284c300020d241ab81610439000e0028003000e0ebc1e083c700020a5c3ea807f001a18b431086e52d3e003c12d801305920d2c083825909e213b405e82e32a320624151400f800a001c37286df02d602740af82d504b213a42f080a1019600c45b8400d800e000c1e08001052e011cad6804102d5000e0028001052e001c3ed87d500fe000c1a0862102d6027439b91930d7600fc1c6845709ae0b040ce801b00460bbcd9683cb0445000e0b5800300020a5c003809d001e0054372800d0d2624cc906825900da0e7c1448227015d003600386e50012003200ac001052e000c00480070fb60e4400784910dde136c26c82be801f000414b80030012027400387db05f2057c1c886db001b0b043794009813a001c91b82d1003600b442d806d05f1000e0028001052e001c051817305921ae417d806d017a00bc2f0832510fd0006003800102d6000c03d8009001a003c0b982c90d721f543ed8301032e02a400a801707920f3400e865101ea012c58e401d800a065c8c380070eb60c6427484f10066015c07e85e124e22d7200bc005002a0034000800f02e61ae40cb816b000e1f6c00182fb01a2119c33d80b8802b0014000800d001e05cc35c819702d6001c3ed8003078a0a4406884670cfa079a007c00d000205ac004807b000e003c398825f060600441e38b2a80230014181800704b60cf402d400f82d6001c00480b500f603d4cff8045001e0f342088b12801f001c0b5807b001203d405a99ff008a0c0cd59400d800a00040b58009016a01ec0018007001e1c6c00899c52b56097c1818411002a03d4cff80c5001a007200ac71b0e26012434f98b309ae01846a28c48802300040b58009016a003c38c8713000e5c4c05582c90a9a168400882d7104e0f34049918b06c2074a008c16b000202d40078713000e5c4c16485a101ba02ac00b8028801f001400a800902d601ec001800104b6001c00f8173059203a4010806700d200acacf832b00220f340078190805700140b986b9034e1f6c164800300ae26f42a69a8d0b5e569c2f686512b0a0a4407a8042803f001400a800902d601ec0018001000e6714ad5801f0e6200e417a802b2b3e013c04984d705661c5434f404f800a0eec14a8190807300040b5801f0e62001c00a800900720f1c1e2812d0606047453e401f801205ac03d800701ea67fc00f8039008b0f1c062401f800a67fc07a816b0006001cce2807b09b6097c1818bcd179e175c0c04015800a001c3d4816b0002096c00f84c300ca1f840d6877f008a02d402787310e1a09ac07a80e90042005408083cd0039013e0028007003e130c0b58065035a1ea43f0877f008a56ac004800104b600e412280f50092013c0be807b00ba03da027c007012603f48ba831100d202ba022c007078e0fd417180fc80730f641e683030b2e2f4200fc00902d601ec001800104b6001c0b982c90d72069c29980e90076008400a806700d202d400f800d079a0f2c23a84670ebe579c16b82f109d2171407f8123008a001400387bd009e0b3200fc01103d63542008c33701f20fd41ec400982d6000c0008007003e0b240f580050022000400f8009000e1bac3ed86b90772) (q (ReplayFast.packedGroup 4 0x2d4007883d1166002c859817904f25aa41b280cf02fe0664299815f30160e4a005c003001e20ec8d9815b000e1ef4c654003800a002489380050012001c000816b013a1f9c13787e50ee648ac0a782dd00261cdc0088003246e0b0422b4003800a05ac00380010fce0274137922b02b600dc04482fb04e20484046883b25a60014000816b02b60224003809d04de486c9d2800b03e21f943b9814f001a17440f181230032000c59b4013800a02d4000800702d602743f3826f274a486c915815b006e003404487bd217a080c2e8805304f2042c7c5883d107622cc48192d307460c34503828703c60d948a181991e0e048cb9d82fb00320482008c00502b602d40048007000205ac04e87e704de1f943b9922b029e1cdc0248469246e1aa4c15824509ca4302007d55902b500260ad80b50012224cb6a4009800a0024003800102d602743f3826f0fca1dcc90d814f001a056c0448fe30e6e0d1c64a8ce301ae00f4afd4009800a0004003816b013a1f9c13793a52436053c0ad8089001600240b989bd032a2d5a004c005000e00043f3816b013a09bc9d2921b02b6022400481950032021c2a881b10b820a3a004c005000205ac0ad8089000e02743f3826f24364e9400587e50ee6053c5ab87c90dd2136c0048b5c801b05ac002866b000e) (ReplayFast.packedGroup 0 0x831d000a056c044800700021f9c0b5809d029e09bc90d80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41478 : (runProg 6 (evenMask 217) (s41478,get4 s41478 0) p41478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h68 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u4 := (R (R (R (R (R Z6811 u21 21) u44 44) u68 68) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s41478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3263 u123 123),(R (R Z7572 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z906,Z4526,Z906,Z906⟩,⟨(R u91 Z1598 91),(R Z5375 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2553,(R (R Z7088 u44 44) u108 108),Z2553,Z2553⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3539,Z7663,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1113,Z4909,Z1113,Z1113⟩,⟨(R u37 Z1885 37),(R Z5550 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2678,Z7182,Z2678,Z2678⟩⟩,⟨⟨Z510,Z3749,(R (R Z7780 u44 44) u108 108),Z510⟩,⟨(R u72 Z1244 72),Z5058,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2148,(R Z5776 u36 36),Z2148,Z2148⟩,⟨(R Z2829 u56 56),(R (R Z7275 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z705,(R Z4152 u36 36),Z705,Z705⟩,⟨Z1504,(R Z5187 u56 56),Z1504,Z1504⟩,⟨Z2374,(R (R Z6965 u21 21) u85 85),Z2374,Z2374⟩,⟨(R u121 Z2980 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3322,(R (R Z7592 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z933,(R Z4564 u36 36),Z933,Z933⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5413 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2580,Z7109,Z2580,Z2580⟩⟩,⟨⟨(R Z322 u8 8),Z3577,(R (R Z7690 u44 44) u108 108),(R Z322 u8 8)⟩,⟨(R Z1144 u85 85),Z4946,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1962 37),(R Z5634 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2695,(R (R Z7216 u21 21) u85 85),Z2695,Z2695⟩⟩,⟨⟨(R u91 Z558 91),Z3810,Z7804,(R u91 Z558 91)⟩,⟨(R Z1355 u89 89),Z5087,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2195 u44 44) u59 59),Z5850,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2854,(R (R Z7313 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z728 16),(R Z4240 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1523,Z5214,Z1523,Z1523⟩,⟨Z2411,Z6988,Z2411,Z2411⟩,⟨(R u57 Z3112 57),(R (R Z7492 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),Z4652,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1759 u102 102),Z5447,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2598,Z7133,Z2598,Z2598⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z3637,Z7721,(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1182,Z4980,Z1182,Z1182⟩,⟨(R u101 Z2000 101),(R Z5709 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2740 101),Z7234,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z645,Z3858,Z7837,Z645⟩,⟨(R u27 Z1398 27),Z5127,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z6899,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z2907 u128 128),Z7334,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4308,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1539,(R Z5294 u56 56),Z1539,Z1539⟩,⟨Z2433,Z7024,Z2433,Z2433⟩,⟨(R u64 Z3161 64),Z7513,(R u64 Z3161 64),(R u64 Z3161 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3449,Z7643,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1026,Z4700,Z1026,Z1026⟩,⟨Z1815,Z5488,Z1815,Z1815⟩,⟨(R Z2641 u123 123),(R (R Z7156 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨Z478,Z3696,Z7755,Z478⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5020 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u57 Z2070 57),Z5745,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2786,Z7254,Z2786,Z2786⟩⟩,⟨⟨Z678,Z4052,Z678,Z678⟩,⟨(R u91 Z1430 91),(R Z5151 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,Z6930,Z2345,Z2345⟩,⟨(R u57 Z2948 57),(R (R Z7355 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4428,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1559 27),Z5345,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7050,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨(R Z3205 u128 128),(R (R Z7547 u44 44) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3270 64),(R (R Z7578 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z914,(R Z4538 u56 56),Z914,Z914⟩,⟨(R u16 Z1620 16),(R Z5379 u36 36),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2560,Z7092,Z2560,Z2560⟩⟩,⟨⟨Z247,Z3547,(R (R Z7670 u44 44) u108 108),Z247⟩,⟨Z1132,(R Z4917 u56 56),Z1132,Z1132⟩,⟨(R u101 Z1896 101),Z5591,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2682,Z7186,Z2682,Z2682⟩⟩,⟨⟨(R u27 Z518 27),Z3763,Z7785,(R u27 Z518 27)⟩,⟨Z1249,Z5070,Z1249,Z1249⟩,⟨Z2161,(R Z5782 u36 36),Z2161,Z2161⟩,⟨Z2834,Z7280,Z2834,Z2834⟩⟩,⟨⟨Z715,Z4168,Z715,Z715⟩,⟨Z1508,Z5191,Z1508,Z1508⟩,⟨(R Z2380 u102 102),(R (R Z6969 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3052,Z7383,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u65 Z29 65)⟩,⟨(R u27 Z938 27),(R Z4580 u36 36),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5417,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2584,Z7114,Z2584,Z2584⟩⟩,⟨⟨(R u72 Z332 72),Z3591,(R (R Z7698 u44 44) u108 108),(R u72 Z332 72)⟩,⟨Z1154,Z4955,Z1154,Z1154⟩,⟨(R u37 Z1972 37),(R Z5647 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2699,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2699,Z2699⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z3816,(R (R Z7819 u44 44) u108 108),(R u16 (R u4 Z582 4) 16)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5092 u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2217 u108 108) u123 123),(R Z5857 u56 56),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2858,Z7318,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z733 16),Z4256,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1527,Z5235,Z1527,Z1527⟩,⟨Z2416,Z6997,Z2416,Z2416⟩,⟨(R u121 Z3132 121),(R (R Z7496 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,(R (R Z7618 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R u4 Z995 4),(R Z4659 u56 56),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R Z1763 u102 102),Z5457,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2613,Z7139,Z2613,Z2613⟩⟩,⟨⟨(R Z429 u25 25),Z3644,Z7736,(R Z429 u25 25)⟩,⟨Z1194,Z4988,Z1194,Z1194⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5713 u36 36) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2760,Z7239,Z2760,Z2760⟩⟩,⟨⟨Z665,Z3862,Z7844,Z665⟩,⟨(R u27 Z1402 27),Z5135,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),(R (R Z6910 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2911 u128 128),Z7339,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u16 Z780 16),Z4348,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1544,(R Z5317 u36 36),Z1544,Z1544⟩,⟨(R u64 Z2438 64),Z7032,(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨(R u64 Z3173 64),Z7522,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3475,Z7647,(R u65 Z126 65)⟩,⟨(R Z1036 u68 68),(R Z4714 u56 56),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1850,(R Z5503 u56 56),Z1850,Z1850⟩,⟨(R Z2646 u123 123),Z7161,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z491,Z3712,Z7760,Z491⟩,⟨(R u72 Z1230 72),(R Z5038 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2096 121),Z5750,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2794,Z7260,Z2794,Z2794⟩⟩,⟨⟨(R u16 Z682 16),Z4076,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1470 u25 25),(R Z5155 u36 36),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2353 u38 38),Z6949,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2952 57),Z7359,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4448,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1570 27),(R Z5353 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),Z7057,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3209,Z7552,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3277 64),(R (R Z7583 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z922,Z4544,Z922,Z922⟩,⟨(R u64 (R u16 Z1626 16) 64),Z5397,(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨Z2568,(R (R Z7099 u21 21) u85 85),Z2568,Z2568⟩⟩,⟨⟨(R Z272 u38 38),Z3564,Z7675,(R Z272 u38 38)⟩,⟨Z1136,Z4926,Z1136,Z1136⟩,⟨(R u101 Z1901 101),Z5599,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2687,Z7205,Z2687,Z2687⟩⟩,⟨⟨(R u91 Z541 91),Z3780,Z7791,(R u91 Z541 91)⟩,⟨(R Z1330 u25 25),Z5076,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2165 u108 108),(R Z5786 u36 36),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2840,Z7287,Z2840,Z2840⟩⟩,⟨⟨(R Z719 u80 80),Z4180,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1512,Z5197,Z1512,Z1512⟩,⟨Z2389,Z6976,Z2389,Z2389⟩,⟨(R (R Z3100 u123 123) u128 128),Z7389,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3357,(R (R Z7602 u21 21) u85 85),(R u65 Z33 65)⟩,⟨(R u91 Z964 91),Z4600,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,Z5431,Z1712,Z1712⟩,⟨Z2588,Z7122,Z2588,Z2588⟩⟩,⟨⟨(R u72 Z382 72),Z3602,(R (R Z7712 u44 44) u108 108),(R u72 Z382 72)⟩,⟨Z1167,(R Z4962 u56 56),Z1167,Z1167⟩,⟨(R u101 Z1986 101),Z5660,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u37 Z2708 37),(R (R Z7224 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z3830,(R (R Z7824 u44 44) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1387 91),Z5108,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2222 u123 123),(R Z5871 u56 56),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2891,(R (R Z7324 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z761,(R Z4276 u36 36),Z761,Z761⟩,⟨Z1531,Z5255,Z1531,Z1531⟩,⟨Z2421,(R (R Z7009 u44 44) u108 108),Z2421,Z2421⟩,⟨(R u121 Z3142 121),Z7502,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R (R Z7623 u21 21) u85 85),(R u65 Z69 65)⟩,⟨(R u4 Z1003 4),Z4666,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R Z1788 u36 36),Z5463,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2621,Z7143,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z443 65),Z3661,Z7743,(R u65 Z443 65)⟩,⟨(R Z1198 u85 85),Z5003,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u72 Z2046 72),Z5730,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7245,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z670,Z3868,Z670,Z670⟩,⟨(R u91 Z1422 91),Z5140,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2317 101),Z6918,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2932 121),Z7344,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4380,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1548,(R Z5323 u56 56),Z1548,Z1548⟩,⟨(R u64 (R u16 Z2445 16) 64),(R (R Z7040 u21 21) u85 85),(R u64 (R u16 Z2445 16) 64),(R u64 (R u16 Z2445 16) 64)⟩,⟨Z3183,Z7529,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3495,(R (R Z7653 u44 44) u108 108),(R Z139 u68 68)⟩,⟨Z1095,Z4724,Z1095,Z1095⟩,⟨(R Z1867 u68 68),Z5507,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2656,Z7168,Z2656,Z2656⟩⟩,⟨⟨Z500,Z3719,Z7766,Z500⟩,⟨Z1234,(R Z5043 u56 56),Z1234,Z1234⟩,⟨(R u121 Z2109 121),(R Z5760 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2803 u102 102),(R (R Z7265 u44 44) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4108 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5174 u56 56),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2358,Z6955,Z2358,Z2358⟩,⟨(R u57 Z2956 57),Z7366,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z883,Z4472,Z883,Z883⟩,⟨(R u91 Z1584 91),(R Z5363 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u64 Z3220 64),Z7559,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R Z3289 u56 56) 64),(R (R Z7588 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z929,Z4552,Z929,Z929⟩,⟨(R (R Z1655 u80 80) u128 128),Z5402,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2574,(R (R Z7103 u21 21) u85 85),Z2574,Z2574⟩⟩,⟨⟨Z290,Z3570,Z7682,Z290⟩,⟨Z1140,Z4937,Z1140,Z1140⟩,⟨Z1958,Z5606,Z1958,Z1958⟩,⟨Z2691,Z7210,Z2691,Z2691⟩⟩,⟨⟨(R u91 Z550 91),Z3791,(R (R Z7798 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1347,Z5081,Z1347,Z1347⟩,⟨(R Z2169 u108 108),(R Z5843 u56 56),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2847,Z7308,Z2847,Z2847⟩⟩,⟨⟨Z724,Z4212,Z724,Z724⟩,⟨Z1516,Z5208,Z1516,Z1516⟩,⟨Z2404,Z6982,Z2404,Z2404⟩,⟨Z3105,Z7395,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3375,(R (R Z7607 u21 21) u85 85),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z973 91),Z4616,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z5441,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2592,Z7129,Z2592,Z2592⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z3620,(R (R Z7716 u44 44) u108 108),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1173,Z4970,Z1173,Z1173⟩,⟨(R u101 Z1996 101),Z5688,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2729 101),Z7230,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z639,Z3839,(R (R Z7830 u44 44) u108 108),Z639⟩,⟨Z1394,Z5120,Z1394,Z1394⟩,⟨(R u37 Z2284 37),(R (R Z6888 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2898,(R (R Z7328 u21 21) u85 85),Z2898,Z2898⟩⟩,⟨⟨Z768,(R Z4297 u56 56),Z768,Z768⟩,⟨Z1535,(R Z5270 u36 36),Z1535,Z1535⟩,⟨Z2429,(R (R Z7019 u44 44) u108 108),Z2429,Z2429⟩,⟨(R u121 Z3150 121),Z7506,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z88,Z3420,(R (R Z7628 u21 21) u85 85),Z88⟩,⟨Z1011,(R Z4680 u56 56),Z1011,Z1011⟩,⟨Z1811,(R Z5472 u36 36),Z1811,Z1811⟩,⟨Z2630,(R (R Z7152 u44 44) u108 108),Z2630,Z2630⟩⟩,⟨⟨Z463,Z3690,(R (R Z7750 u44 44) u108 108),Z463⟩,⟨Z1203,Z5011,Z1203,Z1203⟩,⟨(R u72 Z2056 72),Z5736,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2780,(R (R Z7250 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z674 16),Z3881,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1426 91),Z5145,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,Z6926,Z2329,Z2329⟩,⟨(R u121 Z2942 121),Z7350,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4408 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1552,Z5328,Z1552,Z1552⟩,⟨(R u64 (R u16 Z2455 16) 64),Z7045,(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩,⟨Z3201,Z7537,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z3514,Z7658,(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨Z1109,Z4904,Z1109,Z1109⟩,⟨(R u37 Z1878 37),Z5529,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2674,Z7178,Z2674,Z2674⟩⟩,⟨⟨Z506,Z3742,(R (R Z7776 u44 44) u108 108),Z506⟩,⟨(R u72 Z1239 72),Z5054,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2126,(R Z5772 u36 36),Z2126,Z2126⟩,⟨Z2819,Z7269,Z2819,Z2819⟩⟩,⟨⟨Z691,Z4136,Z691,Z691⟩,⟨Z1500,Z5178,Z1500,Z1500⟩,⟨Z2365,(R (R Z6960 u21 21) u85 85),Z2365,Z2365⟩,⟨(R u121 Z2976 121),Z7372,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z896,Z4504,Z896,Z896⟩,⟨(R u91 Z1591 91),Z5370,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2537,(R (R Z7082 u21 21) u85 85),Z2537,Z2537⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R Z7568 u21 21) u85 85),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3265 64),(R (R Z7573 u21 21) u85 85),(R u1 Z4 1)⟩,⟨Z907,Z4528,Z907,Z907⟩,⟨Z1603,(R Z5376 u36 36),Z1603,Z1603⟩,⟨Z2554,Z7089,Z2554,Z2554⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3540,(R (R Z7667 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1114,Z4910,Z1114,Z1114⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5568 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2679,Z7183,Z2679,Z2679⟩⟩,⟨⟨Z511,Z3750,Z7782,Z511⟩,⟨Z1245,Z5061,Z1245,Z1245⟩,⟨Z2150,(R Z5778 u36 36),Z2150,Z2150⟩,⟨(R Z2830 u56 56),(R (R Z7276 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z706,Z4156,Z706,Z706⟩,⟨Z1505,(R Z5188 u56 56),Z1505,Z1505⟩,⟨(R Z2376 u102 102),(R (R Z6966 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2981 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,(R (R Z7593 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z934,(R Z4568 u36 36),Z934,Z934⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5414 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2581,(R (R Z7111 u44 44) u108 108),Z2581,Z2581⟩⟩,⟨⟨(R Z323 u8 8),Z3578,Z7691,(R Z323 u8 8)⟩,⟨(R Z1145 u85 85),(R Z4948 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1969 37),Z5635,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2696,(R (R Z7217 u21 21) u85 85),Z2696,Z2696⟩⟩,⟨⟨Z565,Z3811,Z7810,Z565⟩,⟨(R Z1356 u89 89),Z5089,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2207,Z5851,Z2207,Z2207⟩,⟨Z2855,Z7314,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z729 16),Z4244,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1524,Z5215,Z1524,Z1524⟩,⟨Z2412,(R (R Z6994 u44 44) u108 108),Z2412,Z2412⟩,⟨(R u57 Z3117 57),(R (R Z7493 u21 21) u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3384,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u1 Z42 1)⟩,⟨Z985,Z4656,Z985,Z985⟩,⟨(R Z1760 u102 102),Z5451,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2600,Z7134,Z2600,Z2600⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z3639,Z7728,(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1183,Z4983,Z1183,Z1183⟩,⟨Z2011,(R Z5710 u36 36),Z2011,Z2011⟩,⟨(R Z2748 u85 85),Z7235,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z647,Z3859,Z7838,Z647⟩,⟨(R u27 Z1399 27),Z5131,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),(R (R Z6904 u21 21) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2908,(R (R Z7336 u44 44) u108 108),Z2908,Z2908⟩⟩,⟨⟨(R Z774 u80 80),Z4320,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1540,Z5314,Z1540,Z1540⟩,⟨Z2434,Z7025,Z2434,Z2434⟩,⟨Z3166,(R (R Z7515 u44 44) u108 108),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3469,Z7644,(R u1 Z99 1)⟩,⟨Z1028,Z4704,Z1028,Z1028⟩,⟨Z1817,(R Z5490 u56 56),Z1817,Z1817⟩,⟨(R Z2642 u123 123),Z7158,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z480,Z3707,Z7756,Z480⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5025 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2074 57),(R Z5747 u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2788,Z7255,Z2788,Z2788⟩⟩,⟨⟨Z679,Z4060,Z679,Z679⟩,⟨Z1446,(R Z5152 u36 36),Z1446,Z1446⟩,⟨Z2348,(R (R Z6946 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u57 Z2949 57),Z7356,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4432 u36 36),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1564 27),Z5346,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7051,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨(R Z3206 u128 128),(R (R Z7548 u44 44) u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3271 64),(R (R Z7579 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z916,(R Z4539 u56 56),Z916,Z916⟩,⟨(R u64 Z1621 64),(R Z5380 u36 36),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2561,(R (R Z7096 u21 21) u85 85),Z2561,Z2561⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3550,(R (R Z7671 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨Z1133,Z4918,Z1133,Z1133⟩,⟨(R u101 Z1897 101),(R Z5594 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2683,(R (R Z7202 u21 21) u85 85),Z2683,Z2683⟩⟩,⟨⟨(R u27 Z522 27),Z3775,Z7787,(R u27 Z522 27)⟩,⟨Z1307,Z5073,Z1307,Z1307⟩,⟨Z2162,(R (R Z5783 u36 36) u56 56),Z2162,Z2162⟩,⟨Z2836,Z7283,Z2836,Z2836⟩⟩,⟨⟨Z716,Z4172,Z716,Z716⟩,⟨Z1509,Z5192,Z1509,Z1509⟩,⟨(R Z2381 u102 102),Z6972,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R Z3076 u44 44) u59 59),Z7384,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R (R Z7599 u21 21) u85 85),(R u65 Z30 65)⟩,⟨(R u27 Z941 27),(R Z4584 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5423,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2585,Z7116,Z2585,Z2585⟩⟩,⟨⟨(R u72 Z334 72),Z3593,Z7701,(R u72 Z334 72)⟩,⟨Z1156,(R Z4956 u36 36),Z1156,Z1156⟩,⟨(R u37 Z1973 37),(R Z5648 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2700,(R (R Z7221 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3817,(R (R Z7820 u44 44) u108 108),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1379 91),(R Z5098 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z5863 u56 56),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2886,(R (R Z7321 u21 21) u85 85),Z2886,Z2886⟩⟩,⟨⟨Z739,Z4264,Z739,Z739⟩,⟨Z1528,Z5244,Z1528,Z1528⟩,⟨Z2417,Z6998,Z2417,Z2417⟩,⟨(R u121 Z3136 121),(R (R Z7497 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3390,(R (R Z7619 u21 21) u85 85),(R u65 Z66 65)⟩,⟨(R u4 Z999 4),(R Z4660 u56 56),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1765,(R Z5460 u56 56),Z1765,Z1765⟩,⟨(R Z2615 u59 59),Z7140,(R Z2615 u59 59),(R Z2615 u59 59)⟩⟩,⟨⟨(R u65 Z434 65),Z3645,Z7737,(R u65 Z434 65)⟩,⟨(R Z1195 u85 85),Z4995,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5714 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2762,(R (R Z7241 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z666,Z3863,Z7846,Z666⟩,⟨(R u27 Z1403 27),Z5136,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),Z6911,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2926 57),Z7340,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4356 u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1545,Z5318,Z1545,Z1545⟩,⟨(R u16 Z2439 16),Z7034,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u64 Z3174 64),(R (R Z7524 u44 44) u108 108),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3483,Z7648,(R u65 Z127 65)⟩,⟨(R Z1038 u68 68),(R Z4716 u56 56),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1856,(R Z5504 u56 56),Z1856,Z1856⟩,⟨Z2647,Z7163,Z2647,Z2647⟩⟩,⟨⟨Z492,Z3713,Z7761,Z492⟩,⟨Z1231,Z5039,Z1231,Z1231⟩,⟨(R u121 Z2100 121),Z5751,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2797,Z7261,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z683 16),Z4080,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1476,(R Z5156 u36 36),Z1476,Z1476⟩,⟨(R Z2354 u38 38),(R (R Z6952 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2953 57),Z7360,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4456 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z5356,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2493 57),Z7058,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3210 u128 128),Z7554,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3280 64),(R (R Z7584 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z923,Z4546,Z923,Z923⟩,⟨Z1643,(R Z5399 u56 56),Z1643,Z1643⟩,⟨Z2570,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u72 Z284 72),Z3566,Z7676,(R u72 Z284 72)⟩,⟨Z1137,(R Z4927 u36 36),Z1137,Z1137⟩,⟨(R u101 Z1902 101),Z5602,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2688,Z7206,Z2688,Z2688⟩⟩,⟨⟨(R u91 Z544 91),Z3784,Z7792,(R u91 Z544 91)⟩,⟨(R Z1331 u25 25),Z5077,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R Z2166 u108 108),(R Z5787 u36 36),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2841,Z7288,Z2841,Z2841⟩⟩,⟨⟨(R Z720 u80 80),Z4184,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1513,(R Z5198 u36 36),Z1513,Z1513⟩,⟨Z2392,Z6978,Z2392,Z2392⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),Z7390,(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R (R Z7603 u21 21) u85 85),(R u65 Z34 65)⟩,⟨(R u91 Z967 91),Z4604,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5432,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2589,Z7124,Z2589,Z2589⟩⟩,⟨⟨(R u72 Z383 72),Z3603,(R (R Z7713 u44 44) u108 108),(R u72 Z383 72)⟩,⟨Z1168,Z4963,Z1168,Z1168⟩,⟨(R u101 Z1987 101),Z5661,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u37 Z2712 37),(R (R Z7225 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z3833,(R (R Z7825 u44 44) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1388 91),(R Z5111 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z5872,Z2276,Z2276⟩,⟨Z2892,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z2892,Z2892⟩⟩,⟨⟨Z764,Z4280,Z764,Z764⟩,⟨Z1532,(R Z5258 u36 36),Z1532,Z1532⟩,⟨Z2424,(R (R Z7016 u44 44) u108 108),Z2424,Z2424⟩,⟨(R u121 Z3143 121),Z7503,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R (R Z7624 u21 21) u85 85),(R u65 Z70 65)⟩,⟨(R u4 Z1005 4),Z4668,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R Z1789 u36 36),(R Z5466 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2623,(R (R Z7145 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z450 65),Z3663,Z7744,(R u65 Z450 65)⟩,⟨(R Z1200 u85 85),Z5005,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u72 Z2047 72),Z5732,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7246,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z671,Z3873,Z671,Z671⟩,⟨(R u91 Z1423 91),Z5141,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),(R (R Z6919 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2933 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4384 u36 36),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1549,Z5324,Z1549,Z1549⟩,⟨(R u64 Z2449 64),Z7042,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3192,(R (R Z7532 u44 44) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3508,Z7654,(R (R u4 Z162 4) u8 8)⟩,⟨Z1106,Z4726,Z1106,Z1106⟩,⟨(R (R Z1868 u68 68) u108 108),Z5508,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2662,Z7170,Z2662,Z2662⟩⟩,⟨⟨Z501,Z3721,(R (R Z7769 u44 44) u108 108),Z501⟩,⟨(R u72 Z1235 72),(R Z5047 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2112,(R Z5767 u36 36),Z2112,Z2112⟩,⟨(R Z2804 u102 102),Z7266,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u16 Z687 16),Z4112,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5175,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2359,Z6956,Z2359,Z2359⟩,⟨(R u121 Z2973 121),Z7367,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z887,(R Z4476 u36 36),Z887,Z887⟩,⟨(R u91 Z1585 91),Z5366,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z7063,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3251,Z7562,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R Z3290 u56 56) 64),(R (R Z7589 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z930,(R Z4556 u36 36),Z930,Z930⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5404 u56 56),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2577,(R (R Z7104 u21 21) u85 85),Z2577,Z2577⟩⟩,⟨⟨(R Z298 u102 102),Z3572,Z7683,(R Z298 u102 102)⟩,⟨Z1141,Z4941,Z1141,Z1141⟩,⟨(R u37 Z1959 37),Z5607,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2692,Z7212,Z2692,Z2692⟩⟩,⟨⟨(R u91 Z554 91),Z3792,(R (R Z7799 u44 44) u108 108),(R u91 Z554 91)⟩,⟨Z1350,Z5083,Z1350,Z1350⟩,⟨Z2170,(R Z5847 u56 56),Z2170,Z2170⟩,⟨Z2850,Z7309,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z725 16),(R Z4216 u36 36),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1517,Z5209,Z1517,Z1517⟩,⟨Z2406,(R (R Z6985 u44 44) u108 108),Z2406,Z2406⟩,⟨(R u57 Z3106 57),(R (R Z7489 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3376,(R (R Z7609 u21 21) u85 85),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z977 91),(R Z4636 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1752,Z5442,Z1752,Z1752⟩,⟨Z2593,(R (R Z7130 u44 44) u108 108),Z2593,Z2593⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3632,Z7718,(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R Z1174 u21 21),Z4972,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1997 101),(R Z5689 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2732 101),(R (R Z7231 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z640,Z3840,Z7833,Z640⟩,⟨(R u27 Z1395 27),(R Z5123 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z6890,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2901,(R (R Z7329 u21 21) u85 85),Z2901,Z2901⟩⟩,⟨⟨Z770,(R Z4299 u56 56),Z770,Z770⟩,⟨Z1536,(R Z5276 u36 36),Z1536,Z1536⟩,⟨Z2430,(R (R Z7020 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3155,Z7507,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3441,(R (R Z7630 u21 21) u85 85),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1016,Z4684,Z1016,Z1016⟩,⟨Z1812,Z5475,Z1812,Z1812⟩,⟨Z2632,(R (R Z7153 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z471,Z3691,(R (R Z7751 u44 44) u108 108),Z471⟩,⟨Z1206,(R Z5014 u36 36),Z1206,Z1206⟩,⟨(R u72 Z2057 72),Z5737,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2781,Z7251,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z675 16),Z3888,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1427 91),Z5146,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2336,Z6927,Z2336,Z2336⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7351,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4412,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1553,Z5333,Z1553,Z1553⟩,⟨Z2463,(R (R Z7046 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3202,(R (R Z7539 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z3515,(R (R Z7660 u44 44) u108 108),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨Z1110,Z4905,Z1110,Z1110⟩,⟨(R u37 Z1879 37),Z5535,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2675,Z7179,Z2675,Z2675⟩⟩,⟨⟨Z507,Z3743,(R (R Z7777 u44 44) u108 108),Z507⟩,⟨(R u72 Z1241 72),Z5055,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2134,(R Z5773 u36 36),Z2134,Z2134⟩,⟨Z2821,(R (R Z7272 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,⟨Z1501,(R Z5179 u56 56),Z1501,Z1501⟩,⟨Z2367,(R (R Z6961 u21 21) u85 85),Z2367,Z2367⟩,⟨(R u121 Z2977 121),Z7373,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z898,(R Z4516 u36 36),Z898,Z898⟩,⟨(R u91 Z1592 91),Z5371,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,Z7083,Z2541,Z2541⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7569 u21 21) u85 85),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3267 64),(R (R Z7574 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z910,Z4532,Z910,Z910⟩,⟨Z1606,(R Z5377 u36 36),Z1606,Z1606⟩,⟨Z2557,Z7090,Z2557,Z2557⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3545,(R (R Z7668 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1115,(R Z4911 u36 36),Z1115,Z1115⟩,⟨(R u101 Z1894 101),(R Z5581 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2680,Z7184,Z2680,Z2680⟩⟩,⟨⟨Z512,Z3756,Z7783,Z512⟩,⟨(R u72 Z1246 72),Z5062,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2152,(R (R Z5779 u36 36) u56 56),Z2152,Z2152⟩,⟨(R Z2831 u56 56),Z7278,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z707,Z4160,Z707,Z707⟩,⟨Z1506,(R Z5189 u56 56),Z1506,Z1506⟩,⟨(R Z2377 u102 102),(R (R Z6967 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2982 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3339,(R (R Z7594 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z935,(R Z4572 u36 36),Z935,Z935⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5415,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2582,Z7112,Z2582,Z2582⟩⟩,⟨⟨(R Z324 u8 8),Z3579,Z7693,(R Z324 u8 8)⟩,⟨(R Z1146 u85 85),Z4953,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1970 37),Z5640,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2697,(R (R Z7218 u21 21) u85 85),Z2697,Z2697⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z3813,Z7812,(R u16 (R u4 Z570 4) 16)⟩,⟨(R Z1357 u89 89),Z5090,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2211,Z5852,Z2211,Z2211⟩,⟨Z2856,Z7315,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z731 16),Z4248,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1525,Z5221,Z1525,Z1525⟩,⟨Z2414,Z6995,Z2414,Z2414⟩,⟨(R u57 Z3118 57),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3385,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u1 Z43 1)⟩,⟨Z989,(R Z4657 u56 56),Z989,Z989⟩,⟨(R Z1761 u102 102),Z5452,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2604,Z7135,Z2604,Z2604⟩⟩,⟨⟨Z406,Z3641,(R (R Z7734 u44 44) u108 108),Z406⟩,⟨Z1184,Z4984,Z1184,Z1184⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5711 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2753,Z7236,Z2753,Z2753⟩⟩,⟨⟨Z648,Z3860,Z7840,Z648⟩,⟨(R u27 Z1400 27),Z5132,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z6905,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2909 u128 128),Z7337,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4332 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1541,Z5315,Z1541,Z1541⟩,⟨Z2435,Z7028,Z2435,Z2435⟩,⟨(R u64 Z3170 64),Z7516,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3470,(R (R Z7645 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1030,(R Z4710 u56 56),Z1030,Z1030⟩,⟨Z1845,Z5493,Z1845,Z1845⟩,⟨(R Z2644 u123 123),Z7159,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z481,Z3708,Z7757,Z481⟩,⟨(R (R Z1226 u8 8) u56 56),Z5036,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u57 Z2076 57),(R Z5748 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2790,(R (R Z7258 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨Z680,Z4072,Z680,Z680⟩,⟨Z1447,(R (R Z5153 u36 36) u56 56),Z1447,Z1447⟩,⟨(R Z2350 u38 38),Z6947,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2950 57),Z7357,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z830,Z4436,Z830,Z830⟩,⟨(R u27 Z1565 27),(R Z5348 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z7054,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨(R Z3207 u128 128),(R (R Z7549 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3274 64),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u1 Z10 1)⟩,⟨Z918,(R Z4540 u56 56),Z918,Z918⟩,⟨(R u64 (R u16 Z1622 16) 64),(R Z5381 u36 36),(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,⟨Z2562,(R (R Z7097 u21 21) u85 85),Z2562,Z2562⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3551,Z7673,(R (R Z270 u8 8) u38 38)⟩,⟨Z1134,Z4922,Z1134,Z1134⟩,⟨(R u101 Z1898 101),Z5596,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2684,Z7203,Z2684,Z2684⟩⟩,⟨⟨(R u27 Z528 27),Z3776,Z7788,(R u27 Z528 27)⟩,⟨Z1324,Z5074,Z1324,Z1324⟩,⟨Z2163,(R (R Z5784 u36 36) u56 56),Z2163,Z2163⟩,⟨Z2837,Z7284,Z2837,Z2837⟩⟩,⟨⟨Z717,(R Z4174 u56 56),Z717,Z717⟩,⟨Z1510,Z5193,Z1510,Z1510⟩,⟨Z2382,Z6973,Z2382,Z2382⟩,⟨Z3093,Z7385,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R (R Z7600 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),(R Z4588 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5424,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2586,Z7118,Z2586,Z2586⟩⟩,⟨⟨(R u72 Z335 72),Z3594,Z7703,(R u72 Z335 72)⟩,⟨Z1157,Z4957,Z1157,Z1157⟩,⟨(R u37 Z1974 37),(R Z5653 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2703 37),(R (R Z7222 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z3823,(R (R Z7821 u44 44) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1380 91),Z5099,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2220 u108 108) u123 123),(R Z5869 u56 56),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2888,(R (R Z7322 u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨Z742,Z4268,Z742,Z742⟩,⟨Z1529,Z5251,Z1529,Z1529⟩,⟨Z2418,Z6999,Z2418,Z2418⟩,⟨(R u121 Z3137 121),(R (R Z7498 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3401,(R (R Z7620 u21 21) u85 85),(R u65 Z67 65)⟩,⟨(R u4 Z1001 4),Z4662,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1782,Z5461,Z1782,Z1782⟩,⟨(R Z2616 u59 59),Z7141,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u65 Z437 65),Z3649,Z7739,(R u65 Z437 65)⟩,⟨(R Z1196 u85 85),Z4999,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5715 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2771,Z7242,Z2771,Z2771⟩⟩,⟨⟨Z668,Z3864,Z7849,Z668⟩,⟨(R u27 Z1404 27),(R Z5138 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),Z6912,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7341,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u16 Z783 16),Z4360,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1546,Z5320,Z1546,Z1546⟩,⟨(R u64 Z2443 64),Z7037,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3175,Z7525,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,Z7649,(R u65 Z129 65)⟩,⟨(R Z1040 u68 68),(R Z4720 u56 56),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1865 u108 108),(R Z5505 u56 56),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2649,Z7165,Z2649,Z2649⟩⟩,⟨⟨Z495,Z3716,Z7763,Z495⟩,⟨Z1232,Z5040,Z1232,Z1232⟩,⟨(R u121 Z2102 121),Z5752,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2800 u102 102),Z7262,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u16 Z684 16),(R Z4084 u36 36),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1477,Z5172,Z1477,Z1477⟩,⟨(R Z2355 u38 38),Z6953,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2954 57),(R (R Z7363 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z872 65),Z4460,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1572 27),Z5358,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z7059,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3211,Z7555,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3283 64),(R (R Z7585 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z925,Z4548,Z925,Z925⟩,⟨(R Z1653 u80 80),Z5400,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2571,(R (R Z7101 u21 21) u85 85),Z2571,Z2571⟩⟩,⟨⟨(R u72 Z285 72),Z3568,Z7678,(R u72 Z285 72)⟩,⟨Z1138,Z4930,Z1138,Z1138⟩,⟨(R u101 Z1903 101),(R Z5604 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2689,(R (R Z7208 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u91 Z546 91),Z3786,Z7794,(R u91 Z546 91)⟩,⟨Z1344,(R Z5078 u36 36),Z1344,Z1344⟩,⟨(R Z2167 u108 108),(R Z5788 u36 36),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2843,Z7290,Z2843,Z2843⟩⟩,⟨⟨(R Z721 u80 80),Z4204,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1514,Z5201,Z1514,Z1514⟩,⟨Z2401,Z6979,Z2401,Z2401⟩,⟨(R (R Z3102 u108 108) u123 123),Z7392,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z35⟩,⟨(R u91 Z970 91),(R Z4608 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5436,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2590,Z7126,Z2590,Z2590⟩⟩,⟨⟨(R u72 Z389 72),Z3604,(R (R Z7714 u44 44) u108 108),(R u72 Z389 72)⟩,⟨(R Z1169 u21 21),Z4964,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1988 101),Z5662,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u37 Z2714 37),Z7228,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z618,Z3835,(R (R Z7827 u44 44) u108 108),Z618⟩,⟨(R u91 Z1390 91),Z5115,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z6884,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2895,(R (R Z7326 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨Z765,Z4288,Z765,Z765⟩,⟨Z1533,Z5261,Z1533,Z1533⟩,⟨Z2427,(R (R Z7017 u44 44) u108 108),Z2427,Z2427⟩,⟨(R u121 Z3144 121),Z7504,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,(R (R Z7625 u21 21) u85 85),(R u65 Z71 65)⟩,⟨(R u4 Z1006 4),Z4670,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1799,(R (R Z5469 u36 36) u56 56),Z1799,Z1799⟩,⟨Z2626,Z7146,Z2626,Z2626⟩⟩,⟨⟨(R Z455 u89 89),Z3670,(R (R Z7748 u44 44) u108 108),(R Z455 u89 89)⟩,⟨Z1201,(R Z5008 u56 56),Z1201,Z1201⟩,⟨Z2054,(R Z5734 u56 56),Z2054,Z2054⟩,⟨(R Z2778 u38 38),Z7248,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u16 Z672 16),Z3875,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1424 91),Z5143,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),Z6921,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2939 121),Z7347,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z790 16),Z4396,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1550,Z5325,Z1550,Z1550⟩,⟨(R u16 Z2450 16),Z7043,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3193,Z7533,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),Z3509,Z7655,(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨Z1107,Z4728,Z1107,Z1107⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5511 u36 36),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7174,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨Z504,Z3722,Z7771,Z504⟩,⟨Z1236,(R Z5051 u56 56),Z1236,Z1236⟩,⟨Z2117,(R (R Z5770 u36 36) u56 56),Z2117,Z2117⟩,⟨(R Z2805 u102 102),Z7267,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z689,Z4116,Z689,Z689⟩,⟨(R (R Z1498 u85 85) u89 89),Z5176,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2361,Z6957,Z2361,Z2361⟩,⟨(R u121 Z2974 121),(R (R Z7370 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z890,Z4496,Z890,Z890⟩,⟨(R u91 Z1586 91),Z5367,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),Z7064,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3252,Z7564,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u65 Z23 65)⟩,⟨Z931,(R Z4560 u36 36),Z931,Z931⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5408 u56 56),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2578,(R (R Z7105 u21 21) u85 85),Z2578,Z2578⟩⟩,⟨⟨Z300,Z3574,Z7685,Z300⟩,⟨(R Z1142 u85 85),(R Z4942 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1960 37),(R Z5616 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2693,Z7213,Z2693,Z2693⟩⟩,⟨⟨(R u91 Z555 91),Z3799,(R (R Z7800 u44 44) u108 108),(R u91 Z555 91)⟩,⟨Z1351,(R Z5084 u56 56),Z1351,Z1351⟩,⟨Z2181,(R Z5848 u56 56),Z2181,Z2181⟩,⟨Z2852,Z7310,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z726 16),Z4228,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1518,Z5210,Z1518,Z1518⟩,⟨Z2407,Z6986,Z2407,Z2407⟩,⟨(R u57 Z3110 57),(R (R Z7490 u21 21) u85 85),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3378,(R (R Z7610 u21 21) u85 85),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z979 91),Z4640,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1753,Z5443,Z1753,Z1753⟩,⟨Z2594,Z7131,Z2594,Z2594⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z3633,Z7719,(R u72 (R Z402 u68 68) 72)⟩,⟨Z1180,Z4976,Z1180,Z1180⟩,⟨(R u101 Z1998 101),Z5690,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2734 101),Z7232,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z642,Z3841,Z7834,Z642⟩,⟨(R u27 Z1396 27),Z5125,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2290 37),Z6891,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2904,(R (R Z7330 u21 21) u85 85),Z2904,Z2904⟩⟩,⟨⟨(R Z771 u80 80),(R Z4300 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1537,Z5292,Z1537,Z1537⟩,⟨Z2431,Z7022,Z2431,Z2431⟩,⟨Z3158,Z7510,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3443,Z7633,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1019,Z4688,Z1019,Z1019⟩,⟨Z1813,Z5481,Z1813,Z1813⟩,⟨Z2636,(R (R Z7154 u44 44) u108 108),Z2636,Z2636⟩⟩,⟨⟨Z472,Z3692,(R (R Z7752 u44 44) u108 108),Z472⟩,⟨Z1212,(R (R Z5017 u36 36) u56 56),Z1212,Z1212⟩,⟨(R Z2058 u102 102),(R Z5739 u56 56),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2783,Z7252,Z2783,Z2783⟩⟩,⟨⟨Z676,Z3890,Z676,Z676⟩,⟨(R u91 Z1428 91),Z5147,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z6928,Z2341,Z2341⟩,⟨Z2946,Z7353,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4416,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1554 27),(R Z5336 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7048,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3203,Z7541,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3530,Z7661,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1111,Z4906,Z1111,Z1111⟩,⟨(R u37 Z1880 37),(R Z5538 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2676,Z7180,Z2676,Z2676⟩⟩,⟨⟨Z508,Z3745,(R (R Z7778 u44 44) u108 108),Z508⟩,⟨Z1242,Z5056,Z1242,Z1242⟩,⟨Z2135,(R Z5774 u36 36),Z2135,Z2135⟩,⟨Z2824,(R (R Z7273 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z703,Z4144,Z703,Z703⟩,⟨Z1502,Z5182,Z1502,Z1502⟩,⟨Z2368,(R (R Z6962 u21 21) u85 85),Z2368,Z2368⟩,⟨(R u121 Z2978 121),Z7374,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z901,Z4520,Z901,Z901⟩,⟨(R u91 Z1596 91),Z5372,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2547,Z7084,Z2547,Z2547⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7570 u21 21) u85 85),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3268 64),(R (R Z7575 u21 21) u85 85),(R u1 Z7 1)⟩,⟨Z913,Z4536,Z913,Z913⟩,⟨(R u16 Z1618 16),(R (R Z5378 u36 36) u56 56),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2558,Z7091,Z2558,Z2558⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3546,(R (R Z7669 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1117 u21 21),Z4914,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1895 101),Z5587,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2681,Z7185,Z2681,Z2681⟩⟩,⟨⟨(R u27 Z515 27),Z3757,Z7784,(R u27 Z515 27)⟩,⟨(R u72 Z1247 72),Z5066,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2160,(R Z5780 u36 36),Z2160,Z2160⟩,⟨Z2833,Z7279,Z2833,Z2833⟩⟩,⟨⟨Z714,Z4164,Z714,Z714⟩,⟨Z1507,Z5190,Z1507,Z1507⟩,⟨(R Z2379 u102 102),(R (R Z6968 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z2998,(R (R Z7381 u44 44) u108 108),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,(R (R Z7595 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z936,(R (R Z4576 u36 36) u56 56),Z936,Z936⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5416,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2583,Z7113,Z2583,Z2583⟩⟩,⟨⟨(R u72 Z331 72),Z3589,Z7695,(R u72 Z331 72)⟩,⟨Z1148,Z4954,Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z5642,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2698,(R (R Z7219 u21 21) u85 85),Z2698,Z2698⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z3814,(R (R Z7818 u44 44) u108 108),(R u16 (R u4 Z576 4) 16)⟩,⟨(R Z1358 u89 89),Z5091,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2214,(R Z5853 u56 56),Z2214,Z2214⟩,⟨Z2857,Z7317,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z732 16),Z4252,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1526,(R Z5231 u56 56),Z1526,Z1526⟩,⟨Z2415,Z6996,Z2415,Z2415⟩,⟨(R u57 Z3123 57),(R (R Z7495 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3386,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u1 Z44 1)⟩,⟨(R u4 Z992 4),(R Z4658 u56 56),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1762,(R Z5454 u36 36),Z1762,Z1762⟩,⟨Z2606,(R (R Z7138 u44 44) u108 108),Z2606,Z2606⟩⟩,⟨⟨(R u1 Z411 1),Z3642,Z7735,(R u1 Z411 1)⟩,⟨Z1193,(R Z4987 u56 56),Z1193,Z1193⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5712 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2758,Z7238,Z2758,Z2758⟩⟩,⟨⟨Z660,Z3861,Z7843,Z660⟩,⟨(R u27 Z1401 27),Z5133,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z6906,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2910 u128 128),Z7338,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u16 Z778 16),Z4344,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1542,Z5316,Z1542,Z1542⟩,⟨Z2437,Z7031,Z2437,Z2437⟩,⟨(R u64 Z3172 64),Z7520,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3472,Z7646,(R u65 Z125 65)⟩,⟨Z1033,(R Z4712 u56 56),Z1033,Z1033⟩,⟨Z1847,Z5498,Z1847,Z1847⟩,⟨(R Z2645 u123 123),Z7160,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z489,Z3710,Z7759,Z489⟩,⟨(R (R Z1227 u8 8) u56 56),Z5037,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),(R Z5749 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2792,Z7259,Z2792,Z2792⟩⟩,⟨⟨Z681,Z4074,Z681,Z681⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5154 u36 36),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R Z2351 u38 38),Z6948,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2951 57),Z7358,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z4444,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u27 Z1566 27),Z5352,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z7055 u21 21) u85 85),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨(R Z3208 u128 128),(R (R Z7550 u44 44) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3276 64),(R (R Z7582 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z921,Z4542,Z921,Z921⟩,⟨(R u64 (R u16 Z1625 16) 64),(R Z5386 u56 56),(R u64 (R u16 Z1625 16) 64),(R u64 (R u16 Z1625 16) 64)⟩,⟨Z2563,(R (R Z7098 u21 21) u85 85),Z2563,Z2563⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3563,Z7674,(R (R Z271 u8 8) u38 38)⟩,⟨Z1135,Z4925,Z1135,Z1135⟩,⟨(R u101 Z1899 101),(R Z5598 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2685,Z7204,Z2685,Z2685⟩⟩,⟨⟨(R u27 Z531 27),Z3778,Z7789,(R u27 Z531 27)⟩,⟨(R Z1329 u25 25),Z5075,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2164 u108 108),(R (R Z5785 u36 36) u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2839,Z7285,Z2839,Z2839⟩⟩,⟨⟨(R Z718 u80 80),(R Z4176 u56 56),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1511,Z5196,Z1511,Z1511⟩,⟨Z2388,(R (R Z6975 u44 44) u108 108),Z2388,Z2388⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),Z7386,(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R (R Z7601 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z4596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5427 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2587,Z7119,Z2587,Z2587⟩⟩,⟨⟨Z352,Z3596,(R (R Z7705 u44 44) u108 108),Z352⟩,⟨Z1158,Z4959,Z1158,Z1158⟩,⟨(R u101 Z1985 101),Z5656,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u37 Z2706 37),(R (R Z7223 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3824,(R (R Z7823 u44 44) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1381 91),Z5103,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2221 u108 108) u123 123),(R Z5870 u56 56),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2889,(R (R Z7323 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨Z744,Z4272,Z744,Z744⟩,⟨Z1530,Z5253,Z1530,Z1530⟩,⟨Z2420,(R (R Z7002 u44 44) u108 108),Z2420,Z2420⟩,⟨(R u121 Z3138 121),(R (R Z7499 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3403,(R (R Z7621 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z1002,Z4664,Z1002,Z1002⟩,⟨(R Z1787 u36 36),Z5462,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2618 u59 59),Z7142,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u65 Z441 65),Z3651,Z7742,(R u65 Z441 65)⟩,⟨(R Z1197 u85 85),(R Z5002 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u72 Z2044 72),(R Z5716 u36 36),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7244,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z669,Z3866,Z669,Z669⟩,⟨(R u91 Z1421 91),Z5139,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z6913,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2931 121),Z7343,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4364,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1547,Z5321,Z1547,Z1547⟩,⟨(R u16 Z2444 16),Z7039,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3178,Z7526,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z7650,(R u65 Z130 65)⟩,⟨(R Z1041 u68 68),Z4722,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5506,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2651,Z7167,Z2651,Z2651⟩⟩,⟨⟨Z498,Z3718,Z7764,Z498⟩,⟨(R u72 Z1233 72),Z5041,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u121 Z2106 121),(R Z5754 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2802 u102 102),Z7263,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u16 Z685 16),Z4100,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1483,Z5173,Z1483,Z1483⟩,⟨Z2356,Z6954,Z2356,Z2356⟩,⟨(R u57 Z2955 57),Z7365,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4464,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1580 91),(R Z5359 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z7060,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u64 Z3219 64),Z7558,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R Z3288 u56 56) 64),(R (R Z7586 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z927,Z4550,Z927,Z927⟩,⟨(R Z1654 u128 128),Z5401,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2573,(R (R Z7102 u21 21) u85 85),Z2573,Z2573⟩⟩,⟨⟨(R u72 Z287 72),Z3569,Z7679,(R u72 Z287 72)⟩,⟨Z1139,(R Z4933 u56 56),Z1139,Z1139⟩,⟨(R (R u101 Z1904 101) u102 102),Z5605,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2690,Z7209,Z2690,Z2690⟩⟩,⟨⟨(R u91 Z548 91),Z3789,(R (R Z7797 u44 44) u108 108),(R u91 Z548 91)⟩,⟨Z1345,Z5079,Z1345,Z1345⟩,⟨Z2168,(R Z5819 u56 56),Z2168,Z2168⟩,⟨Z2845,(R (R Z7307 u21 21) u85 85),Z2845,Z2845⟩⟩,⟨⟨(R Z723 u80 80),Z4208,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1515,(R Z5204 u56 56),Z1515,Z1515⟩,⟨Z2403,Z6980,Z2403,Z2403⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),Z7393,(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3373,(R (R Z7606 u21 21) u85 85),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z971 91),Z4612,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5440,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2591,Z7128,Z2591,Z2591⟩⟩,⟨⟨(R u72 Z395 72),Z3613,(R (R Z7715 u44 44) u108 108),(R u72 Z395 72)⟩,⟨(R Z1170 u21 21),Z4965,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1995 101),(R Z5671 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2722 u21 21),Z7229,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z621,Z3837,(R (R Z7828 u44 44) u108 108),Z621⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5116,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2281 37),Z6885,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2897,(R (R Z7327 u21 21) u85 85),Z2897,Z2897⟩⟩,⟨⟨Z766,Z4292,Z766,Z766⟩,⟨Z1534,(R Z5264 u56 56),Z1534,Z1534⟩,⟨Z2428,(R (R Z7018 u44 44) u108 108),Z2428,Z2428⟩,⟨(R u121 Z3149 121),(R (R Z7505 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3417,(R (R Z7627 u21 21) u85 85),(R Z87 u68 68)⟩,⟨(R u4 Z1008 4),Z4672,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1801,(R Z5471 u36 36),Z1801,Z1801⟩,⟨Z2627,Z7147,Z2627,Z2627⟩⟩,⟨⟨Z459,Z3689,(R (R Z7749 u44 44) u108 108),Z459⟩,⟨Z1202,Z5010,Z1202,Z1202⟩,⟨(R u72 Z2055 72),Z5735,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7249,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u16 Z673 16),Z3879,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1425 91),(R Z5144 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2325,(R (R Z6925 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u121 Z2940 121),Z7349,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z793 16),Z4400,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1551,Z5326,Z1551,Z1551⟩,⟨(R u64 (R u16 Z2451 16) 64),Z7044,(R u64 (R u16 Z2451 16) 64),(R u64 (R u16 Z2451 16) 64)⟩,⟨Z3194,Z7534,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z3512,Z7656,(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨Z1108,Z4732,Z1108,Z1108⟩,⟨(R (R Z1870 u68 68) u108 108),Z5527,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7175 u21 21) u85 85),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨Z505,Z3724,Z7774,Z505⟩,⟨(R u72 Z1237 72),(R Z5052 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2122,(R Z5771 u36 36),Z2122,Z2122⟩,⟨Z2806,Z7268,Z2806,Z2806⟩⟩,⟨⟨Z690,Z4128,Z690,Z690⟩,⟨(R (R Z1499 u85 85) u89 89),Z5177,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2362,(R (R Z6959 u21 21) u85 85),Z2362,Z2362⟩,⟨(R u121 Z2975 121),Z7371,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z894,(R Z4500 u56 56),Z894,Z894⟩,⟨(R u91 Z1590 91),(R Z5369 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2532 121),Z7065,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3257,(R (R Z7567 u21 21) u85 85),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R (R Z7591 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z932,(R Z4561 u36 36),Z932,Z932⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5412 u56 56),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2579,Z7108,Z2579,Z2579⟩⟩,⟨⟨(R Z321 u8 8),Z3575,Z7688,(R Z321 u8 8)⟩,⟨(R Z1143 u85 85),Z4945,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1961 37),Z5633,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2694,(R (R Z7215 u21 21) u85 85),Z2694,Z2694⟩⟩,⟨⟨(R u91 Z557 91),Z3805,Z7803,(R u91 Z557 91)⟩,⟨Z1353,Z5086,Z1353,Z1353⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z5849 u56 56),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2853,Z7311,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z727 16),Z4232,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1522,Z5213,Z1522,Z1522⟩,⟨Z2409,Z6987,Z2409,Z2409⟩,⟨(R u57 Z3111 57),(R (R Z7491 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z4644,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1754,Z5445,Z1754,Z1754⟩,⟨Z2597,Z7132,Z2597,Z2597⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3635,Z7720,(R (R u72 Z403 72) u80 80)⟩,⟨Z1181,Z4979,Z1181,Z1181⟩,⟨(R u101 Z1999 101),(R Z5708 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2738 101),Z7233,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z643,Z3854,Z7835,Z643⟩,⟨(R u27 Z1397 27),Z5126,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),(R (R Z6894 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z2906 u128 128),Z7333,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4304,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1538,Z5293,Z1538,Z1538⟩,⟨Z2432,Z7023,Z2432,Z2432⟩,⟨(R u64 Z3160 64),Z7512,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3446,(R (R Z7636 u44 44) u108 108),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1022,(R Z4696 u56 56),Z1022,Z1022⟩,⟨Z1814,Z5487,Z1814,Z1814⟩,⟨Z2639,(R (R Z7155 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨Z475,Z3694,Z7754,Z475⟩,⟨(R Z1222 u8 8),(R Z5019 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2067 57),(R Z5743 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2784,Z7253,Z2784,Z2784⟩⟩,⟨⟨Z677,Z3891,Z677,Z677⟩,⟨(R u91 Z1429 91),(R Z5150 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2342,Z6929,Z2342,Z2342⟩,⟨(R u57 Z2947 57),Z7354,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4424,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1558 27),Z5341,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7049,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3204,(R (R Z7546 u44 44) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3538,Z7662,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1112,Z4908,Z1112,Z1112⟩,⟨(R u37 Z1881 37),(R (R Z5547 u36 36) u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2677,(R (R Z7181 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z509,Z3746,(R (R Z7779 u44 44) u108 108),Z509⟩,⟨(R u72 Z1243 72),Z5057,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2140 u44 44),(R (R Z5775 u36 36) u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2827 u56 56),(R (R Z7274 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z704,Z4148,Z704,Z704⟩,⟨Z1503,(R Z5183 u56 56),Z1503,Z1503⟩,⟨Z2371,(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),Z2371,Z2371⟩,⟨(R u121 Z2979 121),(R (R Z7377 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z904,Z4524,Z904,Z904⟩,⟨(R u91 Z1597 91),(R Z5373 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2551,Z7085,Z2551,Z2551⟩,⟨(R (R Z3262 u123 123) u128 128),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41478 ok41478)
