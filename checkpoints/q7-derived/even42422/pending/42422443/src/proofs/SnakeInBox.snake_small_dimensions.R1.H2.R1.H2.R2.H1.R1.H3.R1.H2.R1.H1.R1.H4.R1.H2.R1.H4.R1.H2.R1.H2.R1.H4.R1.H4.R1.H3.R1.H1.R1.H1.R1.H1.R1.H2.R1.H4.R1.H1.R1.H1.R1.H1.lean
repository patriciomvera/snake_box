import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s29193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 9371846792941266337816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 8117450172732132589576) (lf 57729796874249) (lf 57729796874249)) (lf 62129454243913)) (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 129753983254668) (lf 8265096195010743402526) (lf 129753983254668) (lf 129753983254668)) (node (lf 123159329751240) (lf 127552879132686) (lf 123159329751240) (lf 123159329751240)) (lf 69826572574823)) (node (node (lf 117110136283283) (lf 1116999920575774750) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639513) (lf 7379562415175108132908) (lf 8120639513) (lf 8120639513)) (node (lf 53332555817045) (lf 8781641055673546145818) (lf 53332555817045) (lf 53332555817045)) (lf 9298276040562678857908)) (node (node (lf 86322065875085) (lf 1135012668542779456) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298023808193998979228) (lf 9150611991234194735176) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023779) (lf 130852890460196) (lf 15504023779) (lf 15504023779)) (lf 8523751489))) (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 2751766537) (lf 9150341751067296202780) (lf 2751766537) (lf 2751766537)) (node (lf 1044949476249731208) (lf 84671790792716) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 108807751488355205353373736)) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 4362461229) (lf 783718701655769128) (lf 4362461229) (lf 4362461229)) (node (lf 51132995510293) (lf 8781650056275731136526) (lf 51132995510293) (lf 51132995510293)) (lf 7584211053)) (node (node (lf 10268893331) (lf 878304193461829676) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 1116987273641852972) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766869) (lf 127555966140476) (lf 139103053766869) (lf 139103053766869)) (lf 16980599003)) (node (node (lf 52228882915343) (lf 117660831318102) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 1144037459111051360) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 8117459212916736180292) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1409392645) (lf 1409392645)) (node (lf 3959808045) (lf 8264952078723155656732) (lf 3959808045) (lf 3959808045)) (node (lf 1925259) (lf 90169349013516) (lf 1925259) (lf 1925259)) (lf 1925227)) (node (node (lf 13892837519) (lf 878288799225069596) (lf 13892837519) (lf 13892837519)) (node (lf 11363716799950764670996) (lf 9371846801737359360040) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1098999269653250196) (lf 129752305074196) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 925801)) (node (node (lf 101715094446217) (lf 1116999921649516590) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 1144009971320356910) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451359) (lf 130855172161606) (lf 69825364451359) (lf 69825364451359)) (lf 68727329366109)) (node (node (lf 319523) (lf 1135033563021803622) (lf 319523) (lf 319523)) (node (lf 55531042054213) (lf 78074452492296) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079493) (lf 129755660517446) (lf 134706081079493) (lf 134706081079493)) (lf 3244303))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315234829) (lf 1008892085954936860) (lf 7315234829) (lf 7315234829)) (node (lf 14027448463) (lf 130851279847436) (lf 14027448463) (lf 14027448463)) (lf 62129722662957)) (node (node (lf 10403111059) (lf 1008913529384468508) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 9372080988917983051816) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 8560289130689348747284) (lf 6241869851) (lf 6241869851)) (lf 8389566565)) (node (node (lf 8043492070650799079562) (lf 1008913531397734458) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021021) (lf 9298167925027583557696) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265145767599913156766) (lf 130856782774366) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8523735135)) (node (node (lf 125905424130211) (lf 6346436649659320827928) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044231) (lf 120955406614536) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777123) (lf 130857722298476) (lf 131407277777123) (lf 131407277777123)) (lf 3227941)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 1116976278525575192) (lf 6912548903) (lf 6912548903)) (node (lf 128107132035271) (lf 122054918258696) (lf 128107132035271) (lf 128107132035271)) (lf 57731273269289)) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 385039) (lf 6641602578033813061672) (lf 385039) (lf 385039)) (node (lf 6107619411) (lf 7231970431693979353102) (lf 6107619411) (lf 6107619411)) (lf 110621361578709332299202606)) (node (node (lf 117108257235077) (lf 878304193193394216) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622837) (lf 9298023798844391161900) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 114360215797796) (lf 68725987057749) (lf 68725987057749)) (lf 16712106216)) (node (node (lf 121506572230797) (lf 1026930679290298440) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 9371981927318366765128) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 8560172059089269456956) (lf 15504007331) (lf 15504007331)) (lf 8389599297))) (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 6862963500321660567580) (lf 7046766601) (lf 7046766601)) (node (lf 745539) (lf 8117261023746805940236) (lf 745539) (lf 745539)) (lf 136904835915977)) (node (node (lf 1206988891270258692) (lf 3383707) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4362444841) (lf 7379562412976084877352) (lf 4362444841) (lf 4362444841)) (node (lf 121510330785989) (lf 7305604288900155785236) (lf 121510330785989) (lf 121510330785989)) (lf 62129856913489)) (node (node (lf 10671546515) (lf 1008913530458210348) (lf 10671546515) (lf 10671546515)) (node (lf 137451705696443) (lf 9372062976718496792620) (lf 137451705696443) (lf 137451705696443)) (node (lf 123709890928797) (lf 1605700) (lf 123709890928797) (lf 123709890928797)) (lf 17114816699)) (node (node (lf 105014032031887) (lf 123158389456992) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115624304824) (lf 1035953266137808996) (lf 106115624304824) (lf 106115624304824)) (node (lf 130307766132963) (lf 127556503011396) (lf 130307766132963) (lf 130307766132963)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966965354530) (lf 9297996768450533867548) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6376005711) (lf 8781496932788888633356) (lf 6376005711) (lf 6376005711)) (lf 7449960547)) (node (node (lf 14026924169) (lf 878296495806578716) (lf 14026924169) (lf 14026924169)) (node (lf 103915996881045) (lf 9298167911833444024360) (lf 103915996881045) (lf 103915996881045)) (node (lf 1540278906820018198) (lf 90169885884436) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1666398940121808978)) (node (node (lf 101165338624136) (lf 878307492533633076) (lf 101165338624136) (lf 101165338624136)) (node (lf 33538661785629) (lf 9371846808334429126708) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195735) (lf 127557308317776) (lf 123710025195735) (lf 123710025195735)) (lf 139105067180221)) (node (node (lf 124255955353763) (lf 138547794247792) (lf 124255955353763) (lf 124255955353763)) (node (lf 11953940565910645915652) (lf 8559928836122088685576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041039229124) (lf 8781713137456840015942) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277077))) (node (node (node (lf 2617368583) (lf 3359079) (lf 2617368583) (lf 2617368583)) (node (lf 4094009357) (lf 1026906484464451612) (lf 4094009357) (lf 4094009357)) (node (lf 16040845519) (lf 8781713105571002810380) (lf 16040845519) (lf 16040845519)) (lf 13429788193594314407980)) (node (node (lf 1220629) (lf 1116978478823964700) (lf 1220629) (lf 1220629)) (node (lf 1368215) (lf 7822203208151649861676) (lf 1368215) (lf 1368215)) (node (lf 104576584825608357357961242) (lf 1261594) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 7852564533)) (node (node (lf 1286173) (lf 1144021520219095098) (lf 1286173) (lf 1286173)) (node (lf 106115557073053) (lf 1116998268758130752) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051153) (lf 7231970443788607258660) (lf 53332690051153) (lf 53332690051153)) (lf 140204511707358)) (node (node (lf 99517413531813) (lf 6862963498122637312024) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 6936714436824497684488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 128108608413863) (lf 3162411)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 6346436651858344083484) (lf 15503532199) (lf 15503532199)) (node (lf 114912455598217) (lf 8560280116893024223240) (lf 114912455598217) (lf 114912455598217)) (lf 66527500738633)) (node (node (lf 11342651529) (lf 3506547) (lf 11342651529) (lf 11342651529)) (node (lf 7449468943) (lf 8264916056523206393896) (lf 7449468943) (lf 7449468943)) (node (lf 14698602707) (lf 107761669537806) (lf 14698602707) (lf 14698602707)) (lf 140203773452463)) (node (node (lf 7822122132367603810436) (lf 1008913530189774888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416524441) (lf 9298059827641410191404) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441861204) (lf 127554355527716) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16712007864)) (node (node (lf 121508719730837) (lf 1135017070347386952) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575599) (lf 9298276015816687157320) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520133) (lf 122058407919676) (lf 59930162520133) (lf 59930162520133)) (lf 8121098337))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 8412490002516081475612) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695939) (lf 114358605185036) (lf 1695939) (lf 1695939)) (lf 136904835899561)) (node (node (lf 1171471) (lf 878300893584719896) (lf 1171471) (lf 1171471)) (node (lf 1369155862459154472) (lf 9371810772940340330536) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 121510330671253) (lf 103364025614356) (lf 121510330671253) (lf 121510330671253)) (lf 7584211025)) (node (node (lf 14429642887) (lf 1135014320024813612) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 864786793483468846) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329564) (lf 129755526299716) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2072701)) (node (node (lf 122608365592719) (lf 1144037459983581280) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953551032) (lf 1117019159479058534) (lf 12953551032) (lf 12953551032)) (node (lf 130307497681061) (lf 8707854102468317904964) (lf 130307497681061) (lf 130307497681061)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (node (lf 499757) (lf 9150449837458353291292) (lf 499757) (lf 499757)) (node (lf 7449731143) (lf 108861046964236) (lf 7449731143) (lf 7449731143)) (lf 16040960235)) (node (node (lf 13959807112) (lf 837755301926486044) (lf 13959807112) (lf 13959807112)) (node (lf 1098981675520925860) (lf 9150611973642008690728) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122060220809414) (lf 107762072190996) (lf 122060220809414) (lf 122060220809414)) (lf 2056419)) (node (node (lf 10404368998033204142098) (lf 1008913530995081268) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187757) (lf 9371846811632964010042) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862863) (lf 1933420) (lf 140202833862863) (lf 140202833862863)) (lf 139104664395965)) (node (node (lf 55528894308389) (lf 1135043454868357240) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 8117261021547782684680) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 129756331606096) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162395))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 1144000075715706908) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716473473078771784) (lf 8559955861018387841038) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 139104127639725)) (node (node (lf 46732801155093) (lf 1144000076588236828) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639465) (lf 7084360466799689891884) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 90170288537626) (lf 14832853147) (lf 14832853147)) (lf 16712114389)) (node (node (lf 33537051025421) (lf 1008911878976176192) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971885) (lf 9372062987713613070400) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212113) (lf 8117450188125295378468) (lf 123710025212113) (lf 123710025212113)) (lf 8523849849)) (node (node (lf 125906229469349) (lf 774702706307989528) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259987013) (lf 8191093033839028895752) (lf 57729259987013) (lf 57729259987013)) (lf 1044962122311188646) (lf 3326251)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 7379454319987958022172) (lf 15503581351) (lf 15503581351)) (node (lf 936859236700815496) (lf 6936642381429482881036) (lf 936859236700815496) (lf 936859236700815496)) (lf 66528037642281)) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130854635823270) (lf 9297933724652820332584) (lf 130854635823270) (lf 130854635823270)) (node (lf 1744981) (lf 8781532962685419290638) (lf 1744981) (lf 1744981)) (lf 1076488969238724782)) (node (node (lf 7822230220957885309060) (lf 1116999921246863400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 1008900882047959084) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 108864268189756) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8523833435)) (node (node (lf 990895282651873428) (lf 1117009268907638868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819325087) (lf 1026943867859796064) (lf 12819325087) (lf 12819325087)) (node (lf 64328745918533) (lf 8560280145480326545468) (lf 64328745918533) (lf 64328745918533)) (lf 3187075))) (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468516) (lf 9371720694350722990108) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794243) (lf 127552744914956) (lf 1794243) (lf 1794243)) (lf 1117020816129425576)) (node (node (lf 1216014783430770703) (lf 107212585173016) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 33538661720085) (lf 8486403086197690269736) (lf 33538661720085) (lf 33538661720085)) (node (lf 990909030104334484) (lf 1212436) (lf 990909030104334484) (lf 990909030104334484)) (lf 7584194641)) (node (node (lf 10330428896601853558792) (lf 954870335063883822) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 9150593962542034059310) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 120959567364166) (lf 1826911) (lf 1826911)) (lf 8389566573)) (node (node (lf 999903581552459918) (lf 1135032463510175844) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 1144050653250650224) (lf 1630403) (lf 1630403)) (node (lf 130307766132901) (lf 8781713136357328388164) (lf 130307766132901) (lf 130307766132901)) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3342685) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 8412616103305648078876) (lf 3020201997) (lf 3020201997)) (node (lf 7449731087) (lf 120955675049996) (lf 7449731087) (lf 7449731087)) (lf 16846282987)) (node (node (lf 1812127763) (lf 954848892238331932) (lf 1812127763) (lf 1812127763)) (node (lf 466983) (lf 1134999473396514856) (lf 466983) (lf 466983)) (node (lf 1794139) (lf 8117459186528457113620) (lf 1794139) (lf 1794139)) (lf 2007157)) (node (node (lf 102815008792731) (lf 1135014320561684532) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665309) (lf 9298059838636526469184) (lf 103916399665309) (lf 103916399665309)) (node (lf 122610245099679) (lf 129757136912476) (lf 122610245099679) (lf 122610245099679)) (lf 1139548161054572732)) (node (node (lf 88255274414891845003001860) (lf 1144052856904466556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 103363220307976) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 129757136912476) (lf 61029942616135) (lf 61029942616135)) (lf 3326235))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 6862963501421172195358) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756680) (lf 108861181181966) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 138554371817644)) (node (node (lf 86321931657363) (lf 878300893987373086) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543129) (lf 7084387488397454164012) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 108861986488346) (lf 14698569883) (lf 14698569883)) (lf 16980549813)) (node (node (lf 51129237020685) (lf 105562445316160) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808194401697964) (lf 9371900862525073948744) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709958095056) (lf 114360215797796) (lf 123709958095056) (lf 123709958095056)) (lf 8523817073)) (node (node (lf 125906229436549) (lf 7822284261949826400280) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 8560136001704948105224) (lf 57729259986953) (lf 57729259986953)) (lf 66527500755045) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1008889886931681304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 108860778528776) (lf 114912455614661) (lf 114912455614661)) (lf 62129454243881)) (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 129754989961356) (lf 8265105202209998159902) (lf 129754989961356) (lf 129754989961356)) (node (lf 1728595) (lf 129751902421006) (lf 1728595) (lf 1728595)) (lf 62129856897071)) (node (node (lf 86321931657349) (lf 1135014319085289502) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057755) (lf 103365099356196) (lf 68725987057755) (lf 68725987057755)) (lf 2039929)) (node (node (lf 103914386186389) (lf 1135014321366990912) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592315) (lf 9371972920119112007752) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 7305793462074738245692) (lf 15772459235) (lf 15772459235)) (lf 8523620417))) (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 9371702679952213475356) (lf 7046766629) (lf 7046766629)) (node (lf 647235) (lf 6936669403027247153164) (lf 647235) (lf 647235)) (lf 136904835916005)) (node (node (lf 147336437276676) (lf 3219847) (lf 147336437276676) (lf 147336437276676)) (node (lf 4362461225) (lf 8264952085320225423400) (lf 4362461225) (lf 4362461225)) (node (lf 64327135043605) (lf 84672327663636) (lf 64327135043605) (lf 64327135043605)) (lf 62129856946257)) (node (node (lf 10671562903) (lf 864785695783780396) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 1135001672419770412) (lf 138001528627387) (lf 138001528627387)) (node (lf 121510733455517) (lf 130854501072956) (lf 121510733455517) (lf 121510733455517)) (lf 16980598971)) (node (node (lf 52228882882575) (lf 1135024766928781398) (lf 52228882882575) (lf 52228882882575)) (node (lf 1581121) (lf 9298276029010826690656) (lf 1581121) (lf 1581121)) (node (lf 107598382910851810972958756) (lf 8707755023276515573828) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 1342104577880981538) (lf 810733702350274588) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1053962173398139018) (lf 7231970430594467725324) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 7449976939)) (node (node (lf 7600842271574514024582) (lf 756690503801831452) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916265447589) (lf 954855487496159272) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 130851816718356) (lf 1761367) (lf 1761367)) (lf 7584161873)) (node (node (lf 84122707067016) (lf 1135014320159031342) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738221977645) (lf 9298276001523035996206) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664186958) (lf 1704016) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 68726792364093)) (node (node (lf 11208532131) (lf 1144040762276560998) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910847266882) (lf 6051171642093026263048) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 134706081079461) (lf 130855172161606) (lf 134706081079461) (lf 134706081079461)) (lf 3293455))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 9150593952646429409308) (lf 4094009381) (lf 4094009381)) (node (lf 14966972615) (lf 8781641047976964751372) (lf 14966972615) (lf 14966972615)) (lf 68726792429613)) (node (node (lf 14161207443) (lf 1026927927893983260) (lf 14161207443) (lf 14161207443)) (node (lf 1515671) (lf 6862972516317008347180) (lf 1515671) (lf 1515671)) (node (lf 6376087635) (lf 103364428267546) (lf 6376087635) (lf 6376087635)) (lf 8389566549)) (node (node (lf 8043618172539944263818) (lf 107214866874426) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557138605) (lf 9371954901322555981888) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161129118) (lf 129757942218856) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140204578824415)) (node (node (lf 99517413499043) (lf 8264898033328603856920) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093634) (lf 122054918258696) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608643271) (lf 8781650099156684619868) (lf 128108608643271) (lf 128108608643271)) (lf 3309861)))) (node (node (node (node (lf 286727) (lf 3506487) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 1134990677303492632) (lf 6912598055) (lf 6912598055)) (node (lf 114912455614601) (lf 127552476479496) (lf 114912455614601) (lf 114912455614601)) (lf 66528037642341)) (node (node (lf 9740205152083657170950) (lf 3359091) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 909359) (lf 6862963506918730334248) (lf 909359) (lf 909359)) (node (lf 14430150867) (lf 103363622961166) (lf 14430150867) (lf 14430150867)) (lf 140203773485287)) (node (node (lf 117110136316053) (lf 878307491728326696) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526441) (lf 9371810775139363586092) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 1343524) (lf 53332555767837) (lf 53332555767837)) (lf 136905574121656)) (node (node (lf 121508719730843) (lf 1035937878545055816) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341883) (lf 1117002666804641864) (lf 8523341883) (lf 8523341883)) (node (lf 15772442787) (lf 108864268189756) (lf 15772442787) (lf 15772442787)) (lf 8389533793))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 89464347826474012186542088) (lf 7084324429206577840156) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 876611) (lf 90169349013516) (lf 876611) (lf 876611)) (lf 136904835915945)) (node (node (lf 11610988677) (lf 702645114081869848) (lf 11610988677) (lf 11610988677)) (node (lf 7583670313) (lf 8265006128515753967656) (lf 7583670313) (lf 7583670313)) (node (lf 121510330785941) (lf 84672327663636) (lf 121510330785941) (lf 121510330785941)) (lf 7584211049)) (node (node (lf 14429642899) (lf 107213927350316) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261210) (lf 9372080991117006307372) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103322218653) (lf 120959433146436) (lf 139103322218653) (lf 139103322218653)) (lf 16846250171)) (node (node (lf 122606218076303) (lf 1117015862219309152) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115624304824) (lf 9150621013826612281444) (lf 106115624304824) (lf 106115624304824)) (node (lf 128108474425541) (lf 129755526299716) (lf 128108474425541) (lf 128108474425541)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3473751) (lf 4630814725) (lf 4630814725)) (node (lf 1342130966965370914) (lf 7822284264148849655836) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7449747535) (lf 107761535320076) (lf 7449747535) (lf 7449747535)) (lf 8255299691)) (node (node (lf 14026907785) (lf 783712106397941788) (lf 14026907785) (lf 14026907785)) (node (lf 134702859460773) (lf 9371954888128416448552) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 7231970434992514236436) (lf 122609976631495) (lf 122609976631495)) (lf 2056437)) (node (node (lf 1269787) (lf 900827139937992756) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 1008905280094470196) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862875) (lf 1802332) (lf 140202833862875) (lf 140202833862875)) (lf 139105067049149)) (node (node (lf 1351717) (lf 138551552344176) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 81372987424776) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229092) (lf 120960238452816) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375385))) (node (node (node (lf 4764852231) (lf 3408231) (lf 4764852231) (lf 4764852231)) (node (lf 7315365933) (lf 9150611967044938924060) (lf 7315365933) (lf 7315365933)) (node (lf 14966972559) (lf 81373390077966) (lf 14966972559) (lf 14966972559)) (lf 13429788193594314358828)) (node (node (lf 29138736029715) (lf 1116999920441557020) (lf 29138736029715) (lf 29138736029715)) (node (lf 104465954029718) (lf 8264925065921484406828) (lf 104465954029718) (lf 104465954029718)) (node (lf 14967087323) (lf 120956614574106) (lf 14967087323) (lf 14967087323)) (lf 7852433461)) (node (node (lf 15944730714125) (lf 900827140743299136) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472877) (lf 1135012667536048192) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510338141) (lf 103365099356196) (lf 6510338141) (lf 6510338141)) (lf 140204511707326)) (node (node (lf 95119098552453) (lf 7084324427007554584600) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489704943750) (lf 7231862342004387381256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407143526599) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 6420223628153316507676) (lf 11745419427) (lf 11745419427)) (node (lf 128106595131529) (lf 78074720927756) (lf 128106595131529) (lf 128106595131529)) (lf 66527500738601)) (node (node (lf 13490135177) (lf 3539315) (lf 13490135177) (lf 13490135177)) (node (lf 131403384938639) (lf 8412490009113151242280) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 8117450176030667472910) (lf 14430134419) (lf 14430134419)) (lf 140203773255855)) (node (node (lf 7822230220957885309074) (lf 1026927928699289640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622825) (lf 9371846803936382615596) (lf 16711622825) (lf 16711622825)) (node (lf 12839366271999406669852) (lf 129753378816036) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8523849851)) (node (node (lf 121508719730829) (lf 1144024269602144328) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575583) (lf 9372062992111659581512) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971973) (lf 127555966140476) (lf 59930430971973) (lf 59930430971973)) (lf 8121098305))) (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (node (lf 128105521160357) (lf 774704905331245084) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794255) (lf 1146892) (lf 1794255) (lf 1794255)) (lf 128108474212521)) (node (node (lf 1215997190170861574) (lf 878307490654584856) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369155863667130412) (lf 7822320299542938452008) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 134705007206549) (lf 107762072190996) (lf 134705007206549) (lf 134705007206549)) (lf 7584194665)) (node (node (lf 7895918115861830975622) (lf 1144021519279570988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 900815590502498350) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520860) (lf 130855037943876) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8389615725)) (node (node (lf 855771350710796430) (lf 1144037463741677664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 1135033558256975974) (lf 565315) (lf 565315)) (node (lf 125909316706469) (lf 8560289157077627813956) (lf 125909316706469) (lf 125909316706469)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3195229) (lf 13221568645) (lf 13221568645)) (node (lf 368653) (lf 9371810766343270563868) (lf 368653) (lf 368653)) (node (lf 5302181903) (lf 8117459182130410602508) (lf 5302181903) (lf 5302181903)) (lf 15906726115)) (node (node (lf 13959790728) (lf 878304192388087836) (lf 13959790728) (lf 13959790728)) (node (lf 1098981675520925844) (lf 1035920280788975656) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122060220809366) (lf 8117450179329202356244) (lf 122060220809366) (lf 122060220809366)) (lf 2056403)) (node (node (lf 10404369013426366930962) (lf 1026927929504596020) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557187741) (lf 1008908578629353530) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025097375) (lf 1949806) (lf 123710025097375) (lf 123710025097375)) (lf 139104127525053)) (node (node (lf 55528894341157) (lf 1135043458626453624) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 8191047997842755108872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 130855843250256) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195163))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 9298275991627431346204) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513262256791076936) (lf 90169483231246) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 139104127590573)) (node (node (lf 46732801187861) (lf 1144021518205829148) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 7822230229749414133804) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 7231970438291049119770) (lf 14967070931) (lf 14967070931)) (lf 16712114357)) (node (node (lf 51129237069837) (lf 1008913531800387648) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971869) (lf 9372081002112122585152) (lf 139100905971869) (lf 139100905971869)) (node (lf 123709958095056) (lf 8707745998485074772004) (lf 123709958095056) (lf 123709958095056)) (lf 8523849841)) (node (node (lf 125905424130181) (lf 9297933715856727310360) (lf 125905424130181) (lf 125905424130181)) (node (lf 40136939708425) (lf 7231970428395444469768) (lf 40136939708425) (lf 40136939708425)) (lf 1071983720075411622) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 8264898035527627112476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560226109437932765320) (lf 7231790286609372577804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129453998121)) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 130853629116558) (lf 9371720700947792756776) (lf 130853629116558) (lf 130853629116558)) (node (lf 51132995625029) (lf 114358739402766) (lf 51132995625029) (lf 51132995625029)) (lf 1144045712696787118)) (node (node (lf 2080579607) (lf 1135014319756378152) (lf 2080579607) (lf 2080579607)) (node (lf 4094124059) (lf 9150593961442522431532) (lf 4094124059) (lf 4094124059)) (node (lf 123709890978005) (lf 1540156) (lf 123709890978005) (lf 123709890978005)) (lf 8523833403)) (node (node (lf 990895282651873420) (lf 1135023663659057236) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325179) (lf 1035951067114553440) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 8781695117560772362300) (lf 59930162274341) (lf 59930162274341)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 7084333436405832597532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925315) (lf 129751768203276) (lf 1925315) (lf 1925315)) (lf 1049465172316979368)) (node (node (lf 10671480967) (lf 1116999920173121560) (lf 10671480967) (lf 10671480967)) (node (lf 11363716799950966136868) (lf 900812291967615016) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1098999269653364884) (lf 120956211920916) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 925805)) (node (node (lf 1261038683667218452) (lf 1026927929101942830) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 33539064504365) (lf 9298167915131978907694) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701915) (lf 122059079008326) (lf 69825498701915) (lf 69825498701915)) (lf 8389501021)) (node (node (lf 999903581552427150) (lf 1144039662764933220) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1728707) (lf 1144052852273938544) (lf 1728707) (lf 1728707)) (node (lf 134705812644037) (lf 114362497499206) (lf 134705812644037) (lf 134705812644037)) (lf 3326221))) (node (node (node (lf 11074183301) (lf 3162463) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 9150485866255372320796) (lf 7315234853) (lf 7315234853)) (node (lf 14027448519) (lf 122055186694156) (lf 14027448519) (lf 14027448519)) (lf 1126030764565946594)) (node (node (lf 10134659219) (lf 954870333855924252) (lf 10134659219) (lf 10134659219)) (node (lf 319511) (lf 1144006672785473576) (lf 319511) (lf 319511)) (node (lf 6376104027) (lf 8781541973183208931348) (lf 6376104027) (lf 6376104027)) (lf 8389599349)) (node (node (lf 120407194837147) (lf 1144021519816441908) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021045) (lf 9371846814931498893376) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612319) (lf 130856648556636) (lf 140202699612319) (lf 140202699612319)) (lf 1139548160517701820)) (node (node (lf 88255274414894044026257412) (lf 6346382606463792283672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 107761266884616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808365639) (lf 130856648556636) (lf 61029808365639) (lf 61029808365639)) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884109) (lf 8264916051025648255006) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448521) (lf 1163278) (lf 14027448521) (lf 14027448521)) (lf 1135037413930598572)) (node (node (lf 117108257235091) (lf 837756401438113822) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120705081) (lf 7822257251347178405932) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 122056126218266) (lf 16846119067) (lf 16846119067)) (lf 16443547861)) (node (node (lf 51131384569877) (lf 107215269527616) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401697948) (lf 9298167929425630068808) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101313232) (lf 122056797306916) (lf 15101313232) (lf 15101313232)) (lf 8523817057)) (node (node (lf 6641602578041397330052) (lf 864774698855563288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 8781496930589865377800) (lf 57729796874309) (lf 57729796874309)) (lf 57731273498697) (lf 3326257))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 9150593950447406153752) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128106595147973) (lf 114358336749576) (lf 128106595147973) (lf 128106595147973)) (lf 66527500755017)) (node (node (lf 9740061028098481635332) (lf 3309935) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 1008893185466564638) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 130851414065166) (lf 5839167571) (lf 5839167571)) (lf 110620845065368920025317422)) (node (node (lf 99516339658901) (lf 878297596123529256) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 864785693971841068) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605909) (lf 107763145932836) (lf 68725718605909) (lf 68725718605909)) (lf 1693419988130267192)) (node (node (lf 121506572230805) (lf 1144019867797536832) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592287) (lf 1035937872975020104) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 107764756545596) (lf 15369789603) (lf 15369789603)) (lf 8389599345))) (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 6420241642551826022428) (lf 57727112224777) (lf 57727112224777)) (node (lf 745551) (lf 7231817308207136849932) (lf 745551) (lf 745551)) (lf 128108608659657)) (node (node (lf 147337511018500) (lf 3416479) (lf 147337511018500) (lf 147337511018500)) (node (lf 7583686697) (lf 810740299420041256) (lf 7583686697) (lf 7583686697)) (node (lf 12544308438262509879364) (lf 6936669407425293664276) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7584211053)) (node (node (lf 10268893319) (lf 878307491996762156) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 1144008871808729132) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766813) (lf 108864805060676) (lf 139103053766813) (lf 139103053766813)) (lf 17114816747)) (node (node (lf 10551960982613777399830) (lf 1026943873429831776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532541) (lf 9372063005305799114848) (lf 532541) (lf 532541)) (node (lf 107598678058756990325784612) (lf 114362363281476) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966160048162) (lf 8264979100320919928860) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695823) (lf 103363488743436) (lf 1695823) (lf 1695823)) (lf 8255283307)) (node (node (lf 9597722761) (lf 878294296783290396) (lf 9597722761) (lf 9597722761)) (node (lf 101716973625493) (lf 1008898683024703528) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 7231862348601457147924) (lf 52232641470535) (lf 52232641470535)) (lf 925777)) (node (node (lf 101165338640532) (lf 1144021519413788718) (lf 101165338640532) (lf 101165338640532)) (node (lf 35738221977629) (lf 7822284277342989189172) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 120960238452816) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 114852565098911132447113276)) (node (node (lf 15235063971) (lf 136348770959472) (lf 15235063971) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 6936615357632695353352) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130307497435301) (lf 8781650087062056714310) (lf 130307497435301) (lf 130307497435301)) (lf 3326223))) (node (node (node (lf 1006706695) (lf 3457381) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 9298167905236374257692) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 8781650055176219508748) (lf 16040714439) (lf 16040714439)) (lf 13429788193594314408036)) (node (node (lf 14161240211) (lf 85771236016156) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 7084333445201925619756) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 107762474844186) (lf 8255168603) (lf 8255168603)) (lf 8389566517)) (node (node (lf 8043618171440365453450) (lf 1116999922454822970) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138589) (lf 1026926275673751616) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 130857453863016) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140204578824383)) (node (node (lf 125905692565667) (lf 756688307798474776) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 127552476479496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407277777095) (lf 3326245)))) (node (node (node (node (lf 548871) (lf 3522871) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 1143997876692451352) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147913) (lf 129751499767816) (lf 128106595147913) (lf 128106595147913)) (lf 62129454227529)) (node (node (lf 9740205152083657170948) (lf 3391859) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4228243471) (lf 7084324435803647606824) (lf 4228243471) (lf 4228243471)) (node (lf 14698586323) (lf 8117414147233648443406) (lf 14698586323) (lf 14698586323)) (lf 131407411994799)) (node (node (lf 117110136348821) (lf 900827139132686376) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 8265042159511796252716) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 120957285662756) (lf 68725987057693) (lf 68725987057693)) (lf 16712106168)) (node (node (lf 103914386137229) (lf 109964249923656) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 1135017065582559304) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 8781541995173441486908) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 8389533761))) (node (node (node (lf 1597579) (lf 3227975) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 7379472334386467536924) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 103363488743436) (lf 876635) (lf 876635)) (lf 128108608430249)) (node (node (lf 11611119757) (lf 878287699444989976) (lf 11611119757) (lf 11611119757)) (node (lf 7583834157) (lf 864783494948585512) (lf 7583834157) (lf 7583834157)) (node (lf 117112149942421) (lf 8117261028144852451348) (lf 117112149942421) (lf 117112149942421)) (lf 7584211025)) (node (node (lf 10671546503) (lf 1116987274916986924) (lf 10671546503) (lf 10671546503)) (node (lf 137451571470490) (lf 7379562416274619760686) (lf 137451571470490) (lf 137451571470490)) (node (lf 139103053717661) (lf 122058944790596) (lf 139103053717661) (lf 139103053717661)) (lf 16846119099)) (node (node (lf 122608365592731) (lf 1117015865977405536) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953567420) (lf 1117018059967430756) (lf 12953567420) (lf 12953567420)) (node (lf 128108474425509) (lf 130855037943876) (lf 128108474425509) (lf 128108474425509)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 8117450174931155845132) (lf 5436465167) (lf 5436465167)) (lf 909419)) (node (node (lf 9530605704) (lf 810733704162213916) (lf 9530605704) (lf 9530605704)) (node (lf 134702859460757) (lf 8486529186987256873000) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 7305757411287486660628) (lf 118211661586583) (lf 118211661586583)) (lf 2007267)) (node (node (lf 32437673631771) (lf 954862086377865268) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714830349899919622172) (lf 1135006070466281524) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202833862871) (lf 1818718) (lf 140202833862871) (lf 140202833862871)) (lf 139104664527069)) (node (node (lf 29140078370853) (lf 139647305891952) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 6051225685288554807304) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8707908163813707907236) (lf 122059750096976) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 1116978477548830748) (lf 7315234829) (lf 7315234829)) (node (lf 16040714383) (lf 81373390077966) (lf 16040714383) (lf 16040714383)) (lf 139104127639781)) (node (node (lf 29139004497941) (lf 1134992877333479452) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 783720900679024684) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 127553684439066) (lf 14832853203) (lf 14832853203)) (lf 16980582645)) (node (node (lf 33537051025429) (lf 954870336271843392) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472861) (lf 1144019866925006912) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338129) (lf 7305793448880598712356) (lf 6510338129) (lf 6510338129)) (lf 140204511576254)) (node (node (lf 125905692598437) (lf 7822194189957278826520) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 90169080578056) (lf 1646665) (lf 1646665)) (lf 131407143297191) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 6641584557038233780252) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035209) (lf 5682263784414951669772) (lf 128107132035209) (lf 128107132035209)) (lf 57731139051561)) (node (node (lf 13490266249) (lf 3252619) (lf 13490266249) (lf 13490266249)) (node (lf 131404458745999) (lf 774711502401011752) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 8191237152325639897102) (lf 14698569875) (lf 14698569875)) (lf 1144045712696983758)) (node (node (lf 7822230218758660702340) (lf 92366493474856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622809) (lf 8412670155297269645356) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861148) (lf 130852890460196) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8389615707)) (node (node (lf 846763051944411276) (lf 1008922877850550356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114341567) (lf 9372081006510169096264) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971941) (lf 129754989428796) (lf 59930430971941) (lf 59930430971941)) (lf 8120967233))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 9150359765465805717532) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925327) (lf 120955675049996) (lf 1925327) (lf 1925327)) (lf 136904835670185)) (node (node (lf 1216014782356905990) (lf 954870333587488792) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1369155863667114024) (lf 8265042157312772997160) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 134704470204565) (lf 108861583835156) (lf 134704470204565) (lf 134704470204565)) (lf 62129722695761)) (node (node (lf 1253401) (lf 878307492130979886) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 9371846805035894243374) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135028616763703452) (lf 114362497499206) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 68727732019293)) (node (node (lf 999886538786652302) (lf 125357412712548) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 1144040757645934694) (lf 581699) (lf 581699)) (node (lf 134706081112293) (lf 8707908145663846449220) (lf 134706081112293) (lf 134706081112293)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 892973) (lf 7822320292945868685340) (lf 892973) (lf 892973)) (node (lf 7449862223) (lf 8781541968785162420236) (lf 7449862223) (lf 7449862223)) (lf 16846266603)) (node (node (lf 1204243) (lf 864776899690758172) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 9150620980841263448104) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211594469526) (lf 8560172037099036901396) (lf 118211594469526) (lf 118211594469526)) (lf 1859795)) (node (node (lf 10404369013426501148690) (lf 107214464221236) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139101174472891) (lf 900825486107148352) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 122060555403356) (lf 140202833862815) (lf 140202833862815)) (lf 1139548161054703836)) (node (node (lf 88253503491431971867082756) (lf 1144050654123114616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276495052932) (lf 8559982879317617229832) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 122060555403356) (lf 1892455) (lf 1892455)) (lf 3277083))) (node (node (node (lf 10134610055) (lf 3195245) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 9372062967922403770396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271052884099144) (lf 103363622961166) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 138554371817700)) (node (node (lf 83417800140907063963435012) (lf 774706006654812190) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639541) (lf 9150395803058917769260) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 8117414153830718210074) (lf 16846151899) (lf 16846151899)) (lf 16980549861)) (node (node (lf 51131384569883) (lf 1026927930309902400) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905906333) (lf 8265096218100487585864) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709958095056) (lf 108862657576996) (lf 123709958095056) (lf 123709958095056)) (lf 8523849825)) (node (node (lf 99517413499013) (lf 9371720692151699734552) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 103363220307976) (lf 57729796874311) (lf 57729796874311)) (lf 1908841) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 8412471988117571960860) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 81373255860236) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 66527500509225)) (node (node (lf 1171595) (lf 3449251) (lf 1171595) (lf 1171595)) (node (lf 130854635823246) (lf 7379481348182792060968) (lf 130854635823246) (lf 130854635823246)) (node (lf 46734814781461) (lf 130851414065166) (lf 46734814781461) (lf 46734814781461)) (lf 1144045712428351662)) (node (node (lf 5838675991) (lf 1144021519011135528) (lf 5838675991) (lf 5838675991)) (node (lf 8254890043) (lf 9371954890327439704108) (lf 8254890043) (lf 8254890043)) (node (lf 139103322218715) (lf 120958896275516) (lf 139103322218715) (lf 139103322218715)) (lf 17114833147)) (node (node (lf 990895282651824268) (lf 1135023667417153620) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819226783) (lf 1117015860944175200) (lf 12819226783) (lf 12819226783)) (node (lf 64328208785445) (lf 8781713131959281877052) (lf 64328208785445) (lf 64328208785445)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 783712104586002460) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925339) (lf 130851279847436) (lf 1925339) (lf 1925339)) (lf 1117020816129196200)) (node (node (lf 11745222791) (lf 1135014318682636312) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950966136852) (lf 9150485872852442087464) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1098995421161226388) (lf 122055723565076) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 7584194641)) (node (node (lf 10330428896601853558792) (lf 1035935128356700206) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064504349) (lf 9371954891426951331886) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 127556637229126) (lf 53332690001951) (lf 53332690001951)) (lf 8389500989)) (node (node (lf 1335331) (lf 126456924340326) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 9372081032898448162936) (lf 1859779) (lf 1859779)) (node (lf 134705812644005) (lf 122059079008326) (lf 134705812644005) (lf 134705812644005)) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 4094009357) (lf 9298059818845317169180) (lf 4094009357) (lf 4094009357)) (node (lf 14966989007) (lf 127552744914956) (lf 14966989007) (lf 14966989007)) (lf 1941613)) (node (node (lf 10403094675) (lf 963877533110681628) (lf 10403094675) (lf 10403094675)) (node (lf 1396149973103722518) (lf 9298275998224501112872) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6241869907) (lf 120956211920916) (lf 6241869907) (lf 6241869907)) (lf 8121131093)) (node (node (lf 120409073901723) (lf 878307492936286266) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399599773) (lf 1008911877164236864) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699579551) (lf 127558247841886) (lf 140202699579551) (lf 140202699579551)) (lf 1139544861982818492)) (node (node (lf 95119098552483) (lf 7084252369413516525592) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217785703672605851654) (lf 108860778528776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208364209916567371814) (lf 129757942218856) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 103365704188044) (lf 8264952079822667284510) (lf 103365704188044) (lf 103365704188044)) (node (lf 15101206735) (lf 120955809267726) (lf 15101206735) (lf 15101206735)) (lf 138554371768492)) (node (node (lf 99516339626131) (lf 954870333990141982) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 9150422824656682041388) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 127553684439066) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16443547829)) (node (node (lf 51131384569869) (lf 1116998270033264704) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401632412) (lf 8486529204579442917448) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101296848) (lf 127554355527716) (lf 15101296848) (lf 15101296848)) (lf 8523817025)) (node (node (lf 8412526040113757855906) (lf 9298023787849274884120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 7305793433487435923464) (lf 44535120437257) (lf 44535120437257)) (lf 57731273498665) (lf 3375413))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 3154452519) (lf 9298167903037351002136) (lf 3154452519) (lf 3154452519)) (node (lf 110514274869385) (lf 120955406614536) (lf 110514274869385) (lf 110514274869385)) (lf 66527500754985)) (node (node (lf 9740205143286557491204) (lf 3342703) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 516143) (lf 6420241649148895789096) (lf 516143) (lf 516143)) (node (lf 6107603027) (lf 90169483231246) (lf 6107603027) (lf 6107603027)) (lf 110621361578709332567638062)) (node (node (lf 117108525703317) (lf 878300894658461736) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 9150449846254446313516) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605853) (lf 108862657576996) (lf 68725718605853) (lf 68725718605853)) (lf 136905641238713)) (node (node (lf 103914386186381) (lf 1144021520621748288) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341807) (lf 9150620998433449492552) (lf 4228341807) (lf 4228341807)) (node (lf 15772475619) (lf 8117450201319434911804) (lf 15772475619) (lf 15772475619)) (lf 8389599329))) (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 6641602571436743295004) (lf 3825541129) (lf 3825541129)) (node (lf 876623) (lf 84671790792716) (lf 876623) (lf 876623)) (lf 128108608659625)) (node (node (lf 147337511141389) (lf 3539325) (lf 147337511141389) (lf 147337511141389)) (node (lf 7583834159) (lf 7084387486198430908456) (lf 7583834159) (lf 7583834159)) (node (lf 12544308438262509879316) (lf 7231817312605183361044) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7584211049)) (node (node (lf 14429659287) (lf 1008900883859898412) (lf 14429659287) (lf 14429659287)) (node (lf 104466222637210) (lf 9298276000423524368428) (lf 104466222637210) (lf 104466222637210)) (node (lf 139103322218709) (lf 114362363281476) (lf 139103322218709) (lf 139103322218709)) (lf 17114816731)) (node (node (lf 87421577519247) (lf 123154631360608) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115624304824) (lf 9372081019704308629600) (lf 106115624304824) (lf 106115624304824)) (node (lf 107598678076773038304034852) (lf 122058944790596) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965370924) (lf 837755300114546716) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 8117414146134136815628) (lf 5436465223) (lf 5436465223)) (lf 893035)) (node (node (lf 14026924173) (lf 774704907143184412) (lf 14026924173) (lf 14026924173)) (node (lf 134702591025301) (lf 9150593959243499175976) (lf 134702591025301) (lf 134702591025301)) (node (lf 1540282755446358038) (lf 7305649324896429572116) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 958563)) (node (node (lf 101165338640520) (lf 878304193998700596) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311925) (lf 864790092018352180) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 122059750096976) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139105067180253)) (node (node (lf 15235080355) (lf 136352529055856) (lf 15235080355) (lf 15235080355)) (node (lf 11953940559313576148996) (lf 8117206978352254140424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134705543946405) (lf 8781695123058330501190) (lf 134705543946405) (lf 134705543946405)) (lf 3227925))) (node (node (node (lf 4764803079) (lf 3539301) (lf 4764803079) (lf 4764803079)) (node (lf 7315234853) (lf 9371954881531346681884) (lf 7315234853) (lf 7315234853)) (node (lf 13893165199) (lf 8781695091172493295628) (lf 13893165199) (lf 13893165199)) (lf 13429734148749317144620)) (node (node (lf 945840594210685075) (lf 107212853608476) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1564823) (lf 7379481350381815316524) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 114359544709146) (lf 6376087579) (lf 6376087579)) (lf 7852564565)) (node (node (lf 8043618172539877081226) (lf 1135014320964337722) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 1035933474928508992) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 130857722298476) (lf 1843297) (lf 1843297)) (lf 140203773386943)) (node (node (lf 125906229436579) (lf 6641602569237720039448) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 129751499767816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407277777063) (lf 3457321)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 9298275989428408090648) (lf 11745435815) (lf 11745435815)) (node (lf 128107132035269) (lf 8191345235418162102280) (lf 128107132035269) (lf 128107132035269)) (lf 62129454227497)) (node (node (lf 10268778631) (lf 3473779) (lf 10268778631) (lf 10268778631)) (node (lf 7449468943) (lf 7822194198753371848744) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 8560136005003482988558) (lf 14295916691) (lf 14295916691)) (lf 140203773485231)) (node (node (lf 6641530511650192507012) (lf 954870334661230632) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 900814490990870572) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 122056797306916) (lf 68725718556701) (lf 68725718556701)) (lf 136905574121656)) (node (node (lf 121506572181645) (lf 1117002671837872200) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575611) (lf 1144024264971518024) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 114361826410556) (lf 1876069) (lf 1876069)) (lf 8389402689))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 8264916049926136627228) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246157188972610) (lf 107761535320076) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 136904835899593)) (node (node (lf 774704907278172292) (lf 878294296514854936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834153) (lf 9298023796645367906344) (lf 7583834153) (lf 7583834153)) (node (lf 134705007206597) (lf 90169885884436) (lf 134705007206597) (lf 134705007206597)) (lf 925807)) (node (node (lf 14429708439) (lf 1116999921515298860) (lf 14429708439) (lf 14429708439)) (node (lf 137451705688218) (lf 8265006131814288850990) (lf 137451705688218) (lf 137451705688218)) (node (lf 1135030266232520916) (lf 127556503011396) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9372081034554964132026)) (node (node (lf 122606218043535) (lf 1135030264486920288) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953567416) (lf 1135032458745348196) (lf 12953567416) (lf 12953567416)) (node (lf 130307497681093) (lf 8560280149878373056580) (lf 130307497681093) (lf 130307497681093)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 368677) (lf 864776897878818844) (lf 368677) (lf 368677)) (node (lf 6375989319) (lf 8707745985290935238668) (lf 6375989319) (lf 6375989319)) (lf 1007723)) (node (node (lf 13959807116) (lf 878300893853155356) (lf 13959807116) (lf 13959807116)) (node (lf 134702322458773) (lf 1026913081534218280) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 8117414150532183326740) (lf 122609976533143) (lf 122609976533143)) (lf 2007251)) (node (node (lf 50031738724379) (lf 954870335466537012) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187765) (lf 864793390553235514) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025162911) (lf 1900648) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527037)) (node (node (lf 55528357437477) (lf 139651063988336) (lf 55528357437477) (lf 55528357437477)) (node (lf 954873085387358340) (lf 84671522357256) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9003056068993060733092) (lf 127557308317776) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3539303) (lf 10134560903) (lf 10134560903)) (node (lf 33538124849165) (lf 1134992876326748188) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 8191020979543525720078) (lf 1712209) (lf 1712209)) (lf 130307900350637)) (node (node (lf 46731190542357) (lf 1135014318951071772) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543157) (lf 6862999537914772619308) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 7231862351899992031258) (lf 16846135515) (lf 16846135515)) (lf 16712114405)) (node (node (lf 51129237069845) (lf 963877535526600768) (lf 51129237069845) (lf 51129237069845)) (node (lf 103915996946589) (lf 9298276011418640646208) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510321745) (lf 107763145932836) (lf 6510321745) (lf 6510321745)) (lf 140203706269886)) (node (node (lf 99517145063557) (lf 8264916047727113371672) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453701) (lf 8117306057544056471560) (lf 44535120453701) (lf 44535120453701)) (lf 1071984270166999206) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3309885) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 7084306414808068325404) (lf 11745419399) (lf 11745419399)) (node (lf 1044949476249747652) (lf 81373255860236) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 66528037642313)) (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (node (lf 104465350049934) (lf 9150359772062875484200) (lf 104465350049934) (lf 104465350049934)) (node (lf 8043744303020015894674) (lf 8560172033800502018062) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1144045712696983726)) (node (node (lf 7822230220957683957892) (lf 107213658914856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9150449853405299277976) (lf 9371900847131911159852) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492372788973043740) (lf 107764756545596) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389615675)) (node (node (lf 990878240020267148) (lf 116561319690324) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819325103) (lf 1008923971792142422) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 130854501072956) (lf 57731139018789) (lf 57731139018789)) (lf 7584096321))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 9297933718055750565916) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695883) (lf 122055186694156) (lf 1695883) (lf 1695883)) (lf 1117020816129425608)) (node (node (lf 1216014783430647814) (lf 1008913529116033048) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482805) (lf 8412616109902717845544) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 114359142055956) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7584194665)) (node (node (lf 13745439023113) (lf 900827139535339566) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026781) (lf 1008901981559586862) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232471708) (lf 1622086) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 68727732019261)) (node (node (lf 999903581552459926) (lf 1117018065000661092) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 1135043453861691504) (lf 1614019) (lf 1614019)) (node (lf 130307766132933) (lf 8781695121958818873412) (lf 130307766132933) (lf 130307766132933)) (lf 3260685))) (node (node (node (lf 11074117765) (lf 3293533) (lf 11074117765) (lf 11074117765)) (node (lf 4094009381) (lf 8265042150715703230492) (lf 4094009381) (lf 4094009381)) (node (lf 6375989263) (lf 114358605185036) (lf 6375989263) (lf 6375989263)) (lf 16040943843)) (node (node (lf 1812111379) (lf 878307490923020316) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675319459988) (lf 1116985074618597416) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122060220711062) (lf 8707745989688981749780) (lf 122060220711062) (lf 122060220711062)) (lf 137455329886418)) (node (node (lf 87421711769747) (lf 1116999922052169780) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399665325) (lf 9150485886046581620800) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612375) (lf 127558113624156) (lf 140202699612375) (lf 140202699612375)) (lf 1139548161054703804)) (node (node (lf 88255274378863047984037892) (lf 1144050657881211000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 90169080578056) (lf 1630279) (lf 1630279)) (node (lf 61029942616163) (lf 127558113624156) (lf 61029942616163) (lf 61029942616163)) (lf 3293467))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 9372080982320913285148) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890756686) (lf 107761669537806) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 130307833233580)) (node (node (lf 83418980840616371454885892) (lf 783713205909569566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543145) (lf 9371756731943835041836) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 107762474844186) (lf 14967070875) (lf 14967070875)) (lf 16980549845)) (node (node (lf 33537050976269) (lf 1035935129564659776) (lf 33537050976269) (lf 33537050976269)) (node (lf 7084401006900703232156) (lf 9298113886230101524552) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101313244) (lf 8781541981979301953572) (lf 15101313244) (lf 15101313244)) (lf 8523849793)) (node (node (lf 125906229502117) (lf 7084360455804573614104) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 8117414143935113560072) (lf 44535120453641) (lf 44535120453641)) (lf 62129454243941) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 756690506821730332) (lf 2751782921) (lf 2751782921)) (node (lf 1044949476249747592) (lf 8117234002149041668108) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 108807456308923179341512744)) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 3154485289) (lf 8264925063722461151272) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045637) (lf 8560280120191559106574) (lf 64327672045637) (lf 64327672045637)) (lf 62129856946281)) (node (node (lf 5838725143) (lf 878300894926897196) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751533025091610) (lf 9371972904725949218860) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 123709890977949) (lf 122058407919676) (lf 123709890977949) (lf 123709890977949)) (lf 16980599019)) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1135030259722092640) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 108864805060676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3260753) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962452104) (lf 7084360458003596869660) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1794187) (lf 7231862344203410636812) (lf 1794187) (lf 1794187)) (lf 1117020815994978472)) (node (node (lf 11745353871) (lf 711654512359882780) (lf 11745353871) (lf 11745353871)) (node (lf 11363716797751741415444) (lf 9298059825442386935848) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002017000365523092) (lf 127553281785876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7584161873)) (node (node (lf 84122774184073) (lf 107214061568046) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860085) (lf 1135002771931398190) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 129755660517446) (lf 69825364451415) (lf 69825364451415)) (lf 8389369917)) (node (node (lf 303139) (lf 1117019164512288870) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 127556637229126) (lf 128108474179749) (lf 128108474179749)) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 7315365933) (lf 9371846795140289593372) (lf 7315365933) (lf 7315365933)) (node (lf 16040730831) (lf 129751768203276) (lf 16040730831) (lf 16040730831)) (lf 68727060930661)) (node (node (lf 14161191059) (lf 1008892087766876188) (lf 14161191059) (lf 14161191059)) (node (lf 1564857) (lf 9372062974519473537064) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 127553281785876) (lf 8255152219) (lf 8255152219)) (lf 8121131061)) (node (node (lf 6862900449933387776138) (lf 954870335869190202) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021037) (lf 9150593972437638709312) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194702) (lf 129757271130206) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2089087)) (node (node (lf 99517145063587) (lf 8264852997332330070040) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821732469624815622) (lf 1114120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208337187768711561254) (lf 130857453863016) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754989961380) (lf 8265006123018195828766) (lf 129754989961380) (lf 129754989961380)) (node (lf 15101206729) (lf 122055320911886) (lf 15101206729) (lf 15101206729)) (lf 1957999)) (node (node (lf 117108525670547) (lf 107212987826206) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639529) (lf 9297996777246626889772) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 129752707727386) (lf 1810525) (lf 1810525)) (lf 16443416757)) (node (node (lf 10478164998020038606868) (lf 1116999922857476160) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9298010295745849426076) (lf 1026930673720262728) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040483) (lf 129753378816036) (lf 6913040483) (lf 6913040483)) (lf 8523751521)) (node (node (lf 8412490009117514285188) (lf 9371810764144247308312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 107761266884616) (lf 57729259970569) (lf 57729259970569)) (lf 66528037642343) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p29193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196432b86d69c8310047204f1b813a3c6a79dc339048d371622584491b893ce61418b049e6f13ac75085629e6b00c422147678ece158a799c72306513cc61de86d69e5f381c4394f2d861a0e9a795c56b0a293ca672988729e4f05041754ebf884a3afa792c3b708223b9a3ddc8190f753c8e3fa82b29e431fa445087f290a7228c4294f1f81023c7623780d29e37030c03680d29e331bdc3ab4f17876e01642df83d09e2b027c06e875c9e2700e47834f1181ba13dc0b04f0f80720292786c4791e170ad4784c7f910813c1e2138ef29e0b09a41368d9c9e0708c404c47d181461ec43d988a111461f443d5815100120222780c03901113bfe088836502291f5644187d49dfb014c04c4efb80e6101c1f34ef98b2a35ba77bc21905313bd61368ef39dde0292778cee110ad3bbe70086689ddb217443c86689cb300e41148e589dd7179420283e68ff321743fc4eb9808a3ae2774c3b91bf20bac1f383e9041a10dc23180350926134a773c05d09620f3a772c20903d53b8e02080a91c02199a770c85d10f13b7e18881469dbb10d421e85609db704ac2694e9587363a524e8c35705a60b44193805b03c6037401a49c5820a260618382d292fb26044be89d10f1a271276cc1bf1bfd1ef63de88a10f5120de41b842e9daf207c41d4ed58f7620644214ed38f6a3b4604487ad912a1eb247dc29704321a5247bc8f711ea090447d4ecf8f7e3b3645188749d970c547114e65805a00ac00c8021086e049c73249cd8ee21e144e649d593aa1dcc4e24ec9829a0c7a763c09b1d8b02740674ec389ce06840a84ec185ce0eba75fc0d702a13af63df881f9146207a75dc1511c0e1ec275cceb301453ade31a8e6e9d6b122c26a4eb3878a3ac63dd8819104d3abe41688950f8122a607882bc901f22a44074ead841e0a5c16f82389d570e7414b4ea382e6329a74fc09f06b63a02736c2110be130a62d486d6935706e415e49a786263a4a4bcc393075d25c617a8e9e913b0e7c34c4897912e269c4e2879512f1225e4d588970f2225c244bc7930f2a269a424c89d1cd9202636e8dfb0e0a225c42447dd8df20b520d2c1a505ba20243ee489d9d4622724d8c17b185120161cd89b08f4b1e944024ea98e3a1da2472c8d50f262392753c16f19c9227e44f813c9d1b0d9c18189c98df20b4a4a6c09f013600a400c8111022a0dcc0cd48cd929a3a3446648979152225a4c0c9810f121e144bc498193921e4c4c047e791121f9a746c0ef1d1926c604f8729065d2616476878511c922764c287951361226e44e889a9d4b1bd43ac489f8f46227a751c77b0efa25c2750c71d0ead249e13e86730401248e1b3837112461e5449342ff85fe1b7c0e68e9f8e0a0aec0dcc7ff113106d60da82e703713a760b78c209d1b027c04d8e8c999f1b443aa4ca5994a05cc6674e9b8df21d62746ce8d194521b61ca83ae9097212c444886c9d331bbc74b82e10e15222e37983090e151e9e3d3888b0d911f2e74387ca9d2f16042f847ff914a1ffa74ac7290ed9201e3d3880705b921a645488689d271bb43854e918e3a1b5a4d5c97d0f2e26aa747c1fb0ba13a3660b87cd82e632ea3d1c7a30f993a2e39486d69d131ca46fb4e879152212214ec71d0ed50a6e14d82e505393a160e1821a8f93220c3e44e83891612f23aec4f102c11d6e3ae86cb0eb53a06391832c9cff049c73ec48b09a5174e3778e668b9b1b442e54589842a16242f743b18d961b4c25d41498b9a1b342e9414382920b8c0a143ad87620b7c1d64e7b86261bc43874e7996c62e843c98ba49cef2da45db8777177139d637d85c890e30e543b647a18f4221c243bc877104322544104e73861e1c42738c05907a1202644e880887cf0ee41f34e6f86261c42736c9d513561e0c4be423f847e0b9c3b744c189a60b9c3b644b989721b3c2604e6b8d961b4c25b4e69824e051a11fc4d30da61da211dc23b05c208fa733c3130e1d399609181210ac210fc01a4e63862a1c42730c2191cbf16042f74e5d8dde1c2272dc04304ca396605282b11caf1ecc45187f49cab0fe47134e5391421fa2728c3b30b2600fc1e34e4f8d6e164c3334e4d86060eaa725c5151c931edc723c88310a939161d9859b00960f1a721c6f50dad390611480889c7f00f411280888fdf1e843f74e3d8ca2110a71dc3c70f3f1e7c4104e39904a1f8e42e87e29c6f13cc36b4e358ca219da719c0b71c0609123f5c8a30fd538c60358e2f851e02da716c0b71c07380c3f54e2b89ee110a6ffc0431bfe0292714c04b04420fcc713c06701111e663d887990fd23896326828b0489388e376870c9c43162410a81c89c3f0c4c11b4e1d861a0eba3cfc79f0f6a0292414c8a11051386e35286669c33191c3334e1785ba1ff445488069c2b1fa445087b09c2701ac05b4e118f7e02da707c3a10e3a040a706c0b7084e0912705c7b11c1322843de4e0791421f42702c7d31c07228c3df4e0190f221743dc4dff83ae37f63da87e1912a1f826fdc485098d040e2aa876c81f303e408180349bf308441754df787360cba6fac39b0e520caa6f9c46d018507ce0f081f3006937c618681469bdf1a446f6c2190be537ae6f58bb10c1e2b526f5c5f70bfa2b5a6f4c5f70bf62e2a6f3c2110bdd37962fb857f0b410d0e17781d306860aea0f5c57f0bb907760ee81eb0069) (ReplayFast.packedGroup 6 0x401e8018f42a00b099471490039ef63c3a800c17909423ae27ffc7b11ffb38247f44ffb80160f72449c7b90f621fbc70488929ff3002c05b4ff7880e17147c84ff58b2e0f1a7f9c4a107893fc6248855709a53fbe3d880a89fdb017c2e283d4985316d46144feb8d563962418c5a110c620c27f4c2891c253f9e21a86769fcb38541224fe38e62145a7d7c4591f5d3e3611483ff01123e341e24fe189c2054a7efc4cf02653f763dd80a29fb7165c1ff83c69fb3073c1e34fd78b8219ec37b83d49fab1bdc3ac4fd390521ea27e8c5c50cf614b41ea4fcf891e039a7e6c00504893f2e06b816f02a13f2670480b49f8f1cec35d866a9f8b06fc1224fc38daa17427e0c5e507c538ae2348e2a9f7f0fb42c783d09f7b0f3c2e5c6fb0b953eee2c7849907a93ee639d86bb0cd138461448e110fd6191c144882f002609127dbcf8d078d38b61448e2d13a93ed61f983c49f6709147d8c7f1106d3ebe0328e2e9c77071471d4fad90ba21aa7d5c29104893ea62338079050a030a7d3c1c300693e9625686d69f4705e402080a89f4301741ea45c78b66171c36b41a3834620327cfc4a107913e7644286849f3713847a44f998bb20f727cbc0dd02c13e5602e84b107a93e4e2028ee69e7f179434c4f3980ca02d2775c26d1e1d3aee23283e49c7716b42f0858c9bd3119c03c80c29b8b024c1f249d58c8e0a2412349cd8ac625c6394839b065122961478e1291470684761800901692286321828f0d0d22562f283e6903301e440c4893816e002c122489180823aea447c4471e7d22362238f3891130ecc71d487d8dbe25c23b3c4690ecd21964e689d48f9b05ac3e643c587660f121e4c3b307910f0e1d983c2878f0ecc1e343df876a0f7a1eec3b507b9217e2fc8de887b70ed41ed481b888e371240cc4651dd5205640d88148f9f206c3e747f190321fc23f2c8190fc91f6640c87d88f8b20643e2482f914620ba00ac8a300291f7e45187de89d3217c274484d90be2132422c85f10891f6e42f87da90c72224432485d914a223242dc8a510c5205e42e88168f3b22543ce482d912a20b23cdc8a10f352146450887c906b228442d46c991261b22419c8910d9120c644786c889d32144274442f906610ba417c831085d202e41a842e8f3720bc21742dd90160b7200ac79b00291e763ce80149eb30ecc1ff8593007e3d62709c4531c253e4602983d09db7124c76d4e998c463a623aec09f0eb9058e04f816282bf027c0af4165813e05920b3c09f02cd39461ff8e5087d70ee41f543e387720f8a6f9c09d1be5030e04e80c282c3027c0b044978776125a057c09b015d0d0e374834287d30ee41f443e587720f922c6c3bd0b190f361db83cc87ab0edc1ea43d3876e0f4a1e8c3b707a13e2e1db8f8a9dcf0edc77345d38c62174a738c3b71ce13e3e24c85309d7705ac06b8ebb01513e3640f87aa9f17017c25785c707a93e2623284429b3b13bc6ce488590ba22127c3c5ab0b761b5a7c2c3b7083e0f42771c64704c23b8a7c1c7610d0d3e0602d81fe9eff190c3434f798b1e19aa7acc3c710ef21dc33347af90321eba79fc3f508e93ce61fb84749e6f1bd43ab4f1380ce3c02102c23305d507f6102801d03f93c160d382ea9b3b13b436b4d458fde1f5a406c2dd10362032070cf5901c11f4e45187d299cf35140ba8ce699c700bc08a4bfb86160e9a222c63f0c7a16042f94423883218ea070c0e11a6a1af469f43cf876e0f3a070cf391a6e114c6458f391a6e113c68f84451eb6108c0b4809d1e7234dc22880c717f6348c62484f703560584011803101ca038426a8df308861a3c2b24c49985a34740b98ce297f73d6c06480c7088a108c0b48f391a6e114427585710a6214cc37b873117f63cfc79b4bfb9b3a31245fd8f051e25108e79c8d3708463de27bec22901153dee3d587b391461eca7bcc44f1b21108e7ad80c70845365e0f6823a90f30eec22144239e7230b479c84231b2a09b405384270f72217443c8d970cd13dde1db805f07a13d0e01c8f649b0f1cec6c34d978e763472211cf391b2a3ce46168f5b1a6e3ce42758571088a365c213826d014e1ee442e88790cd21cc47a1848107da108c68b4f4389d614bc299809d076e12c422181950cb206ac2b187670d1e3d0a6cbc4511b2d3c4604f8f10910725cc4c3877b12fd215642a888310453dd627585309ee71c9c3b64f478e8619a23e8c0390fa12b7656e8ac90ef62b823f4cf470fd13dc616f82989edb1d6c1418b2286570e641954c219eda05f40ba8c209edb30d40b88cea9e7f06bc3ab87631e7d3ce679c8d3708a631ea79ccf5b018e3db41d68c3b04d23ce27b7c4b30dae3cf41de84429edb0eb41358f39874a3ce27b5c2e105311fee40c87fa9ebb005c7ae4f6982a6003c1244f6789161b5a7b2c2291ca9223644686c89ec701540c08f6181ba045a7afc02503fd3d7601281fa9eb734dc7acc4471a8521d643a88a31e453d5e1db84131dcd38ee02285931c753d5623f8b549ea7144c7a8c8531075023643a88a31075022e046800101153d3e1f684809e9b0edc7a6852e9d6712bc2548f3c8847011421185330a5e05a424c8eb301513d3625784a91e813d2e2af812f09a91f1e44a87c69e93035c0a94f47914220727a2c20f05313d0e06180230652059a7a0cf3d08853cfe75a855e9e7b)) (q (ReplayFast.packedGroup 6 0x3672828c04520a1464e0958034a32317ac1f5518f8d86287a8c6c44d08e945f676b8474a2f711d40249156946f45f48bd4a31946628c432f8a36a31718643018b8695ab180430b861b15a94626022879f0789461e2238474a30b00f48c1c0650111460603d83e6a1e3016c0874f8d807e3e327adc2b31eb61fe48784ec381ae05b4761517f8566438c7094ec3a07e3814761517da2fa45fc30d860d15a145fe8be8ad70c2a2eb28bec6170c3a1844567517ba2f645f45bf8613171545f63078619170145ee55d8abd0c162ada8bcc6c3111d45de321844b0f3545d635e8476a2e709b43528668a2e305e48ad916f9c92144a8b6c4db089220ba8b5c06b07b945a63f78246a2cf1eec4434eef9dde02a28b2c06b07b53e6e7cd80f7067e145a7e5c4e11f95458e42a8516a2c33b5423b515f8c8e09228aec35b0225456e02081790145456603383daa2af3b5c1e2515582e6454e02280a2a2a31dbc3b482df0d961c32602c3ef07e630128a7c2190bdd45362a68870a29713dc0b14213806a084c17551498e3e1c842215147802e009410151458516091a8a1c40d00e622528a0c3ef08e539ee2e98e7b07a543be021859521dd44fe38e8754a27b1b7c382471b8e360c7a89dc365075544e637182f9068e22a289bcd2b226b1cec69844c18d961b3c2a684c0938b0dcc4e25133823603c409d5131884e20f423a512f8d7a2232896c44d08ea210c05b512b8ca219e2894c71d0ed93cae26d8f2aa197068427390cb0169449e2758469088543b602f90eca24b010c13880a4a247112c3548474a243210c709511fa1e6223288ec4972061446e32087310cf144663cd88730cd1445e21a8edd0abe0e843b551158382082c12251138ca219d282fc65120be110a3f3c7e71001427e84f8f96a0b341640b0511189d61582887c43d0ced44362788530a21710f4298510980aa063c0575107896a3e92882c4f7220706047cb5101a1ee11ca87fc4f102c93f267e487a8829f1fac3d9864704c220bc05380a5029e001412450318cfa19dc38f9030a1fb16dc71a50fb8daa196a87cc6550ca612bc25486d690871f1442147e584b61ad432385950cce40d43f2887aa1ef1ebc42150e5a1ca0f7276cc2591db143b62e28f84a06b06fc0eb482b888e00e48769035105543d627c8496a1e720b441e482b80ce1eac41590f28ac311ac2b050f387ba180c78950f1908211d2877c6671c020292876c039111e43ae76a80a4a1d3138441750e780820292872c5fd1ca9203640684c681730ac405c90e39c121fca870c3b90b0a160401a83e907ce118c76d4f0382823c0a86fc2891c12394c86ece2f21b7002c85650d988c639fa858c3b92161435e23183e6a1ab0c1c0a250d389ee06ea868c1f7022502ce3f787c30165433e12a84531c594336328869aa1971f1441b4ebd807e114c1f98f391d7a0f1a788c1ab1e21432621980c11f2d3e767ce880aa18f0f1c41288270fc61ebc862c1d7001602227dbc3f3007e3eda861c3290e56110a7acc6b71eb143062c787310cf542fe2c78e709c7338e40eb4e4f84aa393a812c451204942f63d780889f6f38a42cd8fb6a17713d42799098a173161485bc213039142d60358453016942ce323882e842b160410a81e5039141062099040a16311947a050af851e02e2856c64704aa0912855c2892153191c12250a782ca415c0b04e2f88b238ba852c2e90531428e3f483c6a14314cc29886f70e3e1b5a1cdc72907361daa84fc39902c93fce0248ff2a13b122c25d509b89f613e484cc5af0b821b5a84bc8850f8542562cd8e1aa127101c7735091825e135a70dc6431c35393e3238e4ea11f11543cd508d878225d2845c1bd1c490a4e149829505d542262559032a10f06bc842c1b105d5420e24984d4a1030a8c548507f830a41f606e8164a0f7110c0b2872b065141e6275852ea0ef037c2658496902b079c01a46c9863e2054364507585be06da839c64d048941c603a807705d53e662288f989e0b06a4782506f908a20ca836d033088541ae4b88166a0d325c42b25067804a0802406c80d109d41261dc9048a0cb04fc175506380fa0baa75fcebf016941861cc8328a0bf0ef48064e0b816a382c051505d8e9a12cc29a505b8ca238ae04f8e2aa0b314d40b2905787323cca82ac5c51f2922261308888a0a701940435051a06e028a44ac4651129413e2db8e708f3b0a240df8e0c81d706fc12781d501d61e72826c5e50c75412e13c8057015d41263288f88a08f028c3e487b6a08b09940525043837e090a80fc6f3203d22460d08890a08316dc7c8503f88ae068405c503d821e1bfc088432b8e460caa81dc04504ca165c81cc0a5206f3ac41e350358f660292819c6552063194c36b502f821e044437f82d0a05b0f7414285d50d3140ae12c8fab8c9a06fc7d5502984a6193478787bb106d046608c81d4a04f367436b8655088538ee04e846d0ca216e471d50258c9a20ba811c611144140861db84429e7f19442328f3ea03f0c24386501d81be125a80dc02f03fd40662e28f76a007099411090031e253e067c082d282330adc089c1190036044a71dce3b2019405e7878f7b1e0140562d785c10796367429a90138cda110a808c4f90dad403e435885b0b41403633a88798e9a1d1c6ce88790dad402e02d81ff005e0442804c3971e65) (ReplayFast.packedGroup 6 0xee403e8fa6a477049c0a246938d1e1a4c22151c58dd20af2624c09f013630866108c488a7b14f48e252398dfe042c4c0523784161a0c0f548fb888210dc04e88fb053548d640787fca4670e3c1d75231872e0a5a917c6e5057948b618182d18df20b42823c30f1c453a7e295857c9ccb096c61d4dfd8dda1c2218fc717063d338e1cb832e91d30e5c34d48c78056006445fd01f1cde08021acc09b019d06d612d8c4082a7394c7038247048610b400781528053026c0148c3281eb210c81f4029813e23a41668359118e00a44748169003203d404f82cd0222232c1ac82b7088222fc2938ce3036a010c0df80a50f721f8c0ed858f0ce9338e01488e902d2006407a809f059a044446584b106b20adc0da8d291aa2010c0df859b014a248e6fe81da917f23a404f88bf119605a421f853306e2407c4914c6d82e205dc655499b84b209846bf4985873e44a247bd22f19d123a604f809b203e23a447b897d11a20dcc4cd48e9a03e0eb41b28367130a23a24cdc52b033523de80f889691eb163c82848f188122252476c6c308e9239618482d291bf338c6ca48d586121bcc168480b88a6202a468c8e511d1232e67481731a95231e12c81b4917f346c1acc17119d10b36674816b197103d607a8ec6836b346c1648d0a81eb027c674809b18660d6416680f5020a042c0b9809f013a06d445f8d4a86b30b3409180f5020a027c04e81b306b20e841c988ed11e21ddc46a48bf887e15c429842cd91ee232c07a8105021610fc04d809d18660b340b881731a36352c16485710a6a342c917837104b223d2166c09b186623dc46580f5020a0c1c04e88bf245e15c46a5835911da1cfc68d82cd05921c3468588e904b21e24463836311a90d6604d8c3301ea04141ac48cb81ea0414085843f013614c46198d4b02e6237c4cd83599d3e234418d8d1b05920dc46858259118d03d61ac9047060e04d415b814505ce0ba447b809d052e027446580f518d9232e65c816b119523de04f8ce891970a244654359813e23dc1ac8ce891ef027c04d819486b30c1c04e922d06de0d647638307013e026c04e8145032e048c47b85711cc923de47b922f98f606846a6522d828a0b9c1748296a08f026c619492d8ea619e2491c923125903d602080d702d6411c07a499ba45a142c286899aa45b236428488eca4570ee41dd91ba9d5f3abc7cc522985ce134a6a2c4e1063647fc6a29144a44f0da41d6522580a20b0c11881faa2434484447522383264832910c189015d487e0df8e24a08b010c822521d8ea21b5a90bc4eb08ba485a90dc22104ca0ad206cc0d90236054290cc2c3046607ea90bc5710ac5438e7d7828f21c5467e704919ea35f115c8d752158512484e8f990e3a1c60ac2906c0572419484614482b0a41f06a406e907aa41b09d40574249874a09228a2c64d22890c4618882368857019c1fb842b11193c0e0288f02a417072401a42458c9a06fc12c8685240209127a8cf510a29482621d8034a40f40f425b81109ebf005c7af5205804a16241f352038d0a48063f888869fa7116c2058e5580e60f9a3ebc44d00ca11d4215d0f7011110a641d8476869b019c1fc8e551fa63e62124c73f069900462148011085647fc18d87d70fde09228ffc31b02ea054a8fec2c903f547ee03c8894a3f3060c78851f7845a070c0fd51f581b604fc08a51f3851202da8f8c5c30b621b5a8add16122b547be2b4844908ed47b602983d2857f0bd415f51eb8afe177a8f4c36b0eb5479e23680790bd60f9a872c03f107620e441e881f10521eb487283c6a3cb112c35184769e6b027c27d83251e69478e20484810a9a3f027acc6471eb147862258474a3bf094c052464b8c86192c418517d87f645f48cb51dd8b7240b613c8e34901701ac7048829205a02da3eac1ff03fa071416586d6885f191c12f831b085e202c3ea87ef02a6003c8af51db84aa1af43238477011a199a8ecc03f07fa0f128ebc045078947562098f90a3a7100c1e646458afe164c3228fad03d5445688a81eaa3a3019c1ee51cf84da02927c7c1691f1d3c1e1368f06a39b122c8e5c12f09a547262dc867c9fbb100c1e748598a2a3f7442c51c78dee12ea8e2c11f1bf5418e03d9062a21b062488651c38d7e11e28e0c093028546fe3d881711145440602c83d49f1344040434cff80ce0fcc0434ce3863633fa5a2c02f003a045251fc05b19c6080a253c485094d27de41f847293bb28fc4ee80ef01da2d124eec9f713b927e61dc8f8893ef27dc07989f8a37b01e423383e49f8311947e051bb824e13528dcc2e705be051a23ec3e508fa118c2bd4f359e6a0592833c01720cd46de22586b108e946d602d8115236700bc1004a4b88a6459251fc9dd147e03c452551b1889a11ca8d7c1a11e7146b613780a8a3570644089518b8a4e435e37b875495f315541d0876e95e3064c057410989aa435c26940fb821203ec01a4a2b8b8e017c1ea4a2795f22bc4513833314552bc657c8337067a2bc255ed18b157a17fc55c4fc980ca3f240444af994522bbc1a28af8a35346a46dd83fd1b3d46a61f983f71b49049608f8808824304940908034a34f0ff401f8086a34b011405251a3889a02da8d0c223159d467e41c8474a33b01248cb519b907211da451ce071c12115c45151998f6620ec23a51978b260fec1e351958b52))) (q (q (ReplayFast.packedGroup 6 0x34dc01f883b103e0f1c2c8859923b220e44148ecd0d7a0ecc215915923a21214772886b10ba4d3438a90b2a66f00fc41d881f078e191c12a9336a6ab37ec4258ee4a6a74d3c2994e699db6045c08883071cd14d460e2858ca69f1cc49a6464580ce19129a6c64704aa19a29a5c18d24194d262448fac894f121483784a6a68f09ac3a193458c8619a29a1c7630e5d4d060c78534a67b015c13a933ca67f1a441f5533d831a0b2499dc117005e080a83ec18120f9403e2bf900f0bb91916223803f107620e441e881f10521eb48ec83c723a2456404486e70412121432251318d7a44c299cc64304aa0a2c33482b30eee1a1a99bc5910b3200fc35e83b3225e111c215883b10723b3440f882f105219a48ec84870e2a4744990c85d10d63b92842d2ef01a53ca635b8f288283050499045e7852637cc2f39084a66b0dbc100533389c245da852c2e721494cc672990ac9a23166c2c98d10a65f012c2cd826710ed4cb63588de09e1311d478482b0a657012c7fa532985ca06da993c231045a0baa992c18302c94c8e2c78e18953f0aa41508a9ea6430b14878531f827e036c099531d8c8e096c7e24f298b26191c12a8f29000a21da98dc841110a4bb2898ce450096166c1338821226221da98cc4e1085f05d421753178d863772794ce4f1e5242b298ace4f1a9d46766a7919d19710e5e1cb8298a5db1934976530380a208c49815313833e3ea2988c02f03f54c3e0d8930d852a37a2983c2671dc2191c9838e189e8f09ac7a3530b8782145a984cedb0069386612a8e18a60f1fbc3f19035054a3f1288cc6430d4a446292ec7e30f5a497207bc00f01ed4c1614a81b11be54bd6133864725e94c068bb8838840b08bc10252f5a6024bd2742c4f10a69179e2f38e84a5e74bcc6a15303858a07ea980cf291f894bfe76687f4a5fb03740c08110a5f703740c190f0a5f309d495252f7831213c40b152a389ee4a8a979d2ef25e54bd62cd82670ccd4bce1fe8bdea5e3428422152ef818a30ca976c28b0d094bae1f78dbea5d3060491e52e787f6302a972c85110e5483e3a88d9ca0ff13c49074ceb89e241fa40ac06d00f210723e6c7cd102a328e0bc8cea902b1f3465141f983f2205280dc01b20354b8e0b280e520654b860ce92a303353926022817325be392405452df89c205cc28a52dd83564b6e6f9802302cd4b6621e8678a5af4b5c0be817919614b5e68e817719754b5624584b6a5a702a475883c49bc7112c2248de2a5a343ac23a52cf996a3fcc69c52cd8896111c6a052cb8ada3582964c5971c7306fc71c52c799723fcc6a552c59aae05e465f5073837e41ca961c675087a14ba960c45122b14afe273879aa11f136c326908ea57b145428c8425078211ca95dc129024643c295cc3ef08e923b61fd88eca56f0fbc8c352b58102034a959c0dd0306016c1648116a02313ec80852b1808a477a957c43d0cf54ab641d91eea41f027478a8185241d4aae7118638a55310841f352a7803e00cc0fd52a5858607f2951c0dd02cd3e0e36586d10b9d0e0609782ea82b30de40ac8380976b11547c146a78bb21a9c3b08bb4a5431bd42e7529f9dae49b2903c2c903f947fe09592069c73012c71c51e388b6478a865c457219538b612a8e2c8f3b093c3ce4d4584a23512448c4e7112144ce1799132a1df09c487750cf80d6433a450c6a51141459622991649eb313848ff48c79cba231a008c01300212b5612a8f58957b2b5455e482b87f220aa89dc30322753f6e01e8fda9fbf01ec7ef5001876640024eac25513a93e7e0248f9ea517162c94552378bee48da8fac04f23e947de02891f6a2d7114c8b542bf8dbe0afa8c8c465232144f617a913c8e370e2c38d4ee58bfa3b9243bc877078d4a7623581b1073e030a916c36724594a6e02c83ce938b1be44e25299824e3ad294bc3fb25274a4c23a4f819f0207f294ac09f09e227e2949ced7078d4a4609181ba8a8f1d842a3528f86060eba946c7531d5d151626d8544a5171cac32d5207824e1334903489d913a1a52944c5810c4e379a8fec05b23f945f635a917ca3af15bc23b4f8fa3ae3e3c8a94eb987663ae2943c059015d3c560c28f14a50b101c7c8528388223e42940c6b70ccd469e03391a6a4ff111c1fb91d0a12b099c84a4eaf89e2062c29a4e3180d6114c7578e30a4fb16e40ff527b8d9a1bbc93cc5f30c7549de18a870ca4eb1b0c890489b88b60f92408c89b102149ce2318442a1b720e4704883b0fd60a2486d91f2a4e31f843f6526f8a3a110a936c4490ad211ca935d01f0c7d3cc61dd8f30a17b0ffc85e526988be120285ec229217a3942933c2790cf549960c08f108fcb00f43f25263807a088421552618de21c2292fc80b0f51497604281d78016075a7a0c3b70952146c7a0525b88961a8c23a5259881e495e2df8f76a4ab00e47a18f7b239d494e1da84db089e1e6a928c6990d2e0e8432c81028fcb08943f24f8580ba3e12927c40f0901493620785b707a127de28984491c8e27da925c053080e0f3a924c81d104e208470487af107a02dc04482a508e938e671c83c6a48f08841278065007a1e7404452459fe604ea8b2c3f322c9490e02a80ae8f3b1ea470487ab0fd61e72706c2891c1942f685e8826a4830fd47cc523f8d6a223a34ec35f20111a5e34e84350d2d48f606e815e9f4f) (ReplayFast.packedGroup 6 0x4f6611a85c8a7af1af4144912c944f0944513531d9c064c729eac6c3045210aa9e9cecd1c314f461f68e70a4eb0a2493a41db837e011c0ed53cf88de15d29e6c147021d4f2e13d80aea79304441838116a6cf40c43a6867ca41701e423383b9013a4d9c1f38edb0bd2482a813c5b5204d4f061fe93c0a5cf4b9c5ff530980f2119c1dc809d26ce48149845177801a45da9e3c40524ad43ee36990faa78b39f429a53c38b0e17ba9e0c4011b514efe9b98ee1108222329ded333107146562da9194884707fc0e185f308453e162e28f84a77706ac061456189ee06ac2b045198e6214629dbc319276d41be83784a4a77316dc1e653b78356452a9dac4f7035605829d9c1ab25454c9606e9324a763160c32d4ffb8df20b5a440c64308a21a1443f88810fd620b47fd90a8a40721cc9b851ad808646b2839c64d240641ca9d7c60d0c3640d29d6d2d100023e668c390f31f3129a65348a1f03a2290a9d5c6d30ead4dde12e82591ad1076e15c81da924705dc15c892301510236046937084b7096c81a532b8636291a950c3bd087619e495086769daf3b5c99550a38096428c83952eba6ee0fec97553a98ad230da9c3c44b0892319267ac16b19e940be091902e995b1afc9c34ca5994a05c40be8cac8c8b191465c536383a235f23f4c7e9265548763a993628e971d2c90e53a783a221f29d2c6cd0cb54e8e68f8d8ea74312ac06f8110a6770b2499d539f957a2e2c5c2860715754cee02d933aa1a7434c0b2539d86de045299dc3c7078a163c24c933a913701cc205889aa283111c8a042138426085c17548f58cfa4b6447a8532a7371bb43ac4c0f8ade15b46074d1f8ada347a3e7c7cf02754e6639f8f2aa72f10f429a4ca1889632829b7c64d26dd23d60b488f49eeb15c47ba511da21e44728b5c40d07c9292e3a9867a90972b145658781155514f63a9867c83d745ac52590b51c26082c0f5884b0a794e5680f870d0dde08029c9c3950d353e5e0c18f96a6df01149b75391877a161c221538f9c461c343788534a0af3c5467590571d094e367d38f04a717062c3ae48778c86164c34f8876a71313f422147e98fd241ca350c73d0d4146a696788851082496a602cc0907e636f2601cc05077e46a460153878ada11c2758cfa31d623e7a9c2d385270e0fc4601538798164e161ff938387e636fa3eec7dd06ed4e0639d86a087d301cc1f4537f8da61d529bed063099e0faa42ac56f10a94dee26d8510a6034c0492d5379805e007408b5345885a1442826c40920993bbe39e81771ddd1a863509344a073163c81c52eba5d64dde6e783f11b754dd613091a4a6e7190c3518668a6e3190c3518666a6df11649b6c2911127224c052536ba022059a7fcc0a50f721ec43f78e091ff242a29b4c7191f59455e8ab84749fdf18fc31e85810ba13e3e18d817102a63fba2dec7b3103e3e3a2d6c5bd0b5a1b5a9b3c07907c94d96022852f0a6612640b492d2a6c713c40c58532a5f70b2497d4e85830a3a1283cc57120f141462cb90508233002c08c5197a32e350a983d3070f71465e0708045232e354435e91cf0f7222149b183ed07de34dc03c846723f60f9c6a985d508964bb296ec4f725b94d8e0708d510d7a011413691cf0f6620ec8db90eb232e028469b8d532286034a8cbc0e11aa201148e787b51042465c6a75361830a3c426eecddd0b2e35fa9afc17926bb1cec777535b87e63c4a95fc44f257d0d36114834ca6b30ef40e28034a6af184c53453558dea1742967c44b259d43ae87591868c970ce415946498c92192a99ec00b21514ce622a92bea5f3037c25b52f386364512967c6430d093bc6778866a90ab3fcc42a92c68a8b130c0cf8544a58f1384250816f0a254916145864d037e3eca71cc597049e38e2427c84f0f9e49128d3c067007e02248ac83dd234e04749aa43a987220ea2070c0e11a85476632184510f3546763218451105d44661358743223142161ca876e9e5f04d410e91b481c34bbc97980e1210920ce2b4847122da20ea274c4e910652176859883a8bcf1cac19645058bda0faa070c0e11aa244c468540e19aa22f7c070885d236e354c35e84750892141403c8d4d261e109c233803f04aa2b5443b858f1e5e47644128ee10cd24c542f283eb099e08142f392f9266d3cbe987807900ae119c24c8d4f0bca0fac26782050bce191465c82c5040207f401780ad022d19162508d4a8a0b46dc6a992230d7a11e423a8449084a015c28288251dc2488c35e86448a0b159c233807923b212648868505233a17941f592cf0d7a4d3479792c6a59f063c9678530a58f346c6748cb9063605b47a4519da3b21264728919d1aba063c7ba485d97be354441d885d103e476476686bd007e0f1c2c78499269a4b1c99e93379a961d0c68d485d9aa2488c41d86bd10b94b3e2758e6890bb3b34322d34d0a0b1cf468d40e181c244bc69b40e19076210476687f9110a217407092cd26ae4b3401f883b103e0f1c2c791d90932356c3228ff3267a330a070c85d007e20ec40f83c70b1e476424c8ecd0d7a0ecc33f9337259e34e499e8647269a0384282882e90bb20ec42088850ff23b3435e922301c2217499c8644a6af1af499c4645807e20ec40f83c70b2216648ec883910523b3435e8d411a461914215915923a209ac33484851dca1cdc7d6485d8cfe)) (q (ReplayFast.packedGroup 6 0x4e7c55e86050c3a2b4a0d9c3930365217e9cf8abd1762182456b41b395a206ca306c85f0c1a2e1c3058b84959b024c6f84ab98b1e2b3455c49b196fa26c460a8175183d26c60b689b096fb05dc6524a5b8ee22b2a50cca190c26296a300cb7d0c022ea430b8baa8c0318143008bac96fb2e045be85ff16fd1836306861117612b46869815e959b184c3058916957324644e3860f136d2adea3e8deb175a2b445d545fb956e2b4c2fd8aba956f17f430a8b848c372ae455b86030c362df255bcab9156e18045664ab98bee183c3068ab8a4070e3c1d35141871e0ca2341c683201d43ce8a783ea9f134ccc9014f37887a1594347942e909f1964221408d811a496a354c4eb076e026c0c78f95096250649a091491e6d131e03583f524821aa4879449b888e00fc1f9806722823e2441d8839107a207c41487ad078a4564044849b023a0bf442784c6a94f22748945037807e40dc78754a58e1239743768674a947113486d9174a9431fac859828b293f004c8564f998d523e620f4c1e928cd527629384b8a9370cf407691c4a9331c943b45497894245c242ec4db10b938f604e846d1c795256187938ea92714ac1b6875aa8535244a148beea923088c1108c10a91f166c2ca8daea91b380c1214cef9ad20c6c6774ef99df234baa45c4b52201173636585cc8b0b16140e454898a9e4242a43c6d50da213f2a42c31b19c9520e36586d10ba14e2601981c90daa1b442c59388a9031b5436684b6a8ff15540db4ad18c062b42a3ed47d28fe2b3c2fc8ad2a8ff184c3038ba8a8fb18642ff860b15993be677c8d130b2e34c277cc5931df151ee3158e6c87c33b6c01a83e10262135a0a3c081028d51e630a9362a48706349215103864e0ca406e84fb20f5430e17282df046d42f601f90bca0db0edc85d906c835b13dc881907d035a500c8615477a17619bc81052c9844a4b224e6c4f725463e5c4e654758ca211a4810547380ba42641e8518d88664052879d0f3231951c604691e4a7fb3cf49fe546f8ae251b622e8480a8d71bdc7415469852a37ca921c27b24853f6e8c187ab103e3f6aa33c30505a1519618282eaa8c715ac68e54618f022e9aa2fc4610901509e6e68e77a78239dca138b6ca8bb0b841748146a837014ca0d4e27807a0884713545b80a6101c0398098a84b5094a2cc221285308a46be542597f2088c5f453c18ebe50a2973c77d28494afe9e092e6a5430edc950521f876a4afa812c3b52049228622c88a08b63093c90f41a58b62069298fc0c7232d427e06e909ea0ef13cc83b406f80de4c7aa1ac12f2869420e09590829eb711bc7ad507b813e41ea80ac3b720293ba68318ee8a1cb0ffc87250a1887a4282708c2551c21515e01f834ca8ab1c94221449f893e403a1e9c0530b7e08d41e981fd24723bf20f5ce09105207aa967c6a3259d47661da91d89c1b00040028e0ca8a701141f790eaa8a316fc94253f5a7ea4fdaa27c4131e2d3b5e1fd8ed711d94f9e01e82210111409e2d49026871b01649f341a5838a17ac7e74137871a0bf410381370349461611091849fb300fc3d688211fb2460a7c4c44707ee3e22a26c2790ced4f9635593e4a897227414b54498bca4124a23c695113a3dcaa22c059249945ce3219172a8871b5436684baa88339749308fa0a87f103c934543d896201747ee543b881249a2857c459215d3df61ff8f7ca6db09849b6543987c650de8c08e7ca86b153c73e517d889a45f4000912c9f470b9c14b4e4b82f2392c7d14db58d761b046da5433a03e043aa18c69f0bb2190c2288684a66b4cd40ff542f873e1daa758c6f5199e17426eec59b1d6134466888ddca85b312c1308daaa857509c73b8bbda84e2ef2a14d42b1cee509ca14542b8ef21e043b98b6e977b1e345de54278f261df4a1354298ef21dc45b554278f122eeaa12c7710ef62d821d4c30b0751508e3bc8781160d38160d08fcb1c0a42d2a10c56722e1507e27881850a61507634682192785506e942840700e64384a055419a2024a1c3398534a82f42647384ff984da0a247fc52e1a5c2452a939c4f7013e0ee4939541584f62bc2a09c2e12785504600b807d1cbe0f42a07c6430d4a3d1aa06c1ab0ac53ace75993fca8174a142e5924aa81315c42758753032214ca99fc557267d501e358844b08ed501601c80a8a807061c9065245849e491284ec6f121391f9e18786ef0e1908ae15d87e7045535fe0fe867d1afd4c862bf9320948317149414349869229026e6cdcd28062d7c3c08ba4a8071dfc3cb8b709b9b1e4c3c8877916c5311e2b68a449847016c16482029833311c60c816f1845372e2b5856d1b9529166e6856f1ba90d2619d834914893f3e329858c82af04a40ab80ff1f9d448e98d9122a803019c22383fd21ca23b29ffd09925094ff61db9126a58b4b1461c45518aa2152c22153fb8b8a017c0ff4493892604ac0734f698de21c323ecc7d90fe23da288fd11f24fd4fe61ca838f0e5d053e3d991cf000e053a9fbc07908ce0f9a0a8c7d302a14fd62ea92eca7e746dc358883b25a21fac9f8c0051c4938e61118e38a6df094c9b753ef8442396a9f6c651224d4fae41387bb25614fa625d9100a7cf16dc20283d09c7f100471f53e59c4a0a2c9f1cf2105614f8623780cea7bf02c406753dd8b6e19d29edc06523e54f5e1f7806b27ad) (ReplayFast.packedGroup 6 0x549e179922e916303cc07788b0aa4b296413d931f16ea34aa166c2cd1895548e187870caa4303b4917551f861e21b24d5c6df01da26ac89e551d8d2a086434d551b8b8a19da783c6bd0e7615bc783548f8ca21a527fcc12317553dbe2558f6e9c6736c4a478d708d8f09b41448ff90b4f191c00280011c65168e2d186c70b4d546602590348d13012c3444b2b80a60f3a583cb07165503d607a91eeaa23409c71e53978872544282ed05d272d225644a8fc1002e39a2a8bc4ef229214d2783cf071da945865ce8b9f0f122d72870d161208910fe92584a9095e4a14039840700a610fc27790e10dad545672e926107a93b568e78ed522e9544e029841323aa0f3c2d585bb095236743a58532801b3824321879b001a38baa88d0270ce905ae0b58ce89cb70a2472d550f89524bc66ce92f0974f116c2048480974b2e945d3878916c554362f593509d0736742548f3d2041328e0b58ca2964f0b8c16f81ba96130f2c74142bd81e60af2583cb2716121dc45834b278efa1ddc5934b2b96562c2c3c48b28a73b4e74088502789da10fc2199026a8eb42eca3a550b86060c2c1005509887609eca808678aa0f429c7404c2384ee308aa82c6f7096d540e93b8098aa031d243a78f30a1b71af486d50c787fa431a98ed31d0561431e01f90c6a0e7093c8394f9b844200f4a7047c981ae13842508ff3103a208c70387c91c8e3e6a78cd1491e31472e17282df047940e60228753125a19d412690388d13165c81a45598ab2472a2a1c761176a1a2421685d50a86130c1f454ff8ca2529288dc853105e446c28a54fd89ee05824fbc56909b627da41fce47107e49b2a7dc073081a0262a7cc28922413e661fa8f98a9ef11bc06846a584ce088435254f58ace51c2a79c7eb0b6153c62908674a1d7094c875500387ee400a8f3c42123cd4926032844d007e0ff492454ef8922155c27e51af876244020a8d1af0342139c06b81510f7d53b60c590fea9d7132c1f554e988ba13cc22154e78b6a385c33c54e5899615da529ca7514a2294c3bd8a4c94eb539453a878314c553963be879514cd417621e905d21113f661fe80651fb21f048d154e388064062871c6ab0452438a85ec065217918560cb8614a7c701f42f683e688e33d4c2385073851641ca440c5d90516220293fc46d0a45428e13c91088fdb46dc807927e8b3b1bdc24684ba8a774f8c2d844e987de112c358804b07660a2c2d8864d20e6491485187ed0fde1fac2ed859d1042210443f83c508e21a1c24385010a761c6427454e180ca460c3de8e2ea8731794a1c46a58d4a438a428c28f0d7a21cc43d8ee110a21fec42088a105661e0c8f254df82420512a6ec41324ad3d1e3238f468a4714a4291852d1e993d062578f40a9b74a0c2c0940aa4bf497c04454d98ade470aa6bc40f07a14fc612993f123bd535602e83d520ee41b2a69c4212379385e3a486d6870b0e1470b94c8a9a30e7c38e9129053a1d649f68756a99f0c3c38554cd861e3da2a65c3951ee5023e04780d2a9931b941a382baa3271bc493b48e58de6239216ac6f306120b52098c1312325531e4318800827b047409e54c5823a121407884c90f9604f2a61c6f11d0504262458108a983112c35691d6a97f09448a254bda09617147f690f90a5a499aa5dc111022a0b240cd54b988b6102c24054b78a4e12daa5ac3f323a152ce3268451106d52c63218459106d52be148804304b2224aa15d3c128562dca954c07908ce4aa2a56c0391de5380e8158e031f5d476628191d8a48301ac92054ab80720d329adc03926b60292a54cf0f1c02386aa3ec20904554e7e3b8877516714d6e7bd935a90d715fc42dc86b10b616929b6c3a505653b3e70c8ecf23e54d062018e70a427088c90953259c06468a97fc2891c324bfc158531d8fea48263f58fc4a1b7113486d8474a1a70a2498e8fe8a0db17048364b858ade349a539c5571ee5266e34c876a9023204438241b5933606d23cfc0450f3e0f2252aca7314c629545304a73970a29cc3c58a6c970b1e445c2502389ee4c927c7cac30a1e2b62764c3b70cf21742753c77314e930961c883ae983702bc0664b819d9230ba52cc7cd14b12dee3938e3682df3094626816f18352dde0288b8096eb3a9c65945098a122dd4287850b16f52dd65bb850d16e93b266958179196537768cb80ce84e309c46ee4e9d8a1a2cfa732c2551ae5110622092089be310fc21c80349bd718fc6fc86369b97266c7328c2a9b0f13c427680e699eb01345784ceda1860eba5c0c22d1701023e067808f018533966ab8cfd02e630e2655c4a11955296660e8e9d18b10e261c48ec894330204068460d8c1a185650c861520452866535861d1439183650c8a588c0318343004ca5829a33a260fc1c50dad30668cb80d0982b345c695817519c92ec60058fb2975b15a4a51425d84ba3e3a5d5c393036d29166e58a4494cb298c532877114cd141603e84650a092e1e52b87850ee229c25c2c78714dd29563c28a549703070c0ff4b7d887214c24d8c9b116fa32940bc8cf496fb26c460c4ad388b2190c9b64ad187d20f94232858894ef30e467681711a41297652e8d871b29297639f873d1b61295e5378a730ef229da52aca730f222992284ca5514ba142452b4abd9a4233b40ba8d5690bf33b461c8d2106360974514460590be)))) (q (q (q (ReplayFast.packedGroup 6 0x26bc57c89d898872ae43c4877715f2275a61fc98312fe1dc43c3898715f225ca0f4c919133607a41a0d531041710ec318867483d324640f489710e463cc43769533187e0e944bd41e983d2519c4cd891904160edc1a08d17066b0cd41d2895c86830d0461fc3b71a2d24861898e2286830e941a0428d849e35a2105c439076e009c218803104fa30fcaab9559124a24bca3387950efa1e4c494893312e2383c490816701860cd46778c891cb6310a0f4c99b12320904146955f046a034c066843b0b7219dc0f4822f039619741db80270862030c866820b2ac30e9468b420b92f6252449a8975041625da866c3bd08620ee42f9862d219a383c240555f8b72557621d8674923324641d6555b887610c434c86270ce924664cd89192aaa55641a8830b087610e41dd83af072a1cbca065559887619e2aabc43b0c6219da48cc9192aab54041d649199236245c3c287731232547c48e4607a542181c48d52a1922e0c2c4bd4de58f0e25ca55cc7890f1e26b24cdc2410e170edc6d446078f0a2462301c3bd077225dc736890a89a3153426842418d8209021d4c43b077a10c41dc8de4848317d412083bd077226f473685f105c20b943858ab925420ebc4bd4241aab2180caaa86c10bea556430185ff0baa26d44e3897b0616090421d83b7086219e44e581ed0ee23e0c11c89cf05ca083c4cd42418ce624ac37a95011e620ea4391893f0482258a2ffc5ff0c0e271a301c5f50e16555c187897b0c06242aaacc5f508765294aac45f78bee17f448b5559a54255562fc85f7138d4a869509554aaaf0c4c38555558d82271a950c3a30bea0eec38187930efa54c44da89cf0ce64a82aa9c71d1e61532617794c8aaa30c0c4365377876e0ee404a841a987f4ddc6218263187d553e5a8896a99330a2c64c4b09961224d2aa6c6ef0b9d552e4e389bd0c0f181c48b5549927e25043c289428e1710ec749870b0dde19d2aa3d533139e271c3be897aaa8b3a6c46a95438e3a54caaa0c91703a225525c2cb851a55540ea98862f2a054fe621d8439061e4fe41d55531aa62272c4e3878912f554f6a9e89ad135e1e144d4553f91de239c3c288eaaa7b54f44e5879113a554f63c58787138d54ee38e9539aa66273c3be89c6aa6f25443c1895aaa6754cc3c0879313ad54d6a9a87810f1a2762a9ac9cf0eee272aa99c9870ef225faa98d53113061e144bf55318f261e344e9552f8f2626b2950d2a10e3a47c2a96c25326b5439603390e4a98f094ca63552b88a61b1aa83c30b1849531e7ff91a4a81b30a433a53ab8d624b422ffc5ff0c0624629cec2110be5469e37c8200868302b44ae88d706820cf40f48948a11b10e401888d70696541c4c1433ba11a25b219ac335124a0cec4a44335866a0ccc48f4f39a1b631ea437c2ab12490a3621d85b92899068e10f8227007e49241e283c700d6113435e912f223e44b441c883d1dca0a3470488290f5a469c43781a31e714ae635892b88fdb1b9c10f882910761fb28bdc4a122f53f6e1dc83b7082d213e11494e08f9305b402487c88683235c4ae8341130507d6235809d09ea213a0f1c22507fe3f6a09cc1e303ea00d208dc11b02713b061718ec0a2d701cc8b551ad82ee46b29a2c09f09e24122981c6cf27554be6328845f0d354b5e08992f9021d49ce2dc8c5ca46f229442191b6a237446c41d4ea389a649cc26a4a2f80ca3e321a4c349145d32b62248cac9947328c7518cd2a407547474b86949e5b113c8e84ef189e647c258ec4f523e12c6e7788f2d163a1de458d4c99851232627e6c51d0a56429a796c77f0f222ca2778cb21164a1dec58c4edf9d260b7c14e4de585ca17c444e4ba984a630ba5bfd47507a12de608a939d11a92b3e1ba8b788bf717ec5bf8acf0c122ea26bfc45709b63842676d29b1ce212642c78ef10a2d30b62028fc097f73b34429856f0e764d147dc4837876620da5c4c0911dbd2e0e38e86ed0ead2de62968fd496a30c2c4364a5fa5ae297c60b817b18692d266a48d6321b6320259acc7b1aa2436c6a14b0992861e244a04ac1a60600bc0a04a5fa5ae30b244fc301113e1b72500c4f708d65032382c2611f9a473a379c48d096d1b7636e87048d071bec584420b8dd2082c34145df8576531c6f242c1971e0b045608a01062a35fc5ad8c250bbd0b063788b790de62d245c18a5f01e61bb45ca8a011afe2d6c5a883150db22cd416081cb012233b25c1c6ed172a1bcc5a48a011afe2d6c5a886ef17061b645c48b1303a62cd490182c0966b1ff44348b34971335fc5ad8a0106d22fec04891b896a30cc419f8b51071e3cb259acd7f16b6280418a86ef1706398c3158b8f171248dc1d783911669480e074952a940328045ad8d7f8dda2e543c68b8e94031bcc5a48a010de22de407886ed172a0c3c73992032a4e20044318d7f244e54b26bfc5f50dde2e0c3798b490dda2e5436c8b130cc6074c2d0857f171218ac6bf552d94022d245bc80f1022632e2901c331067e480c5a8531d8c8e4c72a95c09102854b965ad92e5172554a605f8296a5cb1e4c5c75199815a0a027bfc37103d1177e1528b3488a30bdc2bf820903a21ba415d87fd100221a44318ee50bbe1684151864308a20aa47bf92e50cd1204e27585328fb74664053431f823a201a0bfc31f02fe1f6c4094fc984523f22838d0710185) (ReplayFast.packedGroup 6 0x198637785d08753238404b875b07521e041ba890704aa24aa1d4c8e1012e1d6c1b983750066007c3768c3f04061d5438e83b71266256c58489bb0cc20ea261fc3bd076e17242e88631254d2c2637680970eaa1c744e748e18596025c46b88e1161223ac61f878f0f0623bc4798c998dda44fa61fcb0911d630fc80f88ce987f2c2447588e10596235c04b843b076e007c1dd843100620adc61f88ad021e3264477875b0dda12fc3aa913f11b63cd439188f301e20ddc3c08cd719a6329c12684e10a2a215c3238eec99330adc58488eb11c20b2c46b8097077a0edc1dd87310eee2974479837b1b563a2c39d86f119a603c446d4c3f961223ac16588d71d9623bc3c688e696130b2c46b879311cd238616588d708720ef41db83bb0062266c58488eb0f2a1df447088f31c1e1c740b0874b1e6237d437c88d3119e0ccc68b4b098596235c4cd8097077a0eec58488e10f0623cc5fec74b17052c2616588d713363b2c456852711b600c400f8111076e407c4678ab981e233424cdc439076e007c1dd803111de14d43c488eb2326407c3788240928b271c4e787711395250e3bd89c6927b1bdc25e49358066007c37a91a6925324a43c8892e924f0d9c7264919887610c41c8c391272523264b2878512cd0ea60e98d728597025c1db83ad0596489c1b1836b07520ebc187830d2a7e232435d8d309193007c018810f076e22e44aa870b81da32ca1d4c43b076e009c2188391072a0e4c34d80c3193224fc4a2877312850b2e04b843b077a0edc013843107720b2c1d782e507220e541c9869b018632642f9893f128a24f434086bb1b710b2e1d682cb0746025c019801f061e0c2c186830324320ea4303869d0e160a7caa443a9803e0db40578dcb07511c2e1d6801f059600cc90c830f05be0b8404b88c915e21c2c06382969193372c34ec69d12611c2e187857d2a791a76497878512550ea61de83b7003e0eec018836d0e9623240878b80859b155474a42cb875a025c1db802708621c2c166836906da36d4165830b07510b2e04b82cb0d3a241a484c91b132226e4a3c8958920f0edc6d5469d8d6624ac4da866313950b2e1de83b70066007c0a485c9059607ea166c2cd0e16025c1db8027086236d434e872f07530ebc6128393075230fc49f472f877a0ee4170830b0be2552a34ec88b061e3a4c919837e859b025c1db8db511ce025c1db8db5006210e41a8816506d60d8c385801f1396255434e810f11720b34076920d198a335c0a4859513691a767318e1d138e0e543b889ce8b470edc1dc82cd2a4a2dd49068d71192636848698db0869709546d5416f994605ba120c10f0979025e12083b7012e34ba17dc2e1075d0a361c88f6b1849025e04b843b051a19d42da952308760a3433a85b5012e0eec17d8c29075a10ec33c8351087221b439742fb887619e404b83b7003e10c4018830d06063cc41d6836904f63cd408782cd2a7d0a36aaa809683d31bdc25f409783d2025ca809530812f07a4a8082fb133607a41468277012e087421d83b7003e009c1dc86750b6a177431788af24ee35b404c822117f90a3617d8097124a0aac4bd41e985f6025c10e83b703d224941a585a304a20a322d1c033003e49f21a5c2fb03d2249412083b704a236220f4c34b04fa168c0f4843b03ee19d22d1c1e905f6025c120865d077a0ee4339897512f60a943578909126a072c2d1886110d23b944bb8def120d07a61a58097043a00cc00f8927012e087421d869d03d25294a98469d84fa0d2e17d809708760ef41db83b904f225ec1528935015a235c48489490d3a19d44c195310dde173c2ee834b115e360a34ec439076e00c4339869d214e25d44ae81d119dd242621d83bd005a10c446a95310ce64034aa2414d829a33ca483d01f041522be4c183bb077254c44bd8e990f161dcc4bb8973130e0f64268896e8bbb25ac31795308b3f54c4317898c85f70bec1d18097043a0edc00f8027133655742dc85b51a0a0884a818bda86832ae44e98795135d0beea8082d9876e55820f4c033003e16e410040978682025c37682d908760ef41db801f077600b421880311c46407c7658313115e540443c8907161212dc484890f022a0ccc0788cca812f0b641a081e91336090432e843b077a0edc1dd83b90bba24646f7839f0cee18e431b91290d3a3dfc29c809705f61e543c989a91c1e153447f89a1023e20244828996812f0edc1dd89b7138e26fc4b289570f2e15fc17783330dd226b42cf88670f4a4714074809713321bdc29384be812f03a407888bb012e050a48cc2d9123254e22eec2d9123254e41a0899b07761c7461442d9868224644cd843b0776242c16c955704161c74614867685b70f646cf42d99232242c1a0897b05b22484a9942d992320d044858f7f129219cc4ba86e912f607a4120865d077a0ee46f7839f12ee0a74894857f0cfe167c43088690bba0b6416d8e5b124225fa72dc539076e0eec3c889730a9a25bc404896d120b1bdca5b43419232266c1a089049913275c3bb89d2920b2464485891b0f1a245a0f4c91903d2242c48282a7122d30fe0618c98961310ec1de802d08621c8c43c939a841754cc4bd41e99232266c0f48c3f2a02082c5844c3f83d2540461f4c4387420a7261fc91913360edc01384312ab6082c64c80c3187e310c4e987950efa)) (q (ReplayFast.packedGroup 6 0xeec0a6894905ea1b7c19e875b066244f444c87ff057a07a44b6433d8596073c0b483b70cc6261c3bd89730a4e25b407985dd19960cf4846895c8cc71c740b48439077a0edc1dd80310e963cc437b896d0a6203cc7078ccb02c20cf46fa895c829b0edc1dd877d127a073c0b4809708720edc00f8031029a1d6c5c080af06be05942d144a586be02bc5c0436f876e2dd4669414d839e05a421c83b70a621774659816908720edc018836f1c1e05846fa84a5029a251c079895e829b0cdc0a644a591f203cc47e436f933e03cc4ad416f839e05a416583bd076e007c1dd803112fe074c0b7852713320be44ab8117068a03cc1a542f9839e0b2c4bf809705f10d2e3a58cca868f1be4391835b0ead0be60b483b72ac20b6e1db801f05b505be1db83bb2a0a025c3ad81cf059625fc0e9816908720edc00f8031138e54cc89f8e0f0df2058408b82d502de0d7c05742db86e202bc16d42d5933205a400f803112ae045c07983b719a605a421c803102ca2dd20e9c16908720edc00f8031068626b438e8f310dee1be429881171332255c28580f319a5073e16583bd076e0eec0e981cf05aa22fca9842d585f2073c0e988e1012e0b542958b8305b3229c3cb878113650b5616c82d50396073c1658097077a0edc019801f0772407c1008b090dde3a643c685c924ee26f44aa88b9122e17d42cf820905de0d1c372808304550b6680f81cf043a211ca9a85d305aa072c0e984ff11c22c243c6878f05b10be60e787a505f20d2ca9a42f9839e23843d282d5203e2c243c6833103960b2c04b83bd076e00cc00f83b9266a1bbc74c85c924ee17d42cf88b912aa245c4de808305f21b94a3e434b8ba6073c47087a505aa407c584878f0f1a072c0e984ff05b325544d489b50dd2532429484d11006265c4d08845090a129216ac1d311c20b641a588d503220b521a5c2d9039e074c47082cb012e54c429583730df23a841a142dba85a24ba16cc8e1012e0edc1b782db122236ac16c89d30cc60d2a16cc2db06de163c48888e103a6073c1a085290e020b2c1de83bb0f121df44ec8e8b05b2241c1bc491f923e54bc4d4491f8f2e1e544e34911839e074c1de83b7077622fe3a5956086870d0c4d9877d13590d0e3ca878313ad0b6e16d8343108f23840e9852b039e248442348a7939e1e0c4d44847922e1e5c48847a583a617761de83bb0e950d0e16d88e103a614ac1b781cf012e1bb41de83b707761d2c7988b830e4654dc0e88d69066625843c1896885b70dbc0e785dd12b2328c37481cf05de074c27f88e1077a0eec3a28529133a54d426889a3090a129442387a5068624c416d92771d1622f44b3833311511d164d78797139517762ee8097076e36ac1b7866311c21d148cc891e8e8b0edc66b45dd86de1b840e7878f0f1a074c27f88e1076e0ee4a9a89551352245c26885291342265c24284a5108e1e9489c88b91cc633cc6cf436f839e074c47082cb012e0dbca98866113721e344da436f877a0edc295836f26aa26943ca89b686df0ef41dd8661134a1e0c5fe89ba8697466449741cf8596025c1de83b70696073c2e886610dea54c20e7c2cb12ea0d2c0e988e10596025c1db83b912f60dbc4c195310cbe368c6b985dd121607440e7894916f224922eec2cb1b6a39ba1b7c3bd077614ac4b9877f0f22261c5fe897e86972384019801f06960dbc2ee837306ea080a1b7c36f0bbb0b2c1a589751306025c1db83b912f654c43c587730cbe25cc4c38da309a225bc3a2901f0bb91d16019801f117d0dbe0e988e10596025c295897312f61dfc3c88987170625fa1a5c1d311c20b2c04b834b06de14ac37a875712e61c741d4c9870efe25ea1b7c2cb012e260c1db8dab0e7a36121a5c1cb03a613fc47082cb06620d2c1ba836f06ba07b44c1894912ba242c372871705e20aec3d288a70e8a0b2c35d897a86970b2c04b83b7069624920e9c8e10596025c019801f075229744c1875b06e60dd40e981fb04061bd42e987552a8625ea0e9c2cb14ba260c04b875b06ea24941b98949076e3ac44ba81d31ad929761658097076e360c52e814912ea44d47194a5d876e025c6c18d7119de29741658db10cc225d46da890b03a2073c6d04db58c5618d44bd897712d61e2c3b983d912e6261c268896e9b631cc455c4da1924a0dbc4a44d838e620b2ca98809719de1cc4165897b0f161dcc4b9898709a225bc80f82cb12f6025c1db8db50bbb00cc00f8d830bba25ac31a82009b0700cc00f88af07b2080431589768753025c1db9137075135c66b9873b1ae133ce75b862b131a0f644de4cef876e0ee46d1873b1b4113461dd83b909a10ea647082cb012e00cc00f83a919de1d6c1b9837519e6080c37a953b0ea933ce04b875b06ea33cc1278d6d876e3992679c92f0f2624aa677c3a915730b2ca984907812e46621d4c8e10752241c5848ab916f30dbc46a4ab99612256467783130e1a0b6e1db801f00621bc44ce82db117a2de455c42db86260edc1dd83b90e2246ec75b862b1346264416d89c099df256404b866113720edc48d8cd783a235ba662c6f1096d19861de83b70cc12c265848ca78ba6328e48d82af13952c261db8033003e00c44dc901f12b208041898f69133a2c2445e811515712c2637482ef0396398c31589cb074a270435d85de920f0ea449882ad1395) (ReplayFast.packedGroup 6 0x8ac0e6869d244e0d44475896501da1c5ca9387fd101e0e2448080bf03650da616e830905b6025c1de801f004e0ee41c1839506d2263c1d7830b061a02641c289411bde18f49c2438585ba0c2416d8383072a0ebc0a6830b0c0e0a944e343698f0a26343c2830905b60b741c18395029a0eb41d78331061a0c0c95088b912aa187417f913d0d3a22641b487ff2a7e03b4a93438393ae1e144e7433f861a21b216ec2dd04160c2418782db012e0ef41dc838327f20eac1728395071e2464798901f12b625a42f986d90dde0cfc1d48eb707090e0e16e8309061e0b6c21d843106620e0c0b78eb70c5218bc80f870d0db21b2c1c283950ed6309434c4385939e24744e189bb12b6197c17881d10bbd0e0e16e820b06120b6c04b83830fce0ea21c1d51f06110b76184830f05b621b416e42f985f22652184c14d061225cc3c5897a861354c40a6830912921b944bd838312d605bc75b862f0bea18a4485897512ee0744104865f0d5e403a1c1c14d05b6261c268896f041625b404b83c112ea174c37788af121649dc17888b3010653121a5c1a119d10c2680f953085bb273c3c589b285b71d7c16d82dd12890bee181838f069e0eaa17bc2e505f50b763bc877313a50b6e04b8033003e0b6c16e820b0612407c1a589590dd639cc3f385f513720f0417b899086970b7410583090dc61dcc16d80970066007c73987e70bea0b2c4c682f79d6e18a410082f6861326743b9899685ef1d7c218843b0d2a0bdc4dc89cb12b2246c4e081d10d02360217bc7730e2625544da8917137a0bc40e8857f05ee48ac4d084850f4e1ff443082bb0e7a168217bc9550932007c0188115117203c466442dd85ba1dcc3ba89a885bb272c3bf89ae85b705344c1877312f5074e4ce83c1137105361d19531029a329c0a680971372074c4e5820b133a0f044c88eb7055e246a120c8691dc9082e1db801f077600c48c986f11ed20cf41848240829b074c16d814d04160e1416e878d012e0ef41dc9535132e26d416584d11bde1b8c4c689a1137a3adc24285f70afe245c80f895503a253243fe88010f4e218c39985a085bb1e341d183bd07760ee42e986ef1d3249dca9a8997122e22e44de84d11d161b8c17b82091342258c242811d07060ce440382dd0ffa213445484c912aa0f642cf888a85b70534105878d0696074c1c282db2a6a1e3404b843b08620ee457c84b7094a3a6434c44b7886205bc3149250894b263425283c112760a8c48944a592720a8c48742db9d6e0b6c4c643a9932626ec1e0899e8697074c0a6834a870b0edc1dd86f1067a266c25b434b84161e344739535127e23fc19e84d1132e268408f834b136a174c151891686971e3404b83c1131a3adc48b901f05ee081c4aa81d107090cf61db83bb0a5233120a6c3a3029a54c40b4801f00620cf48c9901f022d0cf60b4801f006250ca081c3a1020505360a6820a85f30f044d242db812e174c165c9b50782265a0b7c3b7077211fc20b414d82de05a416d814d0f1a0b2c2878996859705a416d8cdc82df05bc80f820b874654c20b7c169074605bc16d953082df1e340a6816e839f22c44a780ed116905be4cb80f312a905361db84b8812f082c19e9535039e05a40a6833d05f20b6c0b782cb012e0edc4c189491b561cec66980ed01e622cc8c9896c867b082c165833d06960dbe16c83a8867b0cf41de83bb0e960cf4293814d1d960be40b781cf05960edc6598169076e55844ee434b867a0be40b7814d039e05a41658439077a0edc1dd853112e625448c98345116e03b41a5433d829a1bb417c816f039e05a41658097087610c43ad87551e6a1c8c2d1837685f305bc0a681cf02d2007c01881172326043a105c20b029a0b563769552841705340e78169012e10e41db820b232614d416a81cf02d2007c0b78031029a082c8c98117087214d41db8959133a03cc669850b135e1e941b7420b8416073c0b4814d02de007c018810f05b6025c1db82d585aa36aa16dc439076e0eec29a86f109790b5639d83b71a55082e0e7816902de007c018810f076e22f4385895883a71d143c6878f135105be80f814d859654c40b781cf041605344b2833705b6074c17c95530bba1be416a414d82de0b6c55c84a5029a1be4aa9416f859654c4165897f05b605bcaa986f50df225d419e86130bf2180a252c2db039e05a400f80310dd2045c1a0c6f72aa50b6e165953312f6073c10583b70e020b6c3be8969066e0d042ee8d8486831ba436f814c85b71c041658343039e05a4105809712ca0cdc17c85dd05b60b561db83bb2a0a0b5217cc1cf02d2025c1db801f00621d6c17c852712ae045c4cc80f31995082e0e781690596025c00f8031068254cc1a1820b0e021c8c1a3918b022e05344e3420b85960d0410543438686220a1a0c2cb077a0eec7458845094a0d044bf8de5130512960e78169012e10e41db801f00620d1c37b81170a6212943ad4845839e05a43d28e8882df05bc55c47a5887200c40b282cd02c11c0664487890efa27620b7c5f502de0cf4374c097039e0b2c37c95532a6625ec0b483b70efa558437c9553076e007c1b880af285a24ca19ec1cf02d20b2c00f8031067a045c37b86df0a4e1ba4aa983428dd325cc3bd9553130d1b7e0e78169003e00c408b86638dee0edc1dd84b6867b073c1658097076e))) (q (q (ReplayFast.packedGroup 6 0xedc00f80310772074c1d4810f02de1c8ca4e88db119e235c45686eb08320bbc30180f110061e8c19e8081023604f4460948911b905be1db8031003e043ca4e81cf196e0edc0138031003e043ca4e81d3023e1b140e78033003e551c75b816f0c5e0cec1008cae8753074c08f82dd2a8d0cd60e78cb885bb1bb479841d385aa074c1d687530af90b561b583ac83a7007c32f411f803e0b741d481d3023e524c32f411f83a6383c1d482dd0e3a0be4018811f06620cd43ad8df50a561d7208fc1d30e3a0ea417c811f05aa1e9421d42d59d3e074a08fc2dd0e3a047c2fa82f90eae36546c786f517061ae44da89c712aa166c43e41d3804e074c04a82dd1831074e16a81d307521c7417c82dd254e007c1b784bf06da02bc6e541d385ba2e0c0e944bf925224aa21dcdf706ed10661a2833311a50bce17989aa87530b5416e80270752025420c836b06de17742be44198e3a1d5c49a827e8753009c19ec3b9076e10620e6c3b70772073219dd54113690b7638e8f310dda1d343a7857d03a70eb41b7411f9fb6009e047861707520cec013811f011e0b2c19e82d8804f074c04782dd003e009c1dc85d3108d074e0d9808f062a464c386808f05ba1bb437781d286771a04047411f8876023c37186ed2aa60cec25f86ed077a0edc330811f0b9112fe04783a905b2082c16543a9a08e023a19dc3ad0dc6023c37695530876007c01382d924ee082c1658c190ba60262165c2dd06760b2c3c083a88877023c37186ed0ba20b7421d8439077a007c1dd802d086200c41dc86d72aa6540443c872302ca555416c92770416043c38084bf039e0fbc6548cd902ea3332380c8e711ae1e0447946e3811e185e16d951f0299174680f808e897f339c6c74343830e4f2a188c2af10dd0ade46288d7055e239a08fd1971bba03449068275046a0ada047c08f023e0ef41db801f004e10c416d86f52a8e0c44a83830b075e0eb41c9836d06d654040618c1b27b21742188c11f011e551c16d83ad0dea0ef41db8033003e0dac1b395011d1d0ade1b992a6811f023c15b811f08620c44240852705b50c4615b811f0cc60b6a047c2dd0772023c60142f58e2e275c38089ce811f047c188834306220bd415b86f7077a0eec36b8723023e10e400f843100620ee430b9299097e0c342af81651ff2309404788070759185e15b82f50dee0eec1db84bd05ea1b8c00f8027013208d49168031021e0d061b683ac86230adc38982f5823e0b6a15bc11f07521d1416e87790595047e15b811f029a0e541d7814d036600cc00f830b0606542c31f8908856f0d0415b811f05ba0b2c3c98744856f1c7417c811f05ba0bd415b895307820d044a742f9877a0eec39e42f5823e0d043a242b7856e1c7408f82dd0872007c018834105960cec438879105f2383c17a946f075a0d541b6836b02ce045c0578a5910990bd61de83bb0afa1d2c1d6411f908a047a166c0910621047e16e88632a7a54c40d989d3075a06cc1ca82b708760cc44418679059a21c4081811f12050b361de83b70d96520c2e492a704660eba08fc2f51396185c21d83bd0a7215344d1811f10fa20240e5899d0df63b22092c1b3077a0eec3948e8b1d2a0b348a686fb0a72240c4d181251339220e0d98395244e0d4476088ef0f4a259c652947f1205218e0d989592aa20532426c8db0782238a423c099180520062378ddc8dc70b741dc92ea8d030b540a6465f815e377216ec98d05ba263c32f87791325197e4c6880105ba263c3c9954e85bb0b744c981b305aa264216ec80106260b74711899085bb10c421d880105ba1d7c34a898d13161a0439886e3131219d432f8de090032004423898f121a263416a89930f0225ac1878c25054a24da423c90d131a00cc00f87030c32211c31f8989036626443c9877912d6264c1ca8927129608049b14847931a06cc3bc89911326211637a9552900f0dac0574801836626423a2c999131e0f044db473d8df21b5a1b7c91f12e625fc3c8897a85b30dbc16c89728e5f09ac6a847178e2e1dfc3bc89ac8e2f250c4d44713876e0eec48244bf820e1bdc1db83bb0a5a12fa385ce871bf51c063bc879113651bc608b8a588dc718c437146e985c60ba411e456389aa04bc2b1441d810210720a6c14d0366260a16dc1b305b62762371c43b077a0edc37186ef03da19e42e446e3877a0edcaa6426f808e09ba36fc43d222d0f4e13983d286df159c1b746dd8dde30fa34ec03f19fd187612892f28a7b09ec29e42bd8dd60af2309c3bb29d1180e17988a88bff0ed4a5945f780e62b422efc2f32935168e3c08bbc8b3f01141e3455986021b72285c05525f9132637694ce896f104459544a589221562242c46527c50f661ca829c83671cc40d940eb8fc203aa137c26f12450f4e0208eee875701049af438985c64df21c2c41307a50e0e2378c4686d30ed48ce4309887a4b8a16ec3bd077251ea0d9c2dd036654f2115c16514b107360498418836706cc3c2830905b60b741c18395029a0eb41d7833105da0c3418192a1117225540e682ff227a1a7444c92270ffe5484a9f41cd8bea1cba0d9c2dd03660e14aa441b386120da404b83ad0366020423f80d301a2542498f41b385ba0c2416d8383072a0ebc18189570dca0ee41de8def137e0534185860704120c3445d85ff05da0eb41988ec10062) (ReplayFast.packedGroup 6 0x3e1460b424b9a6e020423793d504950d361a690fd049a111c1fb8c330d8a4b4219fc33f069b00e4619433f888e0fdc61983a91aa50bf669b822f1a6e197400182fd1a6e1974362808707ee108c8758c2e85fb019c1fb8d2b186a4ac4129882b206e400c3d887b3202e1fb48c44087807200fc61740039a6e08bc00180870102342c237833e8007021c69b8003045f00f411086c50855000e11782fd069a000c01f803b1a0a34bc659904b0d86223c92181811076345c67487d31eb10d3611782fd0cba4f5469786c508450bf669594011aad08be8ee8d0a810f34dc20d8086823b440424c92870cf605a428c4087845e34dc033808108de021c08e803b05fa3e646be8f85197d0bf668a8f851985047669b8067010211bc08e8f99049743b46be411da7aa3592043cd4b07ee0d34446808710760014001803b0fa61fac6a9811d049a389208ec5b722021264040846f250e03440b489f71a9a32e4932924319d23d6468d40879a96019c22383f7111a447c2158839107a087410488290f5a4564043811d05fa22341fb8447107220a48ac8841110a20ec3f5824b04f2342a125c5b72202354c24c928702d227dc94385b72202342c0fe93fb021a1bfc0de84bb0c9a0a2c12584830d0e0e2c406422f9a6e08bc20dd263069b1ac46a9422f8cba34dc033822f08360d3401f8d331f3234ba1a6c4311a660d34697443188465004212c6b11ac9108e22392b721ca10ea20dcd2b1ab6515c6ab422f810211bc0688d37083608bc001803f007634146998cb32096490c0c08d1705eb3514674422f9a6e106c2fa865d045e09e46828431087508be69b83f7084a08bc6828d3300ae16e435891b7085620ec10e87eb211607fa117cd37083617d432e8067088e0fdc040846f087210ec33b867d0ca61cc42188057209605a4211821d046608bc04487ab0f521eb4429881f105220f41e39159257a49b4261856705ea421c76e442588360fdc2128d051a6646dc41d8251204a345c270836e884b17d432e8067088e0fdc21c8425087619dc32082ab0d6202246b092530f5110ee22383f7256e10ac9499157223e20e441e86e7094215fc41487ad0b42456434e8867023a0bf43e744398b1e16e494984318d623452212c5390936111c03383f7084a02243d587af0cee207c32083c50a0220da212c5f50cba0aac20fc44707ee4adc9499157223e20e441e86e70afe082441487ad0b42403c960869d10c20474385441b8bea197422383f71a56356c95c803f0d62447c41d8841107220f494991570afe409444288290f5a1b9c326828b0b424b0434e868710c2047429f870a883343dc9364417803e1944236809d2a2240321dec291264a3eaa1ddc19f03563f2c67443b98d9e13f21dbc6c329b20e9478543a984a64eaa1b7d40319d10cfe13c901921fa107a19ec28b0442093c29d41c583fe07f40e286ff0dad0cee00f80dd00ba00d219ac39f0d220a72188c2110c4e3a5a07bc7c701ed0c067de8f9085f3194c810948085eb35846a392b91a750bbe37d8f6685bb226c7e99283096e4a2473f945a85b7063c884809b09e204b216cc40505974fdc2f1920a856f456c2129170837712648f6412d803e037402a907d02c2427c0dd8b27024604b481e89d1021d086e00f818509e20374853909f1e2a015483d85332192154c593902f0375082e82b87531d09073e00f839b27da3a520e6cf1b019d06ce00f8f7328aa1db20b7c3f71c4d053620091c2827b28dc74b8604824b06dc838407180e2086a04bc4072379023e2ad8f728067116c20183e528220f8a018c0391da65012016c64310a2199a00fc01f012d009e0cc8197015a0de200fc027029a06cc00f8027005a53344e9402d804e1c0ca9e801f299a023c1db83b908fe105c2fa8033004e0b6ca668439005a10c40d9857d0af6272c4e988bd0a521554180953f0f4a240c6528d4311921ae41cd812520be354200fc3a3004e04f41ca801f0bea00c40e7816f075e0eb40d9893106060c2c303833113a60bfc4ac403388fe0732018d51f0279007e1d6813d003e0cfc019401f827a0e540138439003e00c40e78883036626744e5820b12b20bec89d81650a6a02bc52c88ee841706cc7398027076e0ee404789d309a211fc0e689a308364ddc45e811d0102246c0788619113d073e09e80272a3e54f20b7c883075904f601382da8067007c0188efe804f009c09e808f08fe0bd4aa98033004e04f4047847f06de1d441d64033804e04f4047847f05ea1c7417c836f02de00cc00f875b23d21d541b684bf015e1bd41018dca827b411c37695530062407c765801f077a04f41dd874b0cc604540e7816f004e10e416c847f0596198436e827506ea059452c8700827b1bb40b78027086200c43ad87091d96407c3868313027a18bc33084810a56082c15b90f1066904f6376901f1d9605bc3ad8b83004e0b74295813c85bb0edc00f83bb0062043c25e8b7d08fe0b2a0b7c02702de11fc04786ed0416554c177830f06260b2c33982dc85df009c0b7847f1c46023a16ec2dd12f6245c154892a85bb0c4448e8781121505be0b7871d05ba55541b741d3812a08f20e7c72305b9047e8cb8b34804f009c08f816f85ea04f682382d88237138470840278236407c013811f02363a7c01881cd003e1c4c0888e8d2a8d046e74f8027039a)) (q (ReplayFast.packedGroup 6 0x34dc244806b0ba20fb41fa90191aca35f426283bc8ba310ac2744489a59a10ac63c8c8519021ac42ec83f522450046007842b002203d42448d191a820944a60883b10721fac7048e250b93002c717448989120fbc69988a51c1220e4a6044e9a46e1402244cfe91c1220e48db8d5281eb4b342448d3880234b340a5842b18f231f463a8c8518ee0fbc95c883b103e3fcc6358181209609442748c72801f10ac23780d1001e004407a842b0b9234dc67484e118f617440ba85dd0c060fb41fa85db1ac5181635e93168c0711bc5a485ff8d8613422eec17509c2104c6a885db8d7a09ac3a18cec8ba333a42238c7b00d613847088d948b9303d42158d3918fa356435e85c929f2355a2e4cc7d289e16868698d0c89bf228c41c40f5a08233a4026842b0136168426f8d1918f234f436180f482a751d469d40f5889a05d414482510636054c07a88391a7611d41f68b7e89bf410467484df18f516961fa8d4e89bf16941448fe904a20c6c26f45a5a4ea34822d0d041085634e463e8553a4ea355a268c4470873467c7f4442f8e7e15bc7a891b0802310ac008834d085e34fc674842b18f2113468c826b087110be67484e1088e10bc035816f1c220a247f488df09be3652217c447076a138463a842f19050d362158d391a5631f49eb8d588023003c2158d3719d2004463d82891fd21efc70487d30fd620e48bc834d1a42094418d84d0869b3fa43df87eb051247741a6853b1a2e52148218d048a773fa4704883903d50d3612782511a0500462238ce91a5631f468e83ef0512094418d8fe90f7e467c3f586c30486355c0df91dd1a19003e674842b08de03440078011259a10ac125834d1a82346469c8d3f18f24d1c1358850869b33a41da834d09c2354c29d8369914a1efc1b48d508a7731d488c8c82869b092c63e8d5b1a3a356425f826b23aa163c016401188560d32007d2cd19d210ac23780d1069a410428c8d411a3234e4326828b04a235142708011001e3eca28cc3b5097e138428086b10c9a0a2c8128f9d0f7e17647f48c808a03321493a8d64869b4b341a68d411a4a346469c861d0c9a0ecc2708fb0869b1224241825102ea0c6c1a68c8505123fa426fc7bf0fa61fac268cf59098f003c12144c5898a3e6469082631af9131669182631a2912fe63e8d5b098e355a251d2371a29120e63a8d230906345a24dcc7504c631ca244cd2b18fa356c241c8a510864ae2239c72d065910ee26d85690a2910e60089318886309541fa888088570314211c00317bd107e14586430d6246dc7ad883b1d9a1fac79d9372883712548f84417803e3e2c236809d07a20f3c2d9927f1e82543a1fbc01f0ca238f4236809b27da105c81385e10cea0ea6a53948e869b1934270831b0fb217fa19cd26d1ab90bf69d48c3483471afc65f415182da054208fd4751ab9015e1ca91288007000c35e80571aa1000e69b92631a6e047c0018c32823f0fdc01c90ea8007000c69b8057023e068c6858d5107ee111c44688391052456441d8ecd223e176c0338f9924460efc12a93bf1c361b842d288611a361cdc3d384892941068e69b800300ae047c1fb888d1076210441e8ecd0fd61fe43d68d0b2446068c11493d50116001401d81350672330417e8cb086734424258818f21a23e520d1c0031a6e015c08f888d10761fac766911f077e05bc6a88647269a3864370857f10b644520b7c2551aa1047e0d1816f023d068e1fb846f010e43ac61d8c2f225e465c21588391826382445281a2823f047c694846f232e4adc41c8e09114a31ea08fc11f280208a46988d05225e488c9ea883b1082345c0028ecd0fd61fe417ec255269a457c19c82b4823f111c1fb83b5023e34c4897911f107620e476687eb10520954323934d1c3242cc88a91590e2a1b842bf9348823f0fdc237811e845f09f4887421f874a2ab20f5c6c5256d015e02b822f1a6d015e02b80031a6e087c0f58039007630ac82a8c1683d734dc02b86c503d5087e362808703d70fdc8758c3281af3b9c258818f1f2a4634a0c40579a6e000c02b94bd1a15015e06b86c500ad035e01f803b1a0a428c659405787ee111c44688391052456488f883b0cba019c1da93d50856087410f81eb1a16015c13c92232212488467480d71a5e32fc20f929322ae128c2628649243d035e674827900ae1fac2dc81ff037a005406b861d196107ae32e81eb1a0a34bc8ee8d3283d74a4c8ab86e7201d000e78f80031a6e07ac01e8221067e10aa0f5cd370006111c1da81eb000a00ec6a886bd225e447c41d8ecd0fd60bf41a682551e8e42cc9a68e192152457c26f84dd09c21d042bf82870d910d363f58cbb269609548598d1d22be136418c831b20fa33a217ecd37225e20ec22383f7076a34346578ecd0d7a436c3238f47216631cc4198d0309c20d3468741eb867e07ac33f8447076a10ac446911f1076352c6a890b309ba3b34859934d1c32137c17e41eb876a092c446883b10723b343f58e091a9635446a988a526664d1c67481eb0717500c68d41eb98e6340c0c38255211e45149db8d0e82df00f422383f708de05bc11093d50f561ea43d6842b103e20f435e86b108e634c48cb83c7078a07ac641434da3f233a219fc6bd1aa10bf63a0932084971af499640039a6e08bc69b800305fa0204237833f069a092c01c803b1856) (q (ReplayFast.packedGroup 6 0xd600f803480070cfc0aa86bd0006354c1b48d4e80070cfc0aa8003023e2f7c209925704a6354c1a68ee71f22163c9b8887b0f7644948738cae869b094c6a58d0b0086190c35e84471daa0d348e7436987ea3e6400090ea869b3bcc8ec87b0867f055408f800317be0cfc1b4834d1aa2094c223901907da4b4423a8001107620e441483dd077a17646a943c382e633a21dec7eb0f664fc46b24369a082354219fcd5120820d3419f80430b4a43aa1a6c6c308490cfe12984471a2a35f41fa93ac86733b34236809d216638649a684d90b1e1cc41ea8f411e990cde133931c850f20e48f7424b8ab606ca0bfc7eb1d9a4d340a790b32152457c283828702fd091e4728638845f09dc8e441eb8d86353a08fcd29023e05520d1ccbf2002355a0d0c01f1c7a409c1174155801e30ca0a9c01f20fe030478a411f84a61b14a2940f5a2c60f0a06ac6b101a9011e144804681cb4ef492d40118312039482c400f801e10ac23780d1009a004491194151a6e047c63d40d5851e44b2008cd37001e10ac23780d1002203542448153289e11bc06880f508de169459a4153885611bc068800f0022035424480f5023f342c8698d5081eb0134328904101ea09e47e8904a81eb01ac22380f51a16098c6a782230d8601ac223921481eb340c690824f05121b0c90940d58912003c215846f01a2004414d80d5049605bc1448fe90f7e1f0c07a87eb0ff222141598d0b289e2bb40568a3d023e0cdc86794bf1acd047e6918d952862348207ac06b21a60ef46b340d588564104a5e8fe90f8220b43df87eb01aa16c428040d59a2a49046be40478636139c0d0903f0f7e1f4c3f584c702a900460088d36802b0944147861d1ca61fcc9b64011801e10ac23780d10022122400a849b008e34c435e806b088e3fa486794a31c221efca42856709b23b340c49352808f10ac007846f01a200442448015067e011a00ac53b002a47742a985ff1a5d005668b8d0504c601ac1da82891fd206fc3df87eb04860c64a42818909e2086c0b280151965011e26292b68023111c21584830022011c397824b01aa0a247f490cf21b61efc3e183ef1d9a1fe4699864b26e503561258d671a62229442192b6808f00442158447090601341448fe904a21efc3e987eb01aa011c13c904b221248840b48ce90c3a0c6c6618247085a3d2206acfe91c1220e4128806b077a07ac699404789460fbc68240118856111c2418c8518ee0fbc008872f083e320a008cc85088e31dc95c883b0fd6120c026861d0b6233a463982792441003e007842b08de034408f801101ea122469b844d00d6054c7f487bf1d9a354435e94a31c22140c9a6401581aa011c00a41539ab21af414490d322423434a278d5681eb34dc1a684d10cfe10ac63c8c7719060ed422383ef0d7a11d4898883b107231cc76687eb103e20a413a8ff318d6063499d800107ba05bc70c934d1c9e191c85985910b32445439a84dd1f59004608f92cd0496004407a81530346350469f90df10e620e423a83ed264639c20d1c01102a610ac0d18ce9030e500c943824d0672163c8ea8f9107da13a219cc06b04963fa43df8ecd1c32359c1de8d12834700440a992cd09c20da4270806b1c22359a0a9c24b085631e46428c830c86054c674818728064a1c639824d051610c47e28c811ca64754439932282a70ed4999883922f23204a2791d518e6163c1338f8881eb047c008824b085603d40a98d411a4a34fc14781a3030e0a6c0b794a325ea21449b98d070a1a09d451241a39a8234941d9828f19d21384a5887c50fe243720a9c24b259a3fa4704883923ad03d612592cd085631e46428c7719060ce432183ef25720634997883b18e61fac40f827526760a2c00290ac8023092c2158c7d1ab6356407a84bf289e47540088d0c823f0134215809b248609ec9e58169030e33a421490410a2e19446a5811f18f234f422686c30ade11dc41d883910a6228c0a9811c823f410404d8c7b0346381421c83ed07ea047c73841a3888e138404d81a3197e15bc1fa917908e220e424c88a3220251d465e4517885201349e581871a6e10ac82092cd0a3233a225fc4bf1a7110a602693cb030e33a40b4827b248610ac2d084e10b7e349463c8cb5089a145c362856f085116fe270846f076a111c2df843907de1b145c2911b08ed10e622384388b7f31dc63583ef10a9168669c8d2b0a7631f221cc6c50871145e25083b310a6207c41785171f3e19048604339a59a31e46428c7718d61ac41f7917a801f003c19c833f0b4212246a88d3721b60fb4738858f1a361cbc3a1866b1ffa21ca2d0c4891a72356486d83ed07ea39c46ab85bf0b410ce61a6833909a234da2a9c3ef07ea34ba268c33f0bb6134224dcd1727ae365219cc42b18f231d463b8c83088e0fbc35e847510763b347a340118b1e099c016400f803e003c215846f01a20044328905b0ba2410419c8d191a7231e469d8d3d0ad21b0c8f7883b1082214c3fc86031a0e098c11192108673174482085a5003e10ac82d85d12082126c19c90410aa5126e3288c7d18ea31fc640856907ea45e441d88530c0631cc24d85dc8c0709e42e2811c8bbb088c1db45d1891234dc2e885db87de34a219cc4c522f20ce22e8c01f20b6352c262926d1a9913167fe8838891310ac63d4011885611bc06880112082) (ReplayFast.packedGroup 6 0x49b441d87df03b608940eb80b883b736240ed8cd4904736cca2c918e8877516486341e38ca21d0427c90111852160434c828503c6113403280b70f7e1f0442987ad1c7e36cc21d8dae83c7324c64b8c95080220fc21d40f5807a0ff41e388231c8e1cc407a843b0932128409c8ce103c631ba438c3a12251219e2da85a910c34044824484d95921ddc565415582aa19d20d0c449089a2fc40d08bc2908f0e942b68f0c8fa313843e84419880238e2132c04d01a5047e20c9184817338fc2008418809b0134062811f1af2211c8a1811f017230c41328d49044606fc2cb8dfe8173013408f8847013a02e46934847909a047e08f8d0a850f0104663411f809a031408f40b9817221c208fc2871866010c00190450f6a208408f91431a9d0a1e001804d013a0a1c05c8d28850f21f400140b980a62232026cd4318f6219c8a18d4f089a013476b8d0a809b219c067804d108e3242026c8670ca2033c04d89f9009a450c1439345282a109421f844d1a0a34bc68b8d2d04461b0c131834b01710a1e0678867108e450c1438d2e908f026c026888d11010a1e04d804d111e013414393cb02d21b0c4238ce910e22184696428781360134143888f9a5222362038b7e850f211c67488811a56305469688a30d860a1a440c651013627e48a180732496101c246885b1d75211e328809b13f210ac4408d2b1a0a211c6964881a1364a12025c04b1101013e02787a6910700ac9c4488187f64a7c08f487d9a5221c68a180732496101c75d8485091608e2437ca8514f60ab453f48678fb6218e0018d348fb31f6427e84910a0902e614480b890c311342b688a3233521762268ed690b7121411cce7f28b608e417184d290ab15a426d8f5323dd21363ed8dba908f088c36191ef108b21043fc8843849e4842137c651204251d413746639076214c331475d9f061c4c3b6920284df13cc3ae83d481ef0ae48d6826f01ee1ed241bc277254920ce1f78e9a90571df4538480d8a3230a471a48098f222942403c27b12591e7601e8084801f38ec00742499ffe477a0aac1551f4105f60be824882ab0fbc8834085844247cc3ce80850f8103ae28c8154810b03ac04247358ca23f5c39a867a8fe30fc480047ed84ee0b2451f47db87ae350a3e7cf830f9d1f6627e9389092a00d23e7d48709fa1b3c2e747c7816203323d4d487067d1e9e04f80dd00691e96a2586988ebb471c33a475784f21c2a3a2c67507730fbc1dc87588c372e7423f8b8a8bf7186c2fd4741813e426c19f473d8d822a522cec59d2201182e50f8a1d0c16288239bd1010cea1bdc39ac3ef0eb11ca69c48035092a039a391c42b0eda06a4a34802302bd16762ce86748e2f10c40fa8ef08e270b9474b889c8e17171471a449b893628aa380c65104ee546a375c2771c691b8e134936c8dbb084c83846c98d86304235fc25327e51a4e9bc91fc8d0329d4526466b896642220f5c4e503d5198e2b4937a8cc3006c8d945a58caa16922cfc58f0b3d197e1d094688c9f45b4956464b890e41ba30bc7b30fd64fc2303c17d273106ee2c781ba8c0b149c9ee4603807e078a2ffc6fd2201080e328851908d219ec19f83730e9e13cc60f82028bb720747f945d1831a0b2404881128b9b38e45f743d787ae000a2dfcecd1f8e3eec5fd451988d214622d2c4f5067d168623593ba8ab70a7c5974553a3f24ecc27b81ab20d1154613b92068a7711bc60c451989ea196419f45178c9a43a2007c651001e10c20d0c09d0849003e0d09195001d035e04d80d6897f12fc7f4450d88d213ac04d83bd0cb2063c7b7910a8a1716c43f78e53108221cc92d93710a030fb485f44e98b9a4ec426844dda9e61efa268c09b098f13ac235833e898b19c482e44bf849e0a2490487be888f02c4068442383020fd606e909f06d10f76880948b1f490ce614590ac83d7193c417417f854a2b920aac4691c6e0cfa09cc50b1ec60c1c168411f87f63fd2007c7530ce9000e69b8003001e4f82001c00302aa047c22383b504a6108c029817f03d61af4262804102720f7465f9179067220ea1eec6bd1dce3e541f6858f230e4f4c41d413984a61af4262804102720f746a58447076a353c6a6885d22f10f762238d4f07ea1f6c0b48f11119507ae25f825303d60f7430284310ca23fb42e294f087bb13140208cb91f2a17146a841eb897e094c0f584c50002010465c8d51088e10c432890191fda17141f6848d096a461c3ed883910520f742ea93511a9605cc67484fb0dad12fe12981eb097e131622385a525a105fe211811f0826495c211811f082641040298155000611b404e84471aa213142638ed502fe159c7c883cf0b7616ac25485230911131e0218041195d13167ab817f097f010c685417f9e0e352a09cc6bd0272094c22383b5197e0fd491f90eb0fb620ec002817d02fd04e66ab8cbb07ea0104875401f803e04e20fac01f03e9128e00f90128937007ca8b4489803e4bc2241c01f1e3111c600f926e8427007c1094131803e04c2221c01f29a110e600f94de835b007c0d64121803e0482218c01f1c790f8600f83e0885b007c881442b803e416a214c01f0aa1109600f93ec83f3007c0fc441f803e1a4a07dc01f01f50fbe00f9148877b007c8934369803e41ea1a6c01f1c5507ce00f81f2867f007c22140f9803e03e20eec01f03b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e0018265017209ec04d9049009605d414a404b83b6012c0268bed00963434132804b017235f420086c30136412413d804d0ca215bc23c811f1082146409c84f30f424aa42ea85eb28b2187c36b858f038f1d3c33d411f8af2012c6be86c3009a08eca2c856f158902e605c8002823b1cb419440b984ca02e421581c7023a047a0e3c04b1afa099405c842b0136412402684730d860eb40e38be9179a0e9418d8b4e838f012c05c82650ca2026c28c904902f634341268d7d080251641db8d02817302e4026804b17ad02e613282b90171047604d904900f209bc0e340b9809a08ec0258d7d070615d4a2c86c31589012e001804d01a20134132804b017204e413d81750ca2026c234833f09e6146408e41758ca2026c234833f09e6203209cc2650ca2026c234833f09e6146413d924300b23f5c84c93e8823b4aa42f586d70e9e19e205cc003009a0994025809b20920a5411d811d181e09ec2bc8be5044602e208ec00304ca012c04d804d20920a5411d813901a215e46a5817507da026c824829509b209ec9218651023905d603c80590686026c824924303c50476110856f250e05a401e8ab52382278c6a7814d107620f442987df0f5a04742898e3f0b1e002c0ec80f1197104e6132809b20920a5409c8d2b1aaa112476b8d5682730994025809b20920a5402685790ade09ec11d94590173093c54840ab8cc649b2042c4010d863c32025c003015609940258085009a02e402c842b023e026c232947516fe1cd41f6824d027252445fb8bd1178e1b240df82890636210c79082428273026c02c8735049a2fd42ee8c0a81730134132804b085602ac08f808501724afc215809b2092136409c82630bba2f245ea8175085d02ae132809b2092012c28c8651015651d40eb83dd0b39075e04d904900f2119432881d68157013413280850096026c824842b00f2071c11d930f09e614643288139255217b42f58e210dae0eb42be92bf084246f426782eb02f6529405580ad1be2039c163831701f614243398a371815047e04d904908ca194408f8f3e8573026c824829588ca19442f294468097012c0ed421792e223a41944139980230441fd85cc81732f145f9885d17f1012e132807901364124232804d0096071c11d80b900b204e4365872707de15d41c18217285250941d68709174a1cfc9738ba2842f15d41c183ad042d02e6132809b209201e40e38465009a1f3c2108485237a4fdc9c4849107c213f436580ab2061012e1328085009a09bc05c804a84df026c82484f909f6119479f85e518520a54887948f065202b4391404b97c22f6c5f2804b17c5087e03e87a4842f213455541e388ca121475d938902621ca2042c08503b70134068411f8bca071c10b87a4810b099404d8465023e0164042826f023e099404d8465010a51d40fa904900f219441ee81d78bd646442ab8694810b047c0eb826501364124042807900b204e423283ef0e4e1b2c0e386512a3a1a6c394829505c60e9c2ba870f284d075e132809b2092021403c811f00b204e423283ef009a071c11d857507060eb4a20945915922b1c3c48aaa827311943ec411f809a099404d9049010a01e40e386510272026c8248079023e071e23285e5291e0fac39394ee827307d40bd824d0272305455e83fd259105ee33b8ea525b104e611d9459049a0eb409c858f218e02b41d69561142d04e633a87590dda02b450f8a170f26288208fc09b2092119432887cf0e8903d602a8181015d021613280b90ca2026c82484f909f6013404280f50b1e30a411d811f02721bd437e86fb0cf23d8c126843b28b205ec20081c7248e324a0e3c421157e143c5594139823e099404d904901ea40442c0809b209213dc232865109f21e9417484d30a09047e02682650136412427d865109f203d4614823b0b1e02e4042811f0dea1bf437d86791ec6093421d945902f634ac3618f8e823f0994026809b209213ec27c80f5185202e48f3901081eb099405c808508ca194404d904909ee013433a910f049a03d40e390110dee1be409c94490476047ca2c817b08021b0c5618aa501e6332c1db8cd282f736246d7817b19a9047e01e83fd0876165c110811f0d8a1f5c64f411f87fa047c0bd8ff32492323a08fcc71023e338207ac65104ca19d404d904909ee119402681d70df220fc2bc83ad047603d411286c3155a2b145528345274503d61d6822101ea1b1410f8d9881eb15bc6908aa3068a2aaa05cc4650ca2026c3a08736810b119432882650136412427c84fb09ee136402680850cee4b642c78c290dea1cc480885810d320a148f381e301ea10ec7ec82631919021632882650136412427c84f7009a093405c81db0b1e219c6cb82b90bd6404437e86fb1ec610ec0569459104611244618a1f0d8600f464b8cd500ca021215cc4650f4a0ba4751850483b702e413284650ca2026c82484f7009a19d40e390110df2512411d80ad03b5071e23285eb0b1a071c3d240b984ca026c82484f708ca013405680b90ce6075c37c82b9107f3cfc2f282951ee6523a15cc23b03b71b1453441d789f61d6205cc26501364124056824d0ca2013433a858f10ce365c21d80b92922463c6d740b98b1e10ec8f380b92022100437e86fb1b123d8c1108cd50572285205cc4f70b1e10ec01e91e720221bf437d8f631046) (ReplayFast.packedGroup 6 0xcbc125806f11f610c40fc848d06ee47d40cb424b8ca20314037423183ce00da0fdc07300a209dc23282df244a0b0c015831703f641243a484fd09223712116d0490e5a036a0fdc27703f60de4015832f0e5a4122112c6c10d8a373a042cb9d010a2e7a10bc67d0e9e385a00cc037003e09dc3288677003200dc38b80d083ef13cc58e41dd861620da0e3c88b1cde07f2069c78b04c9006600c8037003e09dc069904b06da44aa03dcadd0eea1e1c56f40198ae6006401b801f04ee0694328809f209213e427d901123e2071a00cc037003e09dc32881dd0cf61d3c3a481330032412427e8491091a3fb42108ebb002e451c03d8f5f0586472c7744019803200ac42481ff239644a20eec037003e17140fb874903ba47c4824849129a603420fbc037003e079e13b912a83bb231c44b417b82f606660cc8a6d0f2a293a0ccc797101105ee5318a610f262932099c88b1cce07f2082c6e909a503f65d08b9f0eee2d7200fc0370ca2007c04d8279209203f428c817a81fb007c01b80fd2096026c82482790ca204140cc84fb02f5041601b809b209209e423280f5026644ac049c46500e641241f780db23e2079c082849101263aea099c09b0ca20ee493340fd81fa007c06880370b8a026c824827908ca194433c83ef23e21244a6940fd803e40b401b40db80e6014401a841b2091007e06780fd033a297c00f8e5d0ca2098c01b84310e2e3dcc06d412b80e6014404c8ebb03c204c499340fd803e00dc07e846502563a9476283ee825707dc895410580e601442e185c501be045424692d509460f94015809503f503f601b80fd003e170c0d2804f033503f600f80d3006e171407e91f7158200dc099865105d6098c06740fd88ca00dc02885c30b8a079496b8093019e39548de809d0e2e0f8205bc0fd00364c42042c7711741013e04f8860803f02dc0698091003e00dc042819d00a2085c4d8807301263aec76581750afa049c3288465044a12141d680cf013a098c175830713f2013c5398d8f1b9a0a4a042c01f016e15f47318084816f007c0ce824b2226007c4d380d3019e01cc04a8ebb08ca395401b8231139208b4328809d04c637e41c083ad14be3ccc267812b020a291489481dd069202da149ca4f148e0ccc521424ba22637f400f80372226034c028821713623fdc039809907da05d467e8cdf1bae364c3e48da8842f119404f8833013e11943288661214e3e9c1f7821702be076c12595290d3509ee249803484df383405242658f221e5c5b7426388ca076c98642438486293c50f82a31479090e12182a7054a285a121ca13055e28ea112c97111d20c9a0f1d16103c62e8c3c98b6083c71e343c5878516bd077e3cb877f16e507663b9878b16c5056e59d939f1679055656e8a5b158d05061d081b282730114969410d89ea4d0a082cfdf0ae5036e2be83ad148a1a0205bc1391b1d007e06984650ca2007c03981db03c501c65b4861116c9013e0278d930d8a0e945ae404f8ade375a00fc037003e19440d2804f059e0b1407e810d020a19d4799805b03362534067938d26d5013e01b805b01a601cc00f819b013e03740278fa7017202dc0cd80dd1fee119432881a51cd6085c03840b7803e066c04f815b209101c69b586f70ce901bea8e82970d3500be5b485f916cd007e2328651003e076c98680ce803f033c01b814101a60b1400f802f01b60bac14993270bda01c200fc09d006e0504162846502aa418c02d81a5006a007c03781df0cfa02dc1958c21111605d442f415588ca19440d28fed02aa19d4256813f038723ec34d41418282194423281d8828300dc0698ff702824c9c099c07300b604ca0a0c05b040200bc0e1810f028241920ecc1db05be0b94173803703b201cc0f1d469019d076e1d0839d0d35076602d823d040200bc9e6413f8dee3a42099c0db23fe04fc95d813283af373473c8b9d0efa2d720bac1750c1506865308a630ef2299a0bac1750c324d5a0baca6d0c1e29aa09ccd910ada1a02037c05b1f4e0bac83191ff07ca01bc210411fa78250ac73b85a30f0a2dc205ccb4523ea3c9a05bc0dd013e0b3c1629011213e429c83181f90cf9021652f819d14a901361279518806f00dc6a1404b80ca115c8c187bd016d00de00182650136012c2129049052a099402586510136109402680851afa02e413d8af114961b0c01b80590b1e047c0d0929717d5047e36184011a1e11249498d04808f094402340b9810a01345eb80851afa099404d804b084a516468784010d86340c1288846810b0134132804b010a02e413d8af100b24afc5f28e3917b502e6132804b009a021411d8be50136412427684ef01720fb41fd941717b502e604d84250ca24a543618223209211cc5ec8263108e2f4c18d83a5075a2a9a042c26500960214328827b1496163c57880590136109405c84191a5a1004112803d049e40d43f18841195902e66978221049e431a042c2650136412402584ed09de02141f683fd0802505c697408584ca026c8248651009613b4277808500b24264a7883d4810b099404d90490ca2012c94a8473009a08ec21280b9044a1b0c08f824f075a0214a428138810b347cab0808482735584553411f844a00f42cb90c72526112412b8d908173099404d90490ca2012c94a8473009a08ec11083ad1a4233a418d83a5154d)) (q (ReplayFast.packedGroup 6 0xa662338079013a37a417c81b705ca10b410ccedb09a600d42568fed1105084e852846700f2027414c82e10432084a0d3c059068606040d345dd8d9a333a2e8d1cb1e89173602e86550ca6507488383eb1fda3b6c85b803484270fac76d82128b971934a5745a38e56168a216c3eb0bde4f0ca43902085f30ba409783eb0bde4f0c3d4426586521cac13242258b4a535417c9106834f3c4406e8079044a0174233858907d639a425684d305ce069c216815e8b8710046a745c1895a41da193c32719050f762028e710b564a6c04d8c2d07ba1464177442389ee108a2d1c72d067d1676164818d0ba21a4a2cbc4f725c10426203807307d20424925417389c205cc8b791548a2b112428a400d889a47bc26d800d107115b61348d848aa715b42a94595a07a1bcc08843178ec20c5a2c6ce5720890d3e357834e885f101c731842f28b515e698391ce885f014c2174573a252075a10bc28f042d156e59085670f2a1e1c58d8b0507b22c8a2a9c21708ed09ee1f2920504f515161728e5e885f10bc73d454387ae370a191c323280d15060299041080e492c94280730b8212ec2458479086e0f9211cc2e9047114562268ca08a0b0a3c22c864d04a6185c44987bf0a0902ae936883b1d9a214c2b484db0a2a02ac0b48499250e44041268f788a2710dc2c08efa816b0d2c05a450f846a53ea284cecf10e6002c9984505800238ba1c0c3b307023eba264c4c9001912c694a865708ca13c404d92231f1642c4741801088a312c422844fd86da057a137c25304dd13be2b48dd8899322842a090ae893711242b484db23de3b5441d8007216512268de85451bd111e6039848f091617dc01a447384a6484219bc289066d11467c591010b66367402c809b031e39a480e849a887716548d0443580ca35fa08cc135023105de31b939d0c7d03de0bb80f6885f174c8ea441b88ae1b1a20ccf3d2a190fde738929b27ee16042e541f380e639fc24981f328b50f8625984ab09110f7620285e508ca50dc61643b9880a39c494d91bd0b560ec61d882ee876f4294838402d8d7a099c2cd802c87530a3c967439d88ce101403c83e70bc64f1c02c920a8597104c029945105950e2685783818f8a52c21bcc77b155a132456b43598b8219d20ecc1d928c22d821a7c28b04a6185c7914349807e0ff494943458ec21abc5b6433ba9321da4393833e842f210441c8885106a085a199c52b0cf905c6134817101521ee43f7861c8657185c43f43178516193418b85b0864f006464e43238c2e20ea18bd2010d0d0b1e4ff8083156105b6376816d02650b16590877d16090b0e32985f283af37340eb82c30f2a1e0c5dc42c383ae37345b6877b16d10ae65aa8b8b0efa2e3a14aca6d1056293a037c43d00dd0a4e5c58b8f0ee22e320b1d01102c5099608e8327013e0cfa125c433288d05f6134817c801f0fdc007413d8bea04f2008c4ed002107c635a81f0838f39740e341df8f16077a0ecc78d03b108c62dc86ea845b11ac2a941cf900a073a112c09f0675085e22a8542840b16a4a7342038bfa11420fdc05b297507e612a92fe836b19740da41f187f645f20f0c6470e09076ea6d8fd283a71c0c5c341ad813e06b20e6cd111df1070e21a8f3682db407c711823303f9043618581d281c71b34368875881b72a7c2ad8aaa812729640bd40198fb6006469b40378cc243c200cc0370032024c23285e5291e1c74328889d0b72069406d8389040a18e480f86ed20ce53ac36b40db88ca19442f283a88127006432880370b7219d200ccec708ca00dc00c81a50ca221e44fc806f89de13b48f88674809f309c0b68c1c80570e44037401f89da12f200cc01f0032013c04980e3006e014413b8b77106e406c0ff802b01b6119403980cf261e421c1758fdf099e371206dc2770406412a049c651006e007c027809303860774522857900321194612810d01b60e4c0e641c3a0960db4933410d83ba09dc32881fd0aa2406c4458e8d069e0d9493392af02ca21b452c8a648127007c02780190126038e03980951d76038c248904908620d62071c03704ee069410b4093806e007c13b8093009e406c2a8801900a23fdc07184b90cfa1d243ea910f092d038e01b827700a207fc01582e70ca2134c24889f88127007c02780190126036e01b827700e64c9c0d2809501c63aea049c03700323fdc027801f0aa2014413b84b916ee20dc175901b03fa036c5228579021a19f43a4837322521f5482590f5012504360278037003e09dc0d280e3899a085a06dc037003e09dc02781c6817319443a483230219024e52c8680809f013c01b86510e2e07dc1ac89f8809f036c2328651072200dc00f82770032170c06d8579034a013c2328ff70fb6291476083af05c20bb491282c3061a00ac82481b301720db4049824b14b2089453040b9836e020413b80e323e20cbc248848d0171038e0db80810da639ac39684d3017302e41bf8197018a23dc54089df1506531453e40db806e007c13b801901c607c40f081c303b63b1c06d41db8e920c8c1bc41c3806e0784232865103b61d2489481c301b5076e01b827703c207c41bc8ec70459038e01b801f04ee15e400c84650ca2397452280e303b6098c0d285c3009e23dc43740e3806e06942e1804f03f609dc23280730ca208c43a4912923e2547434d82eb01c6) (ReplayFast.packedGroup 6 0x2ae6a58027011a03fc0c3825501ca1004114809b0d7a4cdc68d80ab1e8e353428c8119043232e20c3cd4b01fe500c674934b01ca08a401386bd197209540c3883b10821f4c3fc8fcb26260ac20c3c40129b10466439887b1c0e1fec1dd8fa9056103fe07280270fca342a072c0ff1a9d023600194f7090e119c072809b01fe009c35e846f00b202340e59223096a1aa46a9844b030e0fb48db883b10823b343f58885023208a412a81d48233112c08c83d7004e1af40e0418780b2119c03c809b1ce204369fb827b1cc21682046c0e5004e197408c80ff09fe1af411d945907ee24541f6810d011a4c048db81431076210441e8ecd0fbe1e843d68187042610ec68542138c860fb42c783cb0cca188430f8ac30db61c542eb864a83ab0a2c7844187a8b227946be8267007a4f9c54a800b015a075450f80ed197d0436013865d01fe1af411d80e51bbe360421d84e925960432072d4f7023234a40728d4b01fe009c6a985c3236e20ec41c883d1d9a1eb4a078d4f1a360dbc22580270c8613848749177000e3902072c46f004e03fc35e823b28b203942ba83831589039611280270cba03fc1fb83ed00b201e407281870896354a0c3c02704ce1af423a85bf107503966c091b701fe009ca2c86bd047624546c080e519e221043fc8213049a09ac94381871a05084e01386bd122a0ac414285a11a2a039467440ff81fe3c72080c21315d503fea7b848701fe206400140ff823234a407f839d1036009c35e81011e2e0fb423a8841110a20ec3f58ecd02320f5c01381cb01fe206c2fa86bd0679040607f839d065503fe78e8487000603fca7b93c705b103fea7b8487000601e404d8463004e1af432e805907720f7420283cf278e0f442e083e70b1e16ac7c385e909ea0fbc0e4833f006a1904395810101fe4a1c126827f0cce0dec43d83a30ff60ad4159822105163602195c3d7004e1af4195433d8a86070670c934d0dc20ce497681c106790cae1958dc2867b21ac8f5432b867a35d2013c02700050b5e27b833e8533088c14c42d384a22b8a013c02717bd0a660df824f27c9084e8408b02834f0cac1a4415784520ff2094c28b064d009e01394f6821b1b1423782d928b208ec2bd8ac4804f009c6a84105a67e107a013c07908ce121c2378019004e3c7402c838d021a52f42e28fed04f2069c8d7944302ae0fac245810503890436237801900b20e34984807908ce0274109812907d63b6c08690f90952408426984a5214a030a086c05900f2027401a84672202043480a82990b0904a606b805900f2119c04e8e21006a0b4c88090f902524082169c059071a4c24233809d202a398472f829983120d0a109c21308de0064112c5171aa5084e1c6823b08de006427f8d5308de0e341c1857528b21ac456241a7871a016403c8467013a069c10941578b12379c2f7820103fe0b8437f827705a504361ea90b90069009e243846f003201e4233809d0b4a3c7402c838d044a52f47f69019209609e414c86e9239617446f485a102ae0cbc9ac8fa7220e379c086946507d6009c26591c685333fb42e28467013a169403c8298844b3c74243838d00b211bc00c846728b208ec112852f0d8a376c268941501ae43e416b814315862a944f280f1198514bea2c8059013a1ac428b84d109d6505487c91012a2a0eb42518ad7155a1e2456c45178d62183a112c46f0032354c14584871e3a0894358838d047651645504225871a5164233809d0b4a11bc00c8079050a089428b852f21323984a75452f89fe0e34233801900f24404a21914f07d6132c8e3867c8a2f1ac4225824d28ee4f4478442258d62112c27f8467013a169411294d50b82136485d8499282e0fb48db8f09107609344299287255e05a47f14487823234a21a4c44b0d620d2435f4421a55e14ba1dbc33d1add0b661db805905b10ff601d94e083e317942328fc12302134a08cc1190a750006358844b01aa00048ab4069851e07c435883d708960ecc8db80d5260246a4420800100d222149499157114216642c891eb090e4da210dc1892096086a1a4c3ed27e904665ef80030c161ac422583490b1e0ff4210853d1e39022e11093e70232022a210c6110b610ff6a7b860b007e0ff432e846f077e0ecc22586b1236e0d248ab883b10821b9c44285170c1e072c145864d25da20bc2ea848727ee10842fc460f867a343228bc3fd236e1ac4225883b007e455c3078f1d24861864a0183b30a2e32aa30cc3fd0d6200fc225915709421ac419e8cc88c1f183c308c2511a35183e2d8860b88de17f600c8d528b6300fc1fe865d0766112c35891b70692455c41d88410ff222143f585b10dce19342fe8487105d17f614592ed056217f42fc45ff983a128462c45f98c9220bc34386850e3215fc41844218bea10821fac4f1030a0fd2262c18f098a44222f6cce902a335340a88d1a8b9b09640df8fe5234912d6a8a833b0af610b61d681d6876f134402c8079013a10147c98e7125364fdc8de85ab0952388417784cf006a1c7c395841901cd04a66c382e305ce04a41db42198b82086216bc2d7095e17fa046cee71f2a44241f6858f049a023220cd29b03124bdc40990ff286a008c23e43439bd20be6174932885334fec0e2858929d5086651585c7096a106488342138532173410990a520420b9410c948721e5))) (q (q (ReplayFast.packedGroup 6 0xc206844d051e0052034c00d08de0064013800300e6118c016840d07ce354c68585d5089a41ca016c00d08de00640168d0b00d221746b240698532353a016c46f001a00640038d331a0a0a64697400d801a354200ac0270d5a154a006c46f001a02846ee8106801b003406280e4801b042c03486b9002a003401380032286356c5d68d60801b35340068d4a802b00b403486b901ca042c00a9223004e000c8a18d231ac209540238289294603dc674856710e64d3c084401581ca00b4911844d00d21ae400a808d020e45d41d9856721be21cc9a6873102120d2c67484e70711005612a8d9110a2528c00a934d0ace0432016c0e5005a031601380c518f500b6013810b0006450c6a9802d020d04363988ce9021313c4084406988de042c0839197004e000c2319143000631ec0348d52821711bc08391971e720fec6a74069804e042c2ea8e5507da01a2085c3a910fe221c3f587c50b920ce2016c02d1a1504260c48532820f001c69440e59002039207bce091ca64cf48d140e59896001e23780070032354408380f70d72039424d8d4c81ef041c07b8027000601cc20380071d7612148a19305099e0bac072810b0d7a353c0848d0b1e0632e40bc82b703763b8a085c56f01c9042635e90ef084e4382072c0270006001c23780f7003203946a54107804e4bbc07b40e5880e450c029841701c903de013800301ee11bc00380cf01ff119477d85eb00e6101c75d914300a6026c738929b05de11e428c8e7f245204aa07bc007004e119477d85eb2286101c237801900a60c0204bd14301c9001e07f810707ae025c0038dc2812f025c0858144812f025c0a28007800e009ca6e846f00a6101c0399093087e492c942814d021a12a40f69289019e171c91083e9013604640f9409788de009c083800700a604a40508109082647547ab83cf0b1e12641eb809701ed04a60138107021247542c783d7025203146f08c9d0d7a113401d412988de009c083800718aa025e04b80ce8213009c083812881ff03fc0a240f79aee363466d810901ed0536849924b250a516c2d980d0828b041c2a1412981ca150a083c3d7020e03fc3588007028a4064a5e8128828b009c083904101fe36fc14c8d748213010c14340ff804e4104003805308de101c0399093087e492c9428ff7021a12a42d793ff019e0464068945b25120fa411c810881a3101c02980ff01a248ec09382e10bde0422068c07307d20f9472f843701a104a61f691e110761ecc3f593f118a1041e001846f004e001c029840700e6424c21f924b250a12bc254810729ba171c08680cf244604641d687090af6075c11f876f0a8a0fa208cc09b08c60fbc13d833f0e561062086c09d08ce04349844107820e3542085c027000e492c942846f01ca025c06784a91f0e16ac0c9874b2a2615ec04d843f212601cc203805308c63bec1f2833f1c421cac22084190925025e942843f212601cc2038053013a119c04b93f705960cfc2678e21251217a4220945b092605147b885a0820f001c01392850b1e0394083810b018a0464645825f0a16321a08cc6a3089600ea085c02719ea064c12694f52a25041e0139285249612a4203807308de3e1c2c7843f2126014c067809d08ce025c9fb82cb067e38840da8725088251c42498567140103fe90290d90bed0396942941b0a26502a003c00301fe009c7fb9041000e356c6ab82991a19001e0728027080e014c23781070142001c8209309019d001e08380e5000e357c6b384ef0645041e0728027080e014c08590412612009c0858ff720820394003846f0a2a041c1938d611a2a35942b482230d86211423b41078d62009c085846f019e101c7c88107000e04640b492870ce60a6c0948e9d166d04a614781288233042c013924b2082039424c8ff710aa357414c8d0e821703940038027080e357c61d8d6709de03143589407042e320a083d3cf01cb039407fc0071aa10396013840700e6118c1f284cb01ca11bc2a09473019e02742d240d185c210e2003c0d108de033c00380d10a2a009c2038e710b1e0e0c8ed40d1804e031400386bd01a2112c9c380ff1bc503460138407000e031406881a7000e009c20380c501a2356c35e81a701ff126c6b040d1a7ee175435e80d118c60bf498d91e481a34fdc2ea86bd275245d4420888525da45d441c883510761fac35e8c650c8e193c0688488800f001c226844b190a009c203807308c60f942658efb0cba02747c8924b0b021bec94482ef09763bf427a83ef01f6041c085833f0b12388494581e506fe0e12003c02701ca11bc067802701ca118c77d85d5000e03fc0d38d5281ff191c12a86bd187a4bb443f8ecd294219a42818c58800f191c12a802701ca118c77d85d50d7a01cc8ba883b10821ecc76687eb110a19a49768c611daa053c05381e1000e0a1441785a10a0e3402072c40700e6118c1f284cb1df6026c738929b0df64a2425d8efd020e03ec10a928681a30a14a4f40ab80ba041c1e7408d908220e44428e09099100ee14485091c31009e5ef8f1d000611bc068848701ca02342328027015603fc91184b104aa33a408c8d1b197200ec18d814d107620f43f587ad22be002c720414d815603fc9118f8b01ca1004046809b004e1af432e814d08ea159c2248d4d08ca13ac9fe93031e99046691186a908a1) (ReplayFast.packedGroup 6 0xc9e37b86f2864b4b9415c87810ef22d5a191c01908be1944a538694815b1d0c18d8aff015a2922180c09b0779085e3238289042d0bf622983b50f36190440540b3863602ca17ac6cf26fd0bbe9308e5d23a5099e3238ef484b707c43678fc281af102424285e5209a387c31b40b984ce06fc12d927121550166328845f0136408402c84031fba12045bf80d7005902ae032822905121adc0b782b10fea1fcc3fb87eb1c121eb4706808880a7094c803402b882206d45208053249a194425b928308be150444d84ad04e615242a6842f209206ec0158ead11f6516c05c80ab1892234216ec2231db10b6622f85e508120f8c34a91811fe10b5e5f090bd1ab1087e22f85e5043e23c2169d143019907b604f81ed09450b2e35983aa856f027c278833e85672c0458782a715cd066e13d819a81af035c2bb42a98ca2006422f92030ec651ca05cc0b9213109ee3288e3506ea19d20f3c01908be194413d81e70eb900b6246802c850f1bd42c085ce84ff194400c845f01360cfc29280ad2255042600c845f0ca20424302924e84f7480c389912884e712dc208885b113509ae901876d03c20b9474b420b8ca224b413b80190ea619d48a1889b08163f4c24294b90bd6173c36784c109a63e8c0dd414d89e2027c19f866b041500b68e383590975005600a802c823b05340c0811d1835097e0c68055015e032c9a580dd204653f41a6831906ae067c32b810f28ba0724220806301670a2405989d4842f115c2738bb121950816102821684971fd4158424786a2450211fceab2462059a11ccf7528d603da11ac57109d63d2c90b42258ae2143210dc45f08fe3d0494d42198812085444a421788be027c278818501ba3c54675909f06d20c949488f6f02260d1c742421588be1024a1c42058ae2117c04f820481ff03fc8a1941a842711a421142058a3213c404f8f6f283d07568a181da825b006c10240f581ea075492180cb023a1174109411d81ba060402a812d0b2a46e4948811c820f1054240401580a6226c08380148427490c211416188ba0b5a098c4991ee900ce02c924d01364d0422d84031fba00cc90284ad026241b4269411d830203740b0811d25d1081620794d7079e16ac2dd84bb091e4daa0f9c45905222b4c13085a6802b100c7ee801507a107b627c84fb23e2443a03fc09f00fe1e9a045c03d011504b60c0812c816b115c05a41e588b2172a0f0c43d04950756921821a8383032c00c415182a2523a0ddd2f9003106d69348018834f12bc741412d813e04b20c9c2050ced013e636804e82430fbc3aa407f824201fa0c3d08320d5055e13980a882a3117c00c414f807e0ffc427414d85b611741fa414596662a741578b2c82570a3c45290972861042620793b881ef15c4409408d9a96023461980f718f6000c204845b019651bc08492230256120413c904b0b720cca095c6af02550426147867f01360cec685810909ba3eba084c67f17c61abc3b0810882573544147812b1f5e1efc7668d1b0e5e1a82095cbd90e5e0e9443a86a081ef30cc63d8003019604ac5ef8d371f5e1f043d6882d28de35340a68d2907e638a48b280f7028a342c6a88cb90b721314a26414da09e49646a886a51a1505166a68faf0f8220b422c8f9b22b2342c911925902a234a467480f70312412c6a8412b8006032c22c83ed081e11fc23d8bdf1a6e34a401f8faf29c23e6c3e0821d1a1620b4911915923a2130c2ea812b1a9a03dc6a882790b72442412381fc8257026c33f812989d604662af833f0e4a1b7a086cd3702170fcc694410985362d02083c40f28de0b72080cbbf18960fcc62840f79f5e1f0c44283810a7e2282000c0011b1d03960008dd081b700046d240d58002374a068c0011a1102560008c9a811b352c0018c33011a032c6a7867f018a34dc04a80cf97be0ffc69440c587f22f7a046cd4f011a01a461980c5221250f412680cf18ee2f0401f8877190609e414c8c72819f093414790e317b63ca45f3827905322f5a062c67f012a31ec5ef822902ae538401f8cb2812b116c04d80590066100c7ee9205095204c4a3784d2811b353c0348c33011a442463d824d1c62438c5ee408d80d231ec7188bdd02ae32d2034c0cb186500b67e98f2524964a14944858101a2516a013d341006601647ee8015a8860ec2006c00118ad000e6a1800188de00b40008003034e009c9778001800231ea003c0db02010006006846f0032354c013801500a202c4006846f000e000c067904b04f200042dc82350a1e07f44e291c88003041c006801504f2009c27f8d4f07f6000406a84990c8a00242ce80f505ea346a003c0b108de033c0038d4b001a0054058846f004e033c13c904b0006014467a818f00d202342dc82350a1e07f491c89810df215ec210408d801a0054825818919d205a42268d4f1a9a137c4764069801a0054058846f004e033c825818f04f2000c028846300d216e411a850f22d607f426790d480d3009c0068015016211bc067827919ea412c0c783ad0032000c14d84630312026c03980510d6209ec04a828f15da2a841548b30800f003400a82792096026c2378027000602c400c80071a560a3c67a818f0312345c6598ce91d8634b423185a50536521419682d2805b17f40064015801a11bc00c8d530d6201a4016846f001a00646a68d53004e)) (q (ReplayFast.packedGroup 6 0x840398069002200840248019008e102c8a1889b015e194421581b5119652942b385490a9a454c82487b71c8e352c674886525bd01a600880210142012405880cd0032011c2b8840b036a3542028c2771a350046010807300920064023840b015e06d42bb80af0042012400c8047002202c403f820b1a9a4ac467491bf1a3500860248019004201f403480ad0136146405786510c262f7c6a7805107fe491c68540af80923542056c0690f8d01f601080490032004405880691866354407a88f717be35346a7803f08ae033c7e4406980d20062010c0490032011c2f2802123c605446a84021808e00642048fc111e200840f884912092354200cc01901c9012602380b10092028416983488093000c0de8049015d0156a2c8c0b04462fb2024c04900aa012e0258bde80ab004402a865d008e02c447885e50812087c011807d1f82196432b80b3044a478c265869724620a5c8dc86d7207a05a40c6875b19d2352c68d8255015902ce023943b002208640c785768093004402a865d008e02c405980dd023a01245ef40dd8022097c10940b383021024a1d82191f82153c88240af837a1f1a023c0471a6e531c694409f87da51ba03fc09f08be08142788651067d011e03f80af008e000c0088c33013614646a88d3719d2194492186131a3601446858fe905120c6c12881bf291901fe057804700060044058842b00fe317a057c0b10022000c0238c3300fe089469b8d4b19d2114c035811a80ff015404d845f0302037427b81ad02c2084c06580af02ca195c1ab810f28ba072403f4047800630cc0598011016235446a680f5248633a40238d1a816734dc0358c33016600440988d7f1a9504c603584531baa433c708831909b2138483e8cfa8167004405882db0166367c6d38cf7008e434c6c292231add02ce0089109049a02c416d83b3016636f410b8cf8816702c400882db11ee442400180cb0cfe42d43df881f00d609340988c0519f639140598d7b04ea3642098d0b50f8220b43d687bf0fd601ac22983b3042e384485581eb179e138c00283f323a2460c12d8ebc820f07dc71a40f18e764c2c7e340b5878634aa028d1f128990126058808105b60b5c9a58049086a0c72024cd630c06344a014c5e1202100466948cb9002202d40248131085605ac05080810032117c3288143020e12e40cb8029067e13640288d4a805300a446c88ab01e22332098c011009202d4032801908be19440988c3301360cfc26c81371a6e0b643228f8d1a9d04de00c845f042a352a098c651060230ca05accb9002204dc05a8d4d0262352a05ac049026e0194008801908be194415b816b22a61ec47048e07016223dc05a8ebf19f504de02480110032117c32881371866026c19f84d90c8a352c51782dd1a9d04de008801908be194415b8271100e17b2024c049197104c626d80518942400409891708093004400c8651009210ac028816b020e19146a58ce902e63ae4098c56707da06d2083c0a128de0fb481c8eb9032a04c2028c0510021036e0658bde8093004400c804901b62f7c03486451a9a352c69b84db284252e206dc0db0022006422f8651056e353467482531121036e008801908be194415b80db177e30245e78807008e2fd206dc0db00210126008804900a22f7c00c845f1a9a352c26d87f1292e353c2b3810681b701a400c404980d6114c024801908be194405882b711ee01440b58e0a80a330cc0e08bde802334a46a88cb90022012c028401181b60044234853900a202c419b81371a6e179447884092876478c1f1802300fa159c2a486950d2e190411f8ce9258e215c35d873b04aa3bb209bc03f07e63fcc40e88271c120bf43d784e1026d0cde06d8051002209c419b8d3708120ce6a378d4a866f0ecc03284531a960954144879d0d7645fc68583a52446346a09bd0b51c26414c09b9182863b42f46ae40118022353216bc2d71aad00460288011086a352a16ec2d91a6e08561f982fd0bb502661f98c528023014400880a104e100460288011009742f46a7401180a2036c02582711a9a117c1d98065010202c469b85e511e2102410a809900fa07c491187a5002219048658ce884e302043e3404b80a230cc6a68fb707e6114c01f80650cfe342c9118d1b05124f6c7168e1100961efc3e0831d09c6207c41683c7296a096e2cc932081b701440588a1880a32f7c12d8dab00a2096c06d952b1b3d036e1a380da84b706f402894c71a6d06f6034800281af067452f83ad149d014606b8bff01ae3034028833901ae06f45e58bed04e2301a0dec0d717fe035c606833901ae0d0c0288bed0b36026416e8c0a81af01441a58dab228636a46b782230d6e0cda04cc0d7081251bc12d405186720144039c0a10f8d01461a183390696226c8a18da919a236ac35b8041239e1ee477087f90fde0d34267826d081601cc02890ab1c3211cc0de858f043a026486a8200869b106c6d3434b9aa20ce48a18349a6ea1ee4770931486870ce419ec0a127bd0ce60018bdf06720d1c1a19143019613fc62e8c1d0bfe0cf219cc34306720d1e0658c4a8687032c62f43398686450c19c43438816032ca378c588673032c62e8c5b0b261adc19c433d8b2601241e488251dc2393a19cc45700750cce0df90aa865b1d4c2908fed04f90cae00c845f0ca216dc90187130365) (ReplayFast.packedGroup 6 0x30ca070c09d001a109407041eb813a00342129197013a10946a8809d04a6034439883bd0c8201140c741e5819200320e6cd4f15aa35420a4c0810502052411d9459039a2a4a0edc21d26b634da0ead35b1e5e1a7204ec09d001903ee13694a881f303e407d8530834f0f9c2f581a6839f00e422794b526b63ed424e93208397047c4be81b2839314c4907853683870a8c55d413184c204c20e0c6bb07a506fe15382a3152906f636593a4835b059c011929c831f1aec779418d85c20c2c22241818b460cba0b9c65502c905ae1f78e4282cb0274230833e82c3194416140d984a60a2c0b240cf813a0584a0e85a0814f094c61940158bea13fc00180c901b20274053846b02d60fb406791bd203230cc17784cb04760f0c00a906d0c2905ae06c8bdf02d637a41428c3304a63fac6a9404b88fe012a0b5c19f19d205ac1e18c3282d708a43e88c3281b3031c0014049844e036402441658c2e092a01ec45d09d600f408c413b88ba13ac08c8409007b00f4019813a82a33dd424590a0829f11740e782650732485a09dc4d5046a0b9c3b54137807e0fcc96083df1e263d941e283c70412127a098c64726b904ae3768754823b0e3c1a9826482370ffc828410fa2a63dec7be407d80fa1e3c3c18ae08213118404e843d038600ec2b240ff8862194404e808d065638d4196867481eb184ca0640e5a8be003206ec8f5049a46949b287b5087a20842cf867481b7062c13240d189d615c4068946c805310ac3a78029064503461f69364819b118404e833a819729bc5b59227164503160f38e34817319d4311811e81671cec35d803904cd02c6230800c815f1abc9f7402788d6117401340ad873e06ca053c46b0b49026e671832f0732030a04bcd2f1a4a1a9c699409595b62b5c3b88ad8811b000c03fc0c7001900ae6be802b1b3501f65588775155d00161ff800480d749846fe907880cb0eb45824059813a131a02ac2530009013e35d82668097153c23e400d801a31ea015c4550d5e0c5a013c00d012900860118017021d00660d589cc802309b4015400d804e0044058808d001a009c00880b1011a013c02c8019012e026c0258bdf1aa6491c010845f04363d3a027cd51012e07040278d528097012c00cc027002202c404680188097342c0258d5100aa01660138d4a80ab412c0138011016209fc0468d52809f009c00880b10119012e0088c5f004e0044058808d18b23184010845f0212194438090551fda171462e82b70cea31142968c27009e3a04360932a807b1b4c27a803b0ac6157a01dc4f50e4a0cfa019c6d50cb6184a013c003012e13fc0588027006635446a79445004234a46a983b308b200ec68582790b72513414d80cb0c820a3c5ef8faf0f7e43a467480f52806191425c8d1b04a22ba201dc0271a9e025c00180331aa251140108d5308b234a41d9803b19d21384922403b804e353c04b800300663544a2280211aa6032c5ef80651a5211641d980b101ea1e7465c4033807634a432e807f0006025c0198d0b01962f7c7d783810f7e13847668ce9281e0e2a019c65d00fe000c01980968077025c0138d4f0006103c78b8d0b0cba01fc019c6a501b5009e013865d006604ac03f40338066009c2fa8097000634a4065804a8067009c32e8097000601fc69b84590d3e00ec9a04027804e01fc0198027012e000c27f803d1aa6016469b403d804e01f2019c027006601f403585f5012e000c6a9845f0ca21d5c0e08d0b17be031402a803d24bd00ce03f8027804e35440198d2907e238c2019c5d908b2000c3558033018a38c2019ca4120e6342a013c67f0bea025c00184ff1aa2029c69b8033004d029e04b80031a52053c06d4097802230ca01dc58f007501ce3a7822e809337ec3e5813a8057029c7009172802300440394015880601740249472802300ac00a83bf0022354a015d36f002b141400c80150a0a025c03f8cb92506410425b841101623c942568d53015a00ac15440ad882202ae2bb81b4812f00846d6407f9aa200360068d5280d32c3c23f8b188083065c306401581421f1c034833d01d2226c2058041002a00848a181db249615040da848b0ae209ca020c041002a00346a8404180820cf4034840b203201f60108d52808319fc00ac0151a1607946a94015802a353c0208d5280bf020c56d4041867a4964020401580d20cf400a8d531a1607cc6a894e300834dbc69440158bea01a419e80e9039601f40208bdf03b600542a040418082354c6948459052240ac938805e80fb380c6a940699a6e0104124405f84b21fa49d786890c12091200cc0d5001a0062023d45d0599002e04e86dc800b08a4005800527c9002e14586ab04520ac49f287f700163b42021c221007a1eb43f090c48027094c01c845509b640a48ef80130f31003600680a1016203340068047014219746e5805f00420754941858f00d2010c2bc4069aa5635d202fc0d1224a38541994047808e01cc0064047801a008402392592506163c6a786b71c3221cc43d8e091ca61eec1374049895a0f3a023c33d001b011c00680490042032c5ef8d0b007a08849238501017101260238c410cba008405890d318a2025c066400d808e1974010800d01a2191c04d844701fe12fc4314047800630cc010925900be19740658d4f17be02ac35b82291f7e07e2010cd290023)))) (q (q (q (ReplayFast.packedGroup 6 0x103c1e694d7002e118405680c301fe4a0c063925900360174016833b02e204e425784a902ba01040a1867d1b950576006840f079a05c425784a924b2031c140903327b9010604e800d08c2168c020809a82872c1c1d6897929da046209cc09d02862f7c7b48313061e046415b90f91b960a0409c94ed21fe120c294816f02ba01f40034139895e12a4020c139008105c6006840f01fe15dca2f40ff801a535c00b8461015a030c02e840f079a00b40d781b101fe510c072804b008217cc1708f691bd503fe207946e815b003404e802d08c202fc05680ff242e00eca1740ff801a0274230840f015a0f340b8817501fe146c9c8804082eb103c1e6802d1bda01020b8c02d214a076207fc00d081e517a056d4d700ba103c1e69259005a4a0c0069443008237b48de909d02e218fa020c63b0c6e0c4c7b4402d80fe05d4a1f928317be00b417794ff030d00b60e9802d001a027423083ef02ea01e420191d3034e06d486b402d801a06b40e9807f02ea50fc020928308c2027400683ef03ae050474a80ad0366030c16f91cb2372005c01283d5005a08040ff8371050603fc7ea402d813a003400b83d507de078c1408acf04fa0dc4218865101fe008401641e3813a1bdc71a848302423e5429187dc835b01041d68ec1033a06b40ecc00d0806474c73e91bc83a700340ba81d30806517a0e9d113035b01fc0ba943f25062f7c0c3cd511866353c92a8d3682eb06b4006804108c215dc04e8f4082772adc6a74041801a118403581f5008215c40d68175081e4964a6b8e71002e0174982809b14b2065c0c391130502372c09d8a291462237a0c3c00d2316471c279843082eb0034063804100d605d402e847f07a105d60d692610ae24a0c52c81971a9e05d411d81871eed06b623f83cc833b38d4328836b0ce906465488a990f0e2a5a020d283287e01040c3c40317be01fc6a78c33014e401c69b4041813a50fc03592831ce23ddc1e883cd047601749308eb31a9e296402041738bbe48d438d4171a1863d120aec08302b905be5898b110eea2c320aec9ef13ea1dd44f94157942228b404189da82770df4947837e827302742d1815d27221b5a07dc0fb1aa504a6006809d08c215c4094412d9a620fcc69f412583a6295c7538a6c81bf037c2d6411d824a003208cc2e320e9040600684f703560e6c0d6829c81fb0a4c07e8b950ef22e4207ec7730f0a2e4a078d2db0019034e0f180d301e21e3c3c38b6881e3034c5b58795176d036e0ec80fc819f15ac6a640c9801a13ec0b9407386aa13f2002c06b00e6032400684f70356059c0968004819300340d593f700e637a42f48396808b011432293eb078901ce0068079019e4fda002c005186501ae001806b00e6027400684f701924fdc23f841f14010326006807911e2033a039c00d00d60a1400180c917be10ac27b81ab02ca190408480c7210630cc9da816702d20c640b7940522d21ee2035c00d035611ac0618023276a000c0638075002e4b746f4806b019210ac08e8073033a09944b8875b045a46e475a8115203e047a039c00d035610ac27b8f9700e605bc006800309ee05940d5846b0ac211fc06486410186008c9da8169018e005c5ef842b1866501406d87b907a23b842c78d510d76199a039c00d035611ac27b92dd064241c400180c91f2e030c01193b506ba059432b811d018e01d403b8025002e37a42158eb500e6280423f83cf0d2e17c490c8dcb0566040406dc00300d600166948645000901ce00681ab08d6030c27b92dd064241c401193b506c20d747cb800302ca190408e80c7004a005c035842b0a9a517c1f680732432372c6a886bb00d22c8c3c78b0480e705bc6a88d4f197230cc1658d4a80d7027400684f7035611ac2b89217077a15843b3841f0cae4b7406d8150800b0284053800d0356352c00180c917be01ac6a884f702ca19042188d53014211ac787828b231200143dc85cd07da0fcc6a787ef1a1634dc8a2807907ca132c18c903300e6165a035c00d1dd646243dc83ed07fe0fcc7708d4f1a6e47ec0354011801a03245ef803f0356126408c801101e219148fc8f112546346c0b4831902ae1ee440b817c8233126408c8571221a30ca08cc00d0c8a499461940f18932352c008c00d013a02840648bdf007e13dc0d5846b0ae241e47ba921722221cc40b4818b01521ed4410946f1ca2061c03c84091bd2041400840e199d200e41e184e101521ee43db8ee11c8e35440788039078602a43da88211aa239443d687b91dc200cc0508ff3206e04e47228cb90b1e126468580e11a6e4d6c34e80b783aa087409a82c90506402c05b81fa81c300346a7807911e201ae9c08d52806714e427f803303d6003401f80590c8233a46a9828b04ba17347f58d1b1a16353c01ec753045d00ce0708171006500466b28011187100ce006809d00b215c4235807f0066346c0c880f707de196c01e858701924fdc5ef813b039900ce006803300b206f41df84bd20f23dd4035819480670274369803280d7003404e83bf023201642b8846b07de0dcc1ba836d0cb61b7c01e85830b0e162c24980c900f24fdc01a813b00d601840fe91cb0ed6075a08cc00d013a15c423584eb047204620b8cce901c205c40f9c00d01922f7a0b8c00d007e031c6a98171186503860068d4b1a9a07ac07081f1818e) (ReplayFast.packedGroup 6 0x1dc03691471ebe0c1411e4001806238d433b8fe7042e00ac0468653221e1d34061806700d200040f98263015e272412f8de70c023482057cceb00b60be410c823d027a29dc1214069944e000c0f989c919d60be49e1823d0275019e184811880573f9c71a821703ae00c471a8fe700ce443c3a3857b0a5601fc0f9847f146e35f4015825700d2289c74083292012429c09c8023018501a61688ffb060e053453b8156805700ac6c84067842e08ec029c1d703e615ea018c031000602c400d81f301ca01fca37800f00a610f432980670a4e0804338852b0c7e05dc9b381ad099a3b6c5c48fcd0bce01a40d8946702260182034c3ad046601a45138d1a80d327240f7811080cf00c4001800f28de00341d6811e80a702c40fd8051a72e0592024c237088900c6001847f075a034c00780510e9a1d1c024807f008a003c0f9801b01620fb41028d9d0cda18e410e8053285e0e84a4c80c3186604a403181511e0205a43d580310b7a15b2029c3ad04c5011636a86530b5201149b34051875a1d1c02840498c4a012400180b10812050c00785f30caa0b8417283a700a31dac13140498bc2194c02c86250da21da433a8003016207ec2164045a6a209f2019c0a11a9a00240f94019851602bc0f94015824609ba004c0090ae230cc6a592b10f721fe4770825308fe02c400a83f3044a34dc0b7805d035a354c02584cf0d5e4e040618d51050a02bc15886e3051a096c685821d0106346c0a3827704c1005695887b90ff23b84129847f0ae2159c0588045231240dc24c858f002a01740ec81ad009615240618165050a19043468fb91aa6354435780af00d21b8c0288d0a802b4ac43da87ad04a6005469b900526b6342c10e926b03a9004608381f0801330cc95887b50f5a0024008801500d603041048187007650ba008c03300220fb419c401184a600640089188803313dc06081e50162039400c8ba707da0114841938b029e059a019c0b109fe039400c83ed008900460088d50802b353c7a18d368013094c0198ce925621ed441087ad0f6220a4703853901ca0fb48c48009081201146a588cb1a6e03a407084e100ce1a74789865d009100261f6825300660054029800928b24d6c69c8d071a7a0f0c08d405384a6462405b8053034502de69c84a11969002695887b50f5a002405b88891e8634fa05bc253206e163c8c4849925621ed43d68d3d0d3a02dc789400981d2094c8c48ce925621ed441087ad0f6220a470385390cba00246728d571a7a1384033869d1e26012602481368013094c81b858f2312126467492b10f6a1eb43d88e07007e08a47a18f7d011234e409a800907861fb47f0831b1a31005612983ed206e163c8c48499006601146a588cb1a9e0384087811b002a066c09a8d0b0ca2044c0d282cf01d50a260468c3284ff057409542798442342a13ac3f91b3d09ce04680a6843f087c04d42719eba18cc8a34127824e09be18a8146838718ac1374145828a09c40e18b5484e30a941538aa884df0844189823c84db27f40418aae84d72ab43c78ad884c711fc0eb426193e227ac15789e084bf080433881fc84bb0c340a3425b85c23dc2040c3ed24d101860408060847b020411e4237810208da11dc081047501b60368bde826f401409b4259886609aa10dc0fb0eb907b633981ec83cf49ec22241bf854206fa014c02903e105462b88150831b086c0f34105861e0632048c0fb0209011e0488046820304047544255a812000a128c521064d092e07d839084930234939424581f6547211fc0fb0d3108e607d8694846b009c2b2403b804e00ea116c0c12295035606a801b1b5906f60de90fb0979089e2bb81d6844b0ffc6a74223a02204720a0c6e700ce113c8e883db0f3615fc27284a681f310240b7409d813a03e2066c09d02810036066800c843f02742d14181813a0602084c109001905960b2800c802b0054006409b8136003207ac09d01e9016602c800c82d702740b540198032003201dc09d0075048604e81208017002c006421b813a0caa082c09d02090866984800c842f027419d4215813a0f82109c65f0019082e131800c801f003c00640eb813a03aa0d9c09d0365054e0a9800c841328040064205813a21e2100c09d094507fe838800c83f7027423841f9813a184a0fac09d088507c6218800c83d751a400641e58ac200320f1c09d085107669fb800c83a7027421241b1a41600320d7d361001906b68de800c83573c1400641a9902a00320d3d2dd0019061e6f4800c82eb4a740064171813a107a0b7d1fb0019057604e83ee8287027480641398352003207fcdf30019030e061800c817b02f4006407780ee003203ac075001903ee236800c818f027419f406d80da003201ac09d006903060d5800c817f06c400640bb81760032056c0bf001901e6060800c80bb01e4006402d8f7249743da401b801a07945ef81f1003600b46a792590b1e342c1108ed8805b014c02e802d1a9d0176006801b0b1e16dc69b8d51103203ea016c2290142006c2c780a71a6e00b46a885c51db2342a016c00d080646f401c801b0b1e1adc05287b91cb23b8414292811bd219042528164803700349418bdf005a031c00d8d4f1866354ca558d3708063ddc14c8d0a8027352c6198d530026353200dc00d081e0f340b8801b0a4e517a00dc09d001a)) (q (ReplayFast.packedGroup 6 0x2c40ff80bb0096019203dc25b00ca0174025818680cb11fc0f9801b00c901be4fd8083155901a60d9803b0ed5019e18783ae80b30aac1568a1680ab094c1278c2a80a7194407582390b0238d2028c07b02a9013e06780011a95012600094631b21011e1d28d1a808b006c0048d288083006c0048d32807b00040b4822a8067508c1624015802a036c3c787831775008656d8ac50f060de200ac0db16da1dd45b540018006006c69482890002006401f801502d2000c05080a300120082000c00301620adc3208015031230cc0c2818b0002354465c81c11a35007e2f181d8802b000c00f8019002a0004144803f000602c401982b709e2006c02083ff1a9e00f429a81bd01f2043201ec641000209cc398803c808300cc278800304e60a248c484990a6a1cc400c803f01620adc3208001007b063c6a84015800209cc14491a50f6a1eb40198003003600640a98ceb1e2a00f423f804125663abc02280470ea204d400a8f7d1fde353a020c273093201048c4404599d64574757404180320ffc6a7800308fe02ec1398499096612ac3cf858f008100f60198f15035e000c0a9800104e60a248d287b510421ee47708019007e507c01e8499239a4bec8c48fb507da02040d68dc31aea42546e0403d8006507c78a80bb01620adc278809d0b160852019c003003634a41398003051200cc7ba8499013e4622019c273234a00863d883b3000600640008ce9039a35446a68647243e4ce469b80f91aa5007e00d8d28801f013c698400d811a4ad2005c123028d000614480190006006c05880010ea6007ca378021001a085c08f800f035a002c0158e6f0e22096c0a2400b8066003c0d680010ea60084001946f0162003410b811f203e006400d808d007a01140a38f690e1a007475791ab0d9e0b9417c80e700c2002a022c1ad0006039405880010ea60b7c383825b008a030c011938b03020dec294851f092e40cc0b2404585be000ca3780b100021d4c0db8159056e19bc029401d803a1c32019c00f035a00043a98021000651bc058800d042e047c00c82e305d21c44386803d003b08dc0f3400f800651bc010800d0162003c26b909100ea4294061400f800600640008753004251bc058800d042e047c093901f003602340ec800f007a178c05c81b1003a0182007d4a528261c42006c00300021d4c00794ff00190086001946f00023b04010803303e2003c0c684ed09a606b2019c00300421f9c17b8ec128de006405880010ea6085c07e803300ba06b40188e7d251900ce001801b000200ac01e8105009100ae6a783ff04e9008600182f71d8251bc00087530cea19f4889843d0ca6489ca4a93c5035a17cc0bb86011a9d007e001801b00021d4c23f801f03a641e412a812929861a0c02a80d2803f0fb40008753000611fc06e921d0032006c058802b042e00cc01e80451d822b34018805100aa16d400f82531635007e02a8003003600043a9866f06c6489c0b285370042007a02ac0010ea619d433e843d244e14ca028c0010ea618bc1878f692585011608f80db0c6a01f41108d048067000c058847f0056085c000921d00361d4c0d48031023e397493092c280633b041468bab018500ae001801b00021d4c32881f12256444c00794ff03c201bc10d80d30bd6489c6ce86fb03910076000866b235500660f980028003000c03f8003003200ac00080310ae20164a37907901ee19ac34180448033000c000867d049a444c00c802b003601fc018857128de30cc068801d07da07cc02a8d328063006c6968033186d006601580010062006433a800300fe353400d857120f203dc33594c3008b07940ca4019806200ac31785b9000603942b8807f001e358461b80191a1d00ae0008003008a0144001804503e6003c01880010c8210f4015828504b61c349c785b502d219f4126801b011a021c6198d530d5e02a48b38bb4805710f4001804503e600ac00785390036159c000807f08fe021c619806704a606b40c384c3025e4f140cf816901521ec441a8d5308aa151a033c02b00060eb4022803103e611fc00d810d00ce18c40a24067800219f41268003003600ac02281f3021a10f40078539006245441d6807f08fe021c61980530e1a4e3c0b480a90f6a1eb4032821d05823c4c3b08d4080cb04340a2405385c20c4c0b0863a808b000c01583ad003614e400081f308fe0034a7f871122a2529472e8e6f05c2096c9e1814503b217ec9c18096801b02c40e5811f07420e7c0068765030e19440f88259222500ae0008003003601fc07283ed18660374694401d803601fc0728d2f18720fb406e4001800600043a680b1003603941d6801d0062098c0d481f50186310c0e98870803b00040f983ad01ca01fc058874d203e388c6fe8eb70c52003c16f8ba7008a0a741028d9d04b619c412f8007186600741d2826900ca1dfc585401d8036362c6b590051b090006015801d0a3a07c4295874d000602c40b28201075a194c33880011c4637f417082df06260994033818708fe49e2015c01d0a3a07c429580030162059410083ad0ce2096c9c78000803b15c400140019fce38d410b80010a56075a000c031005601a47f38e350e9a1d1c029801d00024184061401d84b6429400e4053842e014a00ec147015e07f47c0901b1392007408893a1038902be107823c80d3) (ReplayFast.packedGroup 6 0x539436b4051837244f201fc019047600ec002823705d20b941068211041e0034058807f007e0144009c001003201fc040801280a300143a780510cda388c1318dea80a302c40c980c70daa13cc111403f850219c433987490e9e031c7e790110dae13cc08e403b86160bdc11b8018800b001401d830b05ee0eb41d7801900ce08dc117806f0076001418583a312f20064a838187043a023413992b5056a02c400d87f50fee030c3d98ecd0f5a018c028812d1e02022401f8c4e80a3000477586471f723134028803f011101be01d82f7075a00141858979003208dc1d780672a0e061c5a8821d0d761abc117808d04e64ad400d806f0d2e18ac316812d01f901be6e48c6926b636e201dc00303e600ec03f801b000a087461982531e1e1ed43d6806f1a4a042c789406f807607cc03f8c3304a6076c002403b83e602c4002805d00de047c0348213036600ec0694069842e05d4034406f83863adc0ec406785ca0b7c11e40518002014202fc0011a720fcc69540518132313201bc2e505be08da00ece950ed21db40af80230425001600c801d000a047c0698001006e15f42bb80b1003611fc2a6803b03c604240a280c3005601dc222868b0c79007600e800300fe011400c404d8036107400c404380ba02440c3403b88fe15340d6401d809a00740018043210a0064002828d030e00ec04e9459012900ee00e80030162010c1d6803b051a030c0128023210a01fc002827725b23d748fe82fb06ca00f4092404d803a000c021908505ee00141468187088a11fc028804f010a0a940ad4043800600ec03f801d00320eb400281f12256444ca6581e1049a489c1a88277024a0a24021804d0002444c2c081f1003603e42da8625202203f469c83f3016901360008003007607c4a6580052256489c09283ad04ee0d44889807f0036007400c94590f9e025491e86c12589010e00080390b1e006c0bc83c3014a032427c923d0f7230a45c08caf0fc65164026403b800601fc619804300760064001804b800200e4139867f003635546ac8d2b0c8e2b548ef86bb076652b46ab87b90f621ed439c873301f23b8441488211a72199c1f98fb5039e0502021c00300fe30cc00c80b31aa100ee01d86bb0d5e359a01dc001210a00142bb804f0109007600c8001000a007401b800308fe03f42bb801b0176012c086403780f21554066401d92f20c34002801d045200dc01d800d072601e4021878b0eea1e1c5dc808f036601a40f88080808725e418180ad00862d0c1528bb680870eb419883a30f222d3417982ff019500ee056803b16760a945cf403b92f20c3401b8083015a00ec59c800d054a186a01dc785010a1e144bc8303061a00dc176839300f202b41d6833116962cdc14f82071632489c1a88a5516a603b40d98387245e15743fe831f172d00de01b8a07140a1e145014037806e283c3c88a0a806f1e2c3c38a08803b02340008393000a01440478979061a0c0c03c92b50036059403486570ca209cc0c89227050229540d9803b048e08b452c811321e200dc06f8e74800b0014001400b861e25e2002c001000a002c00e85770102152c0f8401d803a397431780e4803b0014021800b003a01bc0f8805f00ce2d74040804e80cf019c0b882a3166e1e3c59f405f83e209cc03f81f3003602c423f816502e2196434581030c76030c445805e80df0004005843d00de078c2bb406f800a444c13980430016007433f807f0162019c80f806f16d62c145a38b6505020a0c37281d105e2419c198801505761a443fe824116cd01be88982730cfe01fc058806f0f1e2c645cc8b4b05020744a6490670ffa005443486911dca2e6a037c001222609cc5918f6d05020cc45d7875f169a419c10180150d222eca033c26b1589017e8338148802b084c04780c2801700040058043003a001400a823900be398c2bb80b90101017e00a847f00be07ca005c043003a07cc21e801508fe017c0008315024e002c11a857680bf01bc03e8777171e017c5064043800a01fc0f9830f2a3e019c4bc8c25071e07ac0dd8023002e0094125843d01e20004033838f061e3b041d6901f04ba3da49ca81150502065c1bf401d8002001403f81f30d820074895911303e21944126858f00ca3a6411c81e1007610ac0fb854b01ea33946be81b507da010c3da94051865019632880f92949007635d8d50800b0004002809708fe019416f82e505ce07cc2bb826f0e2202fc00e805d030e05d4612806f00fe07cc00d807b00120edc02040058002019416f80971ed211fc17282e700fe07cc058809f0aee407c137870d0e221bbc0f39067236a00140ba821f032e01bc1bd8046813f0b7c058828d0726030c00b80252729025e04b83a300fe354c1a78c32813b07cc03f801b0d821abc6be8db718ce40146e3409780ca0b7c03f81f30162027c04e8096813f019416f807f03e602c400a809d842e0e841cf81751ed2061c011801700020b7c173901f04de1c3408a86cf09aa30cc0f287cd032e090a040c00100fe07cc00d8c33010e002489b800e80cb02c4033806900ca020404bc1df01b5020603380b100d20054032c00100ca15da03eca0b171a020c56c407b8f1a0abc3c08ae080df11fc0f9806f00f60b1c3b9826c80f72d643b98b5a80df01bc7aa406588fe019c03d870d0e221bbc31d8ef700ce))) (q (q (ReplayFast.packedGroup 6 0xd541b3836d000e09dc3a4808d208e00348f880130022015c2bb80a71635004e00080050cda411c1ec8003016205940fc81ed091a15dc027803100c60682006c00500160d9c003827703ba451c0138002801700040038277000a1d3c3a4808d001608c42dc8003016219dc329801f02da05dc23f8263020201a4012827118460dcc049400b8006002c0038277011a00140588013002e00342e9888b1d2607b40fb8f5d04b60464061400d801a07cc00d803304c60064129824880331b0415c83ff1751005e0038277221e004e0038277001600340f9801b016200143a7820102ca04cc32982630026379c30081d91aca1abc01582b88027001c13b8033011a00140fe855120360d6c1b9803d00b20a52006c1f301620014754829d00d2019c7af81f70401002e000800704ee001438581f10ca238d40fb80c5038e15dc1058572800f001400380190006006c03f800b001a004c0f886510e921d3c0dd8239017a005c010837106ea008c2f0823b28b2288c50f8781142d008e00082391c42006400286d701d6123424a803500c2044c2bb8ecb14a500860008017001a001c00986510472000c002874f003638d402982870c46089a00bc001000e003400986510472000c002874f00360dac0ce8053050e18940554013801a001c001800b00fe0014140827300260db401f8a3314721bb43bc8a3480270004139800501f609fc019400d8006001400689850102001c001800b001a1a3c0028985003207c4279854b01ca005c0c982d506ea05ec31a82790025005e0018007001a00144c281f10a96039405680430099004e50d8a1f0f2e1e4450b951f1441003600080170016000c03f801b000e006407d8005004207c400a802300ea01dc014912905be00341ba8013032d00a60008651047e1d3c0f8801b00c210ac2798b7b0aae07a42c085e1223a067411d803a8043000400b800b000601fc00d8007003200147588c99005200845a88037225201540bd847f03c61a2c31b405580020d840d381968043000c002800b0042020402b40298032000c00d807f04e6052200bc001000a005c17a8003008a04fc38e87550df200a464c800b000e006407d802100aa060c032823705be0204894406580ee0ba417280ff010206da02ac00502f6044c70782cd00ee030a014c00506da0e5470e81128043090c1ba827300d9005e005800300fe006c003801901f600140f88651047e005402e8023002e01d403b802106820dd413d831100aa01b2010c00d04a24f22006c2eb046e0e54121400b8006006c0038005001a07c41288001000e003400580050ce61d3c328835f06e2000c16a807f00360064031806503760914056806b17022964014823b28b24b1436083ff004211fc55d406b800205a403f8005247a044c1668ecb04c618fc51b8ce480cb00040f8816901f6001400a89850d2210ac5bd8a5926f23f3a031c00102d201fc01180170176057c378400d8016000c03f82808017000c03f80550006001c005806b00c600cc0068e350ca2019474c8238801b0004006800680c70004035800b000601fc00d8007000a1c743aa81f11c6a018c00983230f9e2614313806d80da01bc58281bf15d901be157817e80db2a5454382a71519018e0008e3503e2001438e8019085613cc614823b00c501ae0058169000601fc00380050d961bdc37c86ed06ee01b4019806b1d2900ce0198b0b16521e4c592406d800205a407d8a5900de026a005c00102d2000c03f8007000a0d9c0058a5900da00fc37b8113061a009c037c023002e045a036c001000601fc0058a59000a0d9c0b48007003207c471a86510e92092c70e83af02260c2c2468c2900c7516439e8ce4807f0004006c0fb02420012005c003000a0d540b4801b000e08b40098045001a1bb40058162801b000400280070006006c1aa8169045a004c07d800d0241004e71a8029050e0c8a006c0010006006c0028eb106aa05a4116805702960bdc1b3801906621b6437b800d03560bb4185830d00262ca458f8af7153608a49d34013802600fc4f68afb02e62c5201fc2bd0ffa1ffc40788990e3627a45458afd04521562009ca8915de2bd411488110e350036002835502d208b402b814b06ce000c0038019066248f4039802301fe07ac01395071c3a0bb4009803f13ce2a2457980ef001900fe01f89ed151e03b4006403f857a1ff4401880f0f461c6c53c913313d1004e58b8af7153603cc006c221195d001e00c800300020034003857701c9001e0098007001a013c13c847f000a2b144258acb208e1de4563402180420012013c0b1007d007e204801f174d0036013800c808b00042ee8004807f25e461280c2804f01fc02240078002004c0028ea90e3a0a7408083d902ea50bc02e8023002e003403f80270daa1b343aa865302ca078c01d8193000e3b7c04e80550ab500ee000801b06e20dd41218a5904a2045a013c0051d52003403f871d004e0a043a7867103f21b5a013c005053a0b94754817500ba17cc16f800d0e3a50bc01383d9002602043a78b7b040200ec04e945915422a541508aac80774aac0024013800a004c754829d02ea0b9416f823700d9004e00c800d007e0c4c10e8019047600ec0098263000a1d243a780e5003e018c03f8c330d5e0362031cdc300fe30cc00c952d01a9007e000801f035a) (ReplayFast.packedGroup 4 0xc00085f5000a001c3ad80e3016207cc11483ad02ba1b0475287590dda003c006826316ca2ab40178de71cda0cd40f8805d0029003e0008007000a02c40ae8fd51d3607cc1448039003602843989561074a0ffc0048d910092347481d84db10b2002c681400d8002001400380b102ba1d643768ea50d820eb40388b54801700040b48c2114be016c7b040078002001400580130256000c0f9801b001a001c36086bb0d5e003c6b18d6704c603e40968324800f0044126800b000607cc0468c331e1e1edc723801b010e02040028731002e001c79581311abd005e00080050e62099c6ac40078002002c0038003003602340f980871866001400987550dee1cc41e181792566099c660400f80020044005800303e6023461980050e62006c043800f0102004c0958375049a00347548871003a012c67483c303323922009c0030162057400240118002002c0038005002e1be43aa82730e3a00440b68012802f000c00582730102000c058800502ba00040038011228e002c002812b00261da410991288027003401940118006000400580050dea1d5438f872102c90036000800b008a001417a800706ce0dac00180b1001a05ac8a381fd2a0e030a006c001000602c4002836b06ce002c02282f5000e25e4185816b03f9002e000800b000a)) (q (ReplayFast.packedGroup 3 0x40048dd5000200240028007000602c40ae87590dda3a941d680e3001a003c0098ea904c605da009c00100060014003875b001202c40ae8ea5051207cc01c801b03e238d40f0824d0baa02943d888291a72017c796400d800200346ab400f80020024002800700060eb407c8ea9068a356a004c00303e60a24050800f0002006c0048d2a801f000c00786af000200443dc881703e60014003875b00360a2405080090082345c215948502f9004614481f30036028478792b11751003e144800303e6003c2c6921a801f00040028007000602c40ae87590dda3a6c1d6800d0512028406b8b4716d203a402882be801b) (q (ReplayFast.packedGroup 1 0x1f8c14481f3000a001c058815d1faa3a6c01c801b01421cc426d856b0c0e3cac1298e4b0a22345c65881690016044c6818135044200b41e0808a801b) (ReplayFast.packedGroup 0 0xe011c0048d4d0002000c00680110f6e391c3da87ad0f72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29193 : (runProg 6 (evenMask 217) (s29193,get4 s29193 0) p29193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h72 h80 h85 h102 h108 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u89 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u59 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u123 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u64 := (R (R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,Z5020,Z933,Z933⟩,⟨Z1837,Z6842,Z1837,Z1837⟩,Z2653⟩,⟨⟨Z141,Z3821,Z141,Z141⟩,⟨(R (R Z1144 u85 85) u88 88),Z5278,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z7078 u16 16) u80 80),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,Z2811⟩,⟨⟨Z495,Z4244,Z495,Z495⟩,⟨(R u27 Z1404 27),Z5454,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2330,Z7386,Z2330,Z2330⟩,Z2998⟩,⟨⟨Z702,Z4546,Z702,Z702⟩,⟨Z1552,Z5776,Z1552,Z1552⟩,⟨(R u121 Z2516 121),(R (R Z7550 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1001 24),Z5085,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1870 u108 108),(R (R Z6917 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2673⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u24 Z1203 24),(R Z5336 u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2135,Z7165,Z2135,Z2135⟩,(R u64 Z2861 64)⟩,⟨⟨(R u91 Z541 91),Z4324,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,(R Z5503 u120 120),Z1476,Z1476⟩,⟨Z2361,(R (R Z7440 u16 16) u80 80),Z2361,Z2361⟩,(R u121 Z3137 121)⟩,⟨⟨Z739,(R Z4636 u120 120),Z739,Z739⟩,⟨(R u91 Z1598 91),(R Z5849 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2563,Z7735,Z2563,Z2563⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1044 21),Z5120,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1903 101),(R (R Z6952 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2700⟩,⟨⟨(R u72 Z335 72),Z4124,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1332 u25 25),Z5381,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R Z2169 u108 108),(R (R Z7199 u16 16) u80 80),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u64 (R u24 Z2877 24) 64)⟩,⟨⟨Z605,Z4412,Z605,Z605⟩,⟨Z1510,(R Z5583 u120 120),Z1510,Z1510⟩,⟨Z2398,(R (R Z7459 u16 16) u80 80),Z2398,Z2398⟩,Z3175⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4704,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1726,(R (R Z6733 u16 16) u80 80),Z1726,Z1726⟩,⟨Z2584,(R (R Z7779 u44 44) u108 108),Z2584,Z2584⟩,Z3385⟩⟩,⟨⟨⟨Z87,Z3775,Z87,Z87⟩,⟨(R u21 Z1105 21),(R Z5174 u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1988 101),(R (R Z7020 u44 44) u108 108),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2766⟩,⟨⟨(R u65 Z443 65),Z4164,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1380 91),Z5417,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z7283,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z666,Z4488,Z666,Z666⟩,⟨Z1536,Z5736,Z1536,Z1536⟩,⟨Z2430,(R (R Z7481 u16 16) u80 80),Z2430,Z2430⟩,(R u64 Z3219 64)⟩,⟨⟨Z913,Z4937,Z913,Z913⟩,⟨Z1811,(R (R Z6787 u16 16) u80 80),Z1811,Z1811⟩,⟨Z2621,(R (R Z7830 u44 44) u108 108),Z2621,Z2621⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),(R Z5051 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1850,(R (R Z6864 u44 44) u108 108),Z1850,Z1850⟩,Z2657⟩,⟨⟨(R Z164 u8 8),Z3830,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5314,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u57 Z2076 57),Z7118,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2831⟩,⟨⟨Z500,Z4268,Z500,Z500⟩,⟨(R u91 Z1424 91),Z5462,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,(R (R Z7403 u16 16) u80 80),Z2341,Z2341⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z706,Z4568,Z706,Z706⟩,⟨(R u27 Z1565 27),Z5782,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),Z7693,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1008 24),Z5090,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1882 37),Z6926,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2681⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3881,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u24 Z1212 24),Z5363,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2148,Z7179,Z2148,Z2148⟩,Z2865⟩,⟨⟨(R u91 Z550 91),Z4344,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5507,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2368,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z2368,Z2368⟩,(R u121 Z3144 121)⟩,⟨⟨Z764,(R Z4660 u120 120),Z764,Z764⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5853 u120 120),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2568,(R (R Z7750 u44 44) u108 108),Z2568,Z2568⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5136,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z6990,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u37 Z2712 37)⟩,⟨⟨(R u72 Z386 72),Z4132,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1350,Z5401,Z1350,Z1350⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7208 u44 44) u108 108),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4428,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1517,Z5616,Z1517,Z1517⟩,⟨Z2409,(R (R Z7464 u16 16) u80 80),Z2409,Z2409⟩,Z3193⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z4714 u120 120),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1737 u38 38),Z6744,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2588,Z7794,Z2588,Z2588⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1109 24),(R Z5179 u120 120),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1998 101),Z7034,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2777 u38 38)⟩,⟨⟨Z459,Z4178,Z459,Z459⟩,⟨(R u91 Z1390 91),Z5422,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2299,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z2299,Z2299⟩,(R u57 Z2955 57)⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨Z1540,(R Z5747 u120 120),Z1540,Z1540⟩,⟨Z2437,Z7512,Z2437,Z2437⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z920,Z4954,Z920,Z920⟩,⟨Z1815,Z6795,Z1815,Z1815⟩,Z2630,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z971 91),Z5073,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1857,Z6870,Z1857,Z1857⟩,Z2661⟩,⟨⟨(R u72 Z184 72),Z3840,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 Z1164 21),Z5320,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2102 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2850⟩,⟨⟨Z507,Z4288,Z507,Z507⟩,⟨(R u91 Z1428 91),Z5471,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2350 u38 38),(R (R Z7407 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z716,Z4584,Z716,Z716⟩,⟨(R u91 Z1584 91),Z5786,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2547,(R (R Z7713 u44 44) u108 108),Z2547,Z2547⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,Z5096,Z1029,Z1029⟩,⟨(R u101 Z1894 101),(R (R Z6938 u16 16) u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2688⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5372,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2161,(R (R Z7191 u16 16) u80 80),Z2161,Z2161⟩,(R u24 Z2869 24)⟩,⟨⟨(R u91 Z558 91),Z4364,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,(R Z5538 u120 120),Z1500,Z1500⟩,⟨(R Z2377 u102 102),(R (R Z7450 u16 16) u80 80),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3158⟩,⟨⟨Z770,Z4670,Z770,Z770⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5863 u120 120),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2574,Z7756,Z2574,Z2574⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z5145,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u37 Z1970 37),(R (R Z7002 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u101 Z2729 101)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4142,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R Z1355 u89 89),Z5405,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7250 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z640 u5 5),Z4444,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1528,Z5671,Z1528,Z1528⟩,⟨Z2416,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z2416,Z2416⟩,Z3203⟩,⟨⟨Z898,Z4722,Z898,Z898⟩,⟨(R Z1761 u102 102),Z6773,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2592,(R (R Z7800 u44 44) u108 108),Z2592,Z2592⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R Z5189 u120 120),Z1114,Z1114⟩,⟨(R Z2032 u38 38),Z7049,(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z2788⟩,⟨⟨Z475,Z4186,Z475,Z475⟩,⟨(R u27 Z1396 27),Z5432,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R (R Z7313 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z679,Z4526,Z679,Z679⟩,⟨Z1544,Z5751,Z1544,Z1544⟩,⟨Z2463,Z7525,Z2463,Z2463⟩,(R u64 Z3265 64)⟩,⟨⟨Z924,(R Z4962 u120 120),Z924,Z924⟩,⟨Z1821,Z6801,Z1821,Z1821⟩,(R Z2644 u123 123),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),Z5078,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1866 u108 108),Z6906,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2665⟩,⟨⟨Z191,Z3859,Z191,Z191⟩,⟨(R (R Z1196 u85 85) u88 88),Z5325,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2117,Z7135,Z2117,Z2117⟩,(R Z2855 u120 120)⟩,⟨⟨Z511,Z4304,Z511,Z511⟩,⟨Z1447,(R Z5490 u120 120),Z1447,Z1447⟩,⟨(R Z2355 u38 38),(R (R Z7435 u16 16) u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z720 u80 80),Z4612,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1591 91),(R Z5839 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2558,Z7719,Z2558,Z2558⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),Z5101,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1898 101),(R (R Z6942 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2695 u120 120)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4108 u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1324,Z5377,Z1324,Z1324⟩,⟨(R Z2165 u108 108),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u64 Z2873 64)⟩,⟨⟨(R Z586 u16 16),Z4388,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1504,Z5569,Z1504,Z1504⟩,⟨Z2382,(R (R Z7455 u16 16) u80 80),Z2382,Z2382⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z774 u80 80),Z4688,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5870 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2580,Z7766,Z2580,Z2580⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1101 21),Z5151,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1974 37),(R (R Z7016 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1364 27),(R Z5413 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2276,Z7259,Z2276,Z2276⟩,Z2946⟩,⟨⟨Z647,Z4464,Z647,Z647⟩,⟨Z1532,Z5715,Z1532,Z1532⟩,⟨Z2421,(R (R Z7476 u16 16) u80 80),Z2421,Z2421⟩,(R Z3207 u128 128)⟩,⟨⟨Z907,Z4732,Z907,Z907⟩,⟨Z1773,(R (R Z6782 u16 16) u80 80),Z1773,Z1773⟩,⟨Z2600,(R (R Z7820 u44 44) u108 108),Z2600,Z2600⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5210,Z1140,Z1140⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7073 u16 16) u80 80),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R Z2803 u102 102) u120 120)⟩,⟨⟨Z486,Z4204,Z486,Z486⟩,⟨(R u27 Z1400 27),Z5443,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),(R (R Z7363 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z689,(R Z4538 u120 120),Z689,Z689⟩,⟨Z1548,Z5760,Z1548,Z1548⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7539 u44 44) u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,(R u64 Z3269 64)⟩,⟨⟨Z929,Z5003,Z929,Z929⟩,⟨Z1828,Z6835,Z1828,Z1828⟩,Z2649,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,(R Z5038 u120 120),Z934,Z934⟩,⟨Z1845,(R (R Z6849 u44 44) u108 108),Z1845,Z1845⟩,Z2654⟩,⟨⟨Z161,Z3823,Z161,Z161⟩,⟨(R (R Z1145 u85 85) u88 88),Z5285,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2064,(R (R Z7079 u16 16) u80 80),Z2064,Z2064⟩,Z2813⟩,⟨⟨Z496,Z4248,Z496,Z496⟩,⟨(R u91 Z1421 91),Z5457,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2332,(R (R Z7400 u16 16) u80 80),Z2332,Z2332⟩,Z3052⟩,⟨⟨Z703,Z4548,Z703,Z703⟩,⟨(R u27 Z1554 27),Z5778,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),Z7688,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1002 24),Z5087,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1878 37),Z6921,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2675⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3868,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1206 24),Z5345,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2137,(R (R Z7173 u16 16) u80 80),Z2137,Z2137⟩,Z2862⟩,⟨⟨(R u91 Z544 91),Z4326,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1477,(R Z5504 u120 120),Z1477,Z1477⟩,⟨Z2362,(R (R Z7442 u16 16) u80 80),Z2362,Z2362⟩,(R u121 Z3138 121)⟩,⟨⟨Z742,Z4644,Z742,Z742⟩,⟨Z1606,Z5850,Z1606,Z1606⟩,⟨Z2564,Z7738,Z2564,Z2564⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5123 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6982,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u37 Z2703 37)⟩,⟨⟨Z352,Z4127,Z352,Z352⟩,⟨Z1344,(R Z5386 u120 120),Z1344,Z1344⟩,⟨Z2170,(R (R Z7200 u16 16) u80 80),Z2170,Z2170⟩,(R u24 Z2878 24)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4416,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1511,Z5584,Z1511,Z1511⟩,⟨Z2403,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z2403,Z2403⟩,Z3178⟩,⟨⟨(R u65 Z859 65),Z4708,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1733 u38 38),Z6734,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2585,(R (R Z7780 u44 44) u108 108),Z2585,Z2585⟩,Z3388⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨(R u24 Z1106 24),Z5175,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1995 101),Z7025,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2771⟩,⟨⟨(R u65 Z447 65),Z4168,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1381 91),Z5419,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2287 37),(R (R Z7296 u16 16) u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z668,(R Z4500 u120 120),Z668,Z668⟩,⟨Z1537,Z5737,Z1537,Z1537⟩,⟨Z2432,(R (R Z7483 u16 16) u80 80),Z2432,Z2432⟩,Z3251⟩,⟨⟨Z914,Z4945,Z914,Z914⟩,⟨Z1812,(R (R Z6788 u16 16) u80 80),Z1812,Z1812⟩,⟨Z2623,Z7835,Z2623,Z2623⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3578,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),(R Z5052 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1851,(R (R Z6865 u44 44) u108 108),Z1851,Z1851⟩,Z2658⟩,⟨⟨(R Z166 u8 8),Z3833,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5315,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u121 Z2093 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2843⟩,⟨⟨Z501,Z4272,Z501,Z501⟩,⟨(R u91 Z1425 91),Z5463,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z2342,Z2342⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z707,Z4572,Z707,Z707⟩,⟨(R u27 Z1566 27),(R Z5783 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2532 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1013,Z5091,Z1013,Z1013⟩,⟨(R u37 Z1883 37),(R (R Z6932 u16 16) u80 80),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2682⟩,⟨⟨(R u72 Z285 72),Z4050,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u24 Z1214 24),Z5366,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2150,(R (R Z7181 u44 44) u108 108),Z2150,Z2150⟩,(R u24 Z2866 24)⟩,⟨⟨(R u91 Z554 91),(R Z4356 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1496 u89 89),Z5508,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2371,(R (R Z7447 u16 16) u80 80),Z2371,Z2371⟩,(R u121 Z3149 121)⟩,⟨⟨Z765,Z4662,Z765,Z765⟩,⟨(R (R Z1655 u80 80) u128 128),Z5854,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2570,(R (R Z7751 u44 44) u108 108),Z2570,Z2570⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5139,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1961 37),(R (R Z6994 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u37 Z2714 37)⟩,⟨⟨(R u72 Z392 72),Z4134,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1351,Z5402,Z1351,Z1351⟩,⟨Z2207,Z7238,Z2207,Z2207⟩,(R u121 Z2931 121)⟩,⟨⟨Z618,Z4432,Z618,Z618⟩,⟨Z1519,(R Z5634 u120 120),Z1519,Z1519⟩,⟨Z2411,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),Z2411,Z2411⟩,Z3194⟩,⟨⟨Z883,(R Z4716 u120 120),Z883,Z883⟩,⟨Z1752,(R (R Z6757 u44 44) u108 108),Z1752,Z1752⟩,⟨Z2589,(R (R Z7797 u44 44) u108 108),Z2589,Z2589⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3786,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1110 24),Z5180,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1999 101),(R (R Z7038 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z2779 u38 38)⟩,⟨⟨Z462,Z4180,Z462,Z462⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5424,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2304 101),(R (R Z7301 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z676,Z4516,Z676,Z676⟩,⟨Z1541,(R Z5748 u120 120),Z1541,Z1541⟩,⟨(R u64 Z2438 64),(R (R Z7515 u44 44) u108 108),(R u64 Z2438 64),(R u64 Z2438 64)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z921,Z4955,Z921,Z921⟩,⟨Z1817,Z6796,Z1817,Z1817⟩,Z2632,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z973 91),Z5074,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1860,(R (R Z6886 u16 16) u80 80),Z1860,Z1860⟩,Z2662⟩,⟨⟨(R u72 Z185 72),Z3841,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1193,Z5321,Z1193,Z1193⟩,⟨(R u121 Z2106 121),Z7131,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2852⟩,⟨⟨Z508,Z4292,Z508,Z508⟩,⟨(R u91 Z1429 91),Z5472,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2351 u38 38),(R (R Z7408 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z717,Z4588,Z717,Z717⟩,⟨(R u91 Z1585 91),Z5787,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2553,(R (R Z7714 u44 44) u108 108),Z2553,Z2553⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1030,(R Z5098 u120 120),Z1030,Z1030⟩,⟨(R u101 Z1895 101),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2689⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4080,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5373,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2162,(R (R Z7192 u16 16) u80 80),Z2162,Z2162⟩,(R u64 Z2870 64)⟩,⟨⟨Z560,Z4368,Z560,Z560⟩,⟨Z1501,(R Z5547 u120 120),Z1501,Z1501⟩,⟨(R Z2379 u102 102),(R (R Z7451 u16 16) u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u64 Z3160 64)⟩,⟨⟨(R Z771 u80 80),Z4672,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5864 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2577,Z7759,Z2577,Z2577⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3743,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z5147,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u37 Z1971 37),Z7003,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u101 Z2732 101)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4144,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R Z1356 u89 89),(R Z5408 u120 120),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7251,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z643 u5 5),Z4448,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1529,(R Z5689 u120 120),Z1529,Z1529⟩,⟨Z2417,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z2417,Z2417⟩,Z3204⟩,⟨⟨Z901,Z4724,Z901,Z901⟩,⟨Z1762,Z6774,Z1762,Z1762⟩,⟨Z2593,(R (R Z7801 u44 44) u108 108),Z2593,Z2593⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,Z5190,Z1115,Z1115⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7068 u16 16) u80 80),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z2797⟩,⟨⟨Z478,Z4188,Z478,Z478⟩,⟨(R u27 Z1397 27),Z5434,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z7343,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z680,Z4528,Z680,Z680⟩,⟨Z1545,Z5752,Z1545,Z1545⟩,⟨(R (R Z2482 u108 108) u128 128),Z7528,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u64 Z3266 64)⟩,⟨⟨Z925,Z4964,Z925,Z925⟩,⟨Z1822,Z6829,Z1822,Z1822⟩,(R Z2646 u123 123),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z5081,Z985,Z985⟩,⟨Z1867,Z6907,Z1867,Z1867⟩,Z2666⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3860,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5326,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2122,(R (R Z7145 u44 44) u108 108),Z2122,Z2122⟩,(R Z2856 u120 120)⟩,⟨⟨(R u27 Z518 27),Z4308,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1455 21),Z5491,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2356,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z2356,Z2356⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z721 u80 80),Z4614,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1592 91),(R Z5843 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,Z7728,Z2560,Z2560⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),Z5104,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1899 101),(R (R Z6943 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2696 u120 120)⟩,⟨⟨(R u72 Z331 72),Z4112,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1329 u25 25),(R Z5378 u120 120),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2166 u108 108),(R (R Z7196 u16 16) u80 80),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u64 (R u24 Z2874 24) 64)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4400,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1505,Z5570,Z1505,Z1505⟩,⟨Z2385,(R (R Z7456 u16 16) u80 80),Z2385,Z2385⟩,(R u64 Z3172 64)⟩,⟨⟨(R Z775 u80 80),Z4692,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5871 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2581,(R (R Z7769 u44 44) u108 108),Z2581,Z2581⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1102 21),Z5154,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1985 101),(R (R Z7017 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R Z2748 u85 85)⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1374 27),(R Z5414 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2278 37),Z7263,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z648,Z4468,Z648,Z648⟩,⟨Z1533,Z5716,Z1533,Z1533⟩,⟨Z2424,(R (R Z7477 u16 16) u80 80),Z2424,Z2424⟩,(R Z3208 u128 128)⟩,⟨⟨Z908,Z4906,Z908,Z908⟩,⟨Z1787,(R (R Z6783 u16 16) u80 80),Z1787,Z1787⟩,⟨Z2606,(R (R Z7821 u44 44) u108 108),Z2606,Z2606⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z5215,Z1141,Z1141⟩,⟨(R u72 Z2044 72),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R Z2804 u102 102)⟩,⟨⟨Z489,Z4206,Z489,Z489⟩,⟨(R u27 Z1401 27),Z5445,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R (R Z7378 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z690,(R Z4540 u120 120),Z690,Z690⟩,⟨Z1549,Z5772,Z1549,Z1549⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z7547 u44 44) u108 108),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,(R u64 Z3270 64)⟩,⟨⟨Z930,(R Z5008 u120 120),Z930,Z930⟩,⟨Z1830,Z6837,Z1830,Z1830⟩,Z2650,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z5039,Z935,Z935⟩,⟨Z1847,(R (R Z6856 u44 44) u108 108),Z1847,Z1847⟩,Z2655⟩,⟨⟨(R Z162 u8 8),Z3824,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1148,(R Z5294 u120 120),Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R (R Z7080 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2829⟩,⟨⟨Z497,Z4260,Z497,Z497⟩,⟨(R u91 Z1422 91),(R Z5460 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2335,(R (R Z7401 u16 16) u80 80),Z2335,Z2335⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z704,Z4550,Z704,Z704⟩,⟨(R u27 Z1559 27),(R Z5779 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z5088,Z1005,Z1005⟩,⟨(R u37 Z1879 37),Z6922,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2676⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3875,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1208 24),(R Z5348 u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2138 u44 44),Z7177,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u24 Z2863 24)⟩,⟨⟨(R u91 Z546 91),Z4328,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,(R Z5505 u120 120),Z1483,Z1483⟩,⟨Z2365,(R (R Z7444 u16 16) u80 80),Z2365,Z2365⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z747 u16 16),Z4652,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u64 (R u24 Z1621 24) 64),Z5851,(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨Z2565,(R (R Z7741 u44 44) u108 108),Z2565,Z2565⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5131,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1958,(R (R Z6985 u44 44) u108 108),Z1958,Z1958⟩,(R u37 Z2708 37)⟩,⟨⟨(R u72 Z380 72),Z4128,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1347,(R Z5399 u120 120),Z1347,Z1347⟩,⟨Z2181,Z7205,Z2181,Z2181⟩,(R u64 (R u24 Z2879 24) 64)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4420,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1512,Z5599,Z1512,Z1512⟩,⟨Z2404,(R (R Z7462 u16 16) u80 80),Z2404,Z2404⟩,Z3183⟩,⟨⟨(R u65 Z866 65),(R Z4710 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1734 u38 38),Z6737,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2586,Z7789,Z2586,Z2586⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3780,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z5176,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1996 101),Z7029,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2774 u38 38)⟩,⟨⟨(R u65 Z450 65),(R Z4174 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z5420,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R (R Z7297 u16 16) u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z669,Z4504,Z669,Z669⟩,⟨Z1538,(R Z5739 u120 120),Z1538,Z1538⟩,⟨Z2434,(R (R Z7484 u16 16) u80 80),Z2434,Z2434⟩,Z3252⟩,⟨⟨Z916,(R Z4948 u120 120),Z916,Z916⟩,⟨Z1813,(R (R Z6789 u16 16) u80 80),Z1813,Z1813⟩,Z2626,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),(R Z5053 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1854,(R (R Z6866 u44 44) u108 108),Z1854,Z1854⟩,Z2659⟩,⟨⟨(R Z167 u8 8),Z3835,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1156 24),Z5316,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u121 Z2096 121),Z7122,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2845⟩,⟨⟨Z504,Z4276,Z504,Z504⟩,⟨(R u91 Z1426 91),Z5466,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,(R (R Z7405 u16 16) u80 80),Z2345,Z2345⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨Z714,(R Z4576 u120 120),Z714,Z714⟩,⟨(R u27 Z1570 27),(R Z5784 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,Z7703,Z2537,Z2537⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z5092,Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R (R Z6935 u16 16) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2683⟩,⟨⟨(R u72 Z287 72),Z4052,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u24 Z1216 24),(R Z5369 u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2152,Z7182,Z2152,Z2152⟩,(R u64 Z2867 64)⟩,⟨⟨(R u91 Z555 91),Z4358,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5532,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2374,(R (R Z7448 u16 16) u80 80),Z2374,Z2374⟩,(R u121 Z3150 121)⟩,⟨⟨Z766,Z4664,Z766,Z766⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5857 u120 120),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2571,(R (R Z7752 u44 44) u108 108),Z2571,Z2571⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z5141,Z1095,Z1095⟩,⟨(R u37 Z1962 37),Z6995,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4138,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1352,Z5403,Z1352,Z1352⟩,⟨Z2211,Z7239,Z2211,Z2211⟩,(R u121 Z2932 121)⟩,⟨⟨Z621,Z4434,Z621,Z621⟩,⟨Z1524,(R Z5648 u120 120),Z1524,Z1524⟩,⟨Z2414,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z2414,Z2414⟩,Z3201⟩,⟨⟨Z894,(R Z4718 u120 120),Z894,Z894⟩,⟨(R Z1759 u102 102),Z6765,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2590,(R (R Z7798 u44 44) u108 108),Z2590,Z2590⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),(R Z5187 u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z2000 101),(R (R Z7046 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2784⟩,⟨⟨Z471,Z4182,Z471,Z471⟩,⟨Z1394,(R Z5427 u120 120),Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R (R Z7303 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z677,Z4520,Z677,Z677⟩,⟨Z1542,(R Z5749 u120 120),Z1542,Z1542⟩,⟨(R u64 Z2443 64),Z7522,(R u64 Z2443 64),(R u64 Z2443 64)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z922,Z4957,Z922,Z922⟩,⟨Z1818,(R (R Z6799 u44 44) u108 108),Z1818,Z1818⟩,Z2639,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3596,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z977 91),Z5075,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1863,Z6901,Z1863,Z1863⟩,Z2663⟩,⟨⟨(R u72 Z186 72),Z3854,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1194,(R Z5323 u120 120),Z1194,Z1194⟩,⟨(R u121 Z2109 121),Z7132,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2853 u120 120)⟩,⟨⟨Z509,(R Z4299 u120 120),Z509,Z509⟩,⟨(R u91 Z1430 91),Z5475,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2353 u38 38),(R (R Z7409 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨(R Z718 u80 80),Z4596,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1586 91),Z5788,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2554,(R (R Z7715 u44 44) u108 108),Z2554,Z2554⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z5099,Z1031,Z1031⟩,⟨(R u101 Z1896 101),(R (R Z6940 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2693⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4088,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5375,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2163,(R (R Z7193 u16 16) u80 80),Z2163,Z2163⟩,Z2871⟩,⟨⟨Z565,Z4380,Z565,Z565⟩,⟨Z1502,Z5550,Z1502,Z1502⟩,⟨(R Z2380 u102 102),(R (R Z7453 u16 16) u80 80),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3166⟩,⟨⟨(R Z772 u80 80),(R Z4680 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5865 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2578,Z7763,Z2578,Z2578⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5148,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u37 Z1972 37),Z7007,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u101 Z2734 101)⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,⟨(R Z1357 u89 89),Z5409,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7253,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z644 u5 5),(R Z4456 u120 120),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1530,(R Z5713 u120 120),Z1530,Z1530⟩,⟨Z2418,(R (R Z7474 u16 16) u80 80),Z2418,Z2418⟩,(R Z3205 u128 128)⟩,⟨⟨Z904,Z4726,Z904,Z904⟩,⟨(R Z1763 u102 102),Z6775,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2594,(R (R Z7818 u44 44) u108 108),Z2594,Z2594⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z5191,Z1138,Z1138⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7071 u16 16) u80 80),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨Z480,Z4194,Z480,Z480⟩,⟨(R u27 Z1398 27),Z5440,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z7347,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z681,Z4532,Z681,Z681⟩,⟨Z1546,Z5754,Z1546,Z1546⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7532 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R u64 Z3267 64)⟩,⟨⟨Z926,Z4965,Z926,Z926⟩,⟨Z1824,(R (R Z6832 u44 44) u108 108),Z1824,Z1824⟩,Z2647,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5082,Z989,Z989⟩,⟨(R Z1868 u108 108),(R (R Z6910 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2667⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3861,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5330,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2126,(R (R Z7156 u44 44) u108 108),Z2126,Z2126⟩,(R Z2857 u120 120)⟩,⟨⟨(R u27 Z522 27),Z4312,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1456 21),Z5493,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2358,(R (R Z7438 u16 16) u80 80),Z2358,Z2358⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z723 u80 80),Z4616,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1596 91),(R Z5847 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2561,Z7730,Z2561,Z2561⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u88 88),(R Z5111 u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1901 101),(R (R Z6944 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2698 u120 120)⟩,⟨⟨(R u72 Z332 72),Z4116,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1330 u25 25),Z5379,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2167 u108 108),(R (R Z7197 u16 16) u80 80),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u24 Z2875 24)⟩,⟨⟨(R Z589 u44 44),Z4404,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1506,Z5571,Z1506,Z1506⟩,⟨Z2389,(R (R Z7457 u16 16) u80 80),Z2389,Z2389⟩,(R u64 Z3173 64)⟩,⟨⟨Z830,(R Z4696 u120 120),Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5872,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2582,(R (R Z7777 u44 44) u108 108),Z2582,Z2582⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1103 21),Z5155,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1986 101),(R (R Z7018 u44 44) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2753⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5415,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2281 37),(R (R Z7272 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z660,Z4472,Z660,Z660⟩,⟨Z1534,(R Z5734 u120 120),Z1534,Z1534⟩,⟨Z2427,(R (R Z7479 u16 16) u80 80),Z2427,Z2427⟩,(R Z3210 u128 128)⟩,⟨⟨Z910,Z4910,Z910,Z910⟩,⟨Z1788,(R (R Z6784 u16 16) u80 80),Z1788,Z1788⟩,⟨(R Z2616 u59 59),(R (R Z7827 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5240,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u72 Z2046 72),(R (R Z7076 u16 16) u80 80),(R u72 Z2046 72),(R u72 Z2046 72)⟩,(R (R Z2805 u102 102) u120 120)⟩,⟨⟨Z491,Z4220,Z491,Z491⟩,⟨(R u27 Z1402 27),Z5451,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,(R (R Z7379 u44 44) u108 108),Z2325,Z2325⟩,(R u121 Z2981 121)⟩,⟨⟨Z691,Z4542,Z691,Z691⟩,⟨Z1550,Z5774,Z1550,Z1550⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z7548 u44 44) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,(R u64 Z3271 64)⟩,⟨⟨Z931,Z5010,Z931,Z931⟩,⟨Z1831,Z6839,Z1831,Z1831⟩,Z2651,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z941 27),Z5040,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1848,(R (R Z6863 u44 44) u108 108),Z1848,Z1848⟩,Z2656⟩,⟨⟨(R Z163 u8 8),Z3825,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5313,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u57 Z2070 57),(R (R Z7088 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2830⟩,⟨⟨Z498,Z4264,Z498,Z498⟩,⟨(R u91 Z1423 91),Z5461,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2339,(R (R Z7402 u16 16) u80 80),Z2339,Z2339⟩,Z3093⟩,⟨⟨Z705,Z4552,Z705,Z705⟩,⟨(R u27 Z1564 27),Z5780,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2525 121),Z7691,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1006 24),Z5089,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1880 37),(R (R Z6925 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2677⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3879,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1210 24),Z5352,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2140 u44 44),Z7178,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u64 Z2864 64)⟩,⟨⟨(R u91 Z548 91),Z4342,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5506,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2367,(R (R Z7445 u16 16) u80 80),Z2367,Z2367⟩,(R u121 Z3143 121)⟩,⟨⟨Z761,(R Z4658 u120 120),Z761,Z761⟩,⟨(R (R Z1653 u80 80) u88 88),Z5852,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2567,(R (R Z7749 u44 44) u108 108),Z2567,Z2567⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5134 u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),Z6986,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u72 Z383 72),Z4130,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1349,Z5400,Z1349,Z1349⟩,⟨(R (R Z2193 u44 44) u59 59),Z7206,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4424,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1513,(R Z5604 u120 120),Z1513,Z1513⟩,⟨Z2407,(R (R Z7463 u16 16) u80 80),Z2407,Z2407⟩,Z3192⟩,⟨⟨(R u65 Z872 65),(R Z4712 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1735 u38 38),Z6742,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2587,Z7792,Z2587,Z2587⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1108 24),Z5177,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1997 101),Z7032,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z2776 u38 38)⟩,⟨⟨(R Z455 u89 89),(R Z4176 u120 120),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1388 91),Z5421,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R (R Z7299 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z670,Z4508,Z670,Z670⟩,⟨Z1539,(R Z5743 u120 120),Z1539,Z1539⟩,⟨Z2435,(R (R Z7486 u16 16) u80 80),Z2435,Z2435⟩,Z3257⟩,⟨⟨Z918,Z4953,Z918,Z918⟩,⟨Z1814,(R (R Z6790 u16 16) u80 80),Z1814,Z1814⟩,Z2627,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z5054,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1856,Z6869,Z1856,Z1856⟩,Z2660⟩,⟨⟨(R u72 Z172 72),Z3839,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1158 24),Z5318,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2100 121),Z7124,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2847⟩,⟨⟨Z506,Z4280,Z506,Z506⟩,⟨(R u91 Z1427 91),(R Z5469 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,(R (R Z7406 u16 16) u80 80),Z2348,Z2348⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z715,Z4580,Z715,Z715⟩,⟨(R u91 Z1580 91),(R Z5785 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R (R Z7705 u44 44) u108 108),Z2541,Z2541⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z5095,Z1019,Z1019⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6936 u16 16) u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2687⟩,⟨⟨(R Z298 u102 102),Z4060,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1219 24),Z5371,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2160,(R (R Z7188 u16 16) u80 80),Z2160,Z2160⟩,(R u64 (R u24 Z2868 24) 64)⟩,⟨⟨(R u91 Z557 91),Z4360,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5535,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2376 u102 102),(R (R Z7449 u16 16) u80 80),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3155⟩,⟨⟨Z768,Z4668,Z768,Z768⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5858 u120 120),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2573,Z7755,Z2573,Z2573⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u21 Z1096 21) 24),(R Z5144 u120 120),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u37 Z1969 37),Z6998,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4140,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1353,(R Z5404 u120 120),Z1353,Z1353⟩,⟨Z2214,Z7242,Z2214,Z2214⟩,(R u121 Z2933 121)⟩,⟨⟨Z628,Z4436,Z628,Z628⟩,⟨Z1527,(R Z5659 u120 120),Z1527,Z1527⟩,⟨Z2415,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z2415,Z2415⟩,Z3202⟩,⟨⟨Z896,(R Z4720 u120 120),Z896,Z896⟩,⟨(R Z1760 u102 102),(R (R Z6772 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2591,(R (R Z7799 u44 44) u108 108),Z2591,Z2591⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1112,(R Z5188 u120 120),Z1112,Z1112⟩,⟨Z2011,Z7048,Z2011,Z2011⟩,Z2786⟩,⟨⟨Z472,Z4184,Z472,Z472⟩,⟨(R u27 Z1395 27),Z5431,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z7310,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z678,Z4524,Z678,Z678⟩,⟨Z1543,Z5750,Z1543,Z1543⟩,⟨(R u64 Z2449 64),(R (R Z7524 u44 44) u108 108),(R u64 Z2449 64),(R u64 Z2449 64)⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z923,Z4959,Z923,Z923⟩,⟨Z1819,Z6800,Z1819,Z1819⟩,(R Z2642 u123 123),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z5077,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1865 u108 108),(R (R Z6902 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2664⟩,⟨⟨Z187,Z3858,Z187,Z187⟩,⟨(R (R Z1195 u85 85) u88 88),Z5324,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2112,Z7133,Z2112,Z2112⟩,(R Z2854 u120 120)⟩,⟨⟨Z510,(R Z4300 u120 120),Z510,Z510⟩,⟨Z1446,Z5480,Z1446,Z1446⟩,⟨(R Z2354 u38 38),(R (R Z7434 u16 16) u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z719 u80 80),(R Z4608 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1590 91),(R Z5819 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2557,(R (R Z7716 u44 44) u108 108),Z2557,Z2557⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R Z1036 u88 88),Z5100,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1897 101),(R (R Z6941 u16 16) u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2694 u120 120)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4096,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1307,Z5376,Z1307,Z1307⟩,⟨(R Z2164 u108 108),(R (R Z7194 u16 16) u80 80),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u24 Z2872 24)⟩,⟨⟨Z567,Z4384,Z567,Z567⟩,⟨Z1503,(R Z5568 u120 120),Z1503,Z1503⟩,⟨(R Z2381 u102 102),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3167⟩,⟨⟨(R Z773 u80 80),Z4684,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5869 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2579,Z7764,Z2579,Z2579⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1100 21),Z5150,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1973 37),(R (R Z7009 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1358 u89 89),(R Z5412 u120 120),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7254,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z645,Z4460,Z645,Z645⟩,⟨Z1531,Z5714,Z1531,Z1531⟩,⟨Z2420,(R (R Z7475 u16 16) u80 80),Z2420,Z2420⟩,(R Z3206 u128 128)⟩,⟨⟨Z906,Z4728,Z906,Z906⟩,⟨Z1765,(R (R Z6779 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2595,(R (R Z7819 u44 44) u108 108),Z2595,Z2595⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5192,Z1139,Z1139⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7072 u16 16) u80 80),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R (R Z2802 u102 102) u120 120)⟩,⟨⟨Z484,Z4198,Z484,Z484⟩,⟨(R u27 Z1399 27),Z5442,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R (R Z7355 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z688,Z4536,Z688,Z688⟩,⟨Z1547,Z5759,Z1547,Z1547⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z7537,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,(R u64 Z3268 64)⟩,⟨⟨Z927,Z4980,Z927,Z927⟩,⟨Z1825,Z6833,Z1825,Z1825⟩,Z2648,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z995 24),(R Z5084 u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1869 u108 108),Z6911,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2670⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3863,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1202 24),Z5333,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2134,Z7159,Z2134,Z2134⟩,Z2860⟩,⟨⟨(R u27 Z531 27),Z4320,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1470 u25 25),Z5498,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2359,(R (R Z7439 u16 16) u80 80),Z2359,Z2359⟩,(R u121 Z3136 121)⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨(R u91 Z1597 91),(R Z5848 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2562,(R (R Z7734 u44 44) u108 108),Z2562,Z2562⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1041 u88 88),Z5116,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1902 101),Z6949,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R Z2699 u120 120)⟩,⟨⟨(R u72 Z334 72),Z4122,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1331 u25 25),Z5380,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2168,(R (R Z7198 u16 16) u80 80),Z2168,Z2168⟩,(R u64 Z2876 64)⟩,⟨⟨Z593,(R Z4408 u120 120),Z593,Z593⟩,⟨Z1507,(R Z5582 u120 120),Z1507,Z1507⟩,⟨Z2394,(R (R Z7458 u16 16) u80 80),Z2394,Z2394⟩,(R u64 Z3174 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4700,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1712,(R (R Z6724 u44 44) u108 108),Z1712,Z1712⟩,⟨Z2583,(R (R Z7778 u44 44) u108 108),Z2583,Z2583⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1104 21),Z5156,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1987 101),(R (R Z7019 u44 44) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2764⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),Z5416,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2284 37),(R (R Z7274 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z665,Z4480,Z665,Z665⟩,⟨Z1535,Z5735,Z1535,Z1535⟩,⟨Z2429,(R (R Z7480 u16 16) u80 80),Z2429,Z2429⟩,Z3211⟩,⟨⟨Z911,Z4930,Z911,Z911⟩,⟨Z1789,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1789,Z1789⟩,⟨(R Z2618 u59 59),(R (R Z7828 u44 44) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,⟨(R (R Z1143 u85 85) u88 88),Z5261,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u72 Z2055 72),(R (R Z7077 u16 16) u80 80),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2806⟩,⟨⟨Z492,(R Z4240 u120 120),Z492,Z492⟩,⟨(R u27 Z1403 27),Z5452,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,(R (R Z7380 u44 44) u108 108),Z2329,Z2329⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z694 u16 16),Z4544,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1551,(R Z5775 u120 120),Z1551,Z1551⟩,⟨(R u57 Z2490 57),(R (R Z7549 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u64 Z3272 64)⟩,⟨⟨Z932,Z5011,Z932,Z932⟩,⟨Z1834,(R (R Z6841 u44 44) u108 108),Z1834,Z1834⟩,Z2652,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29193 ok29193)
