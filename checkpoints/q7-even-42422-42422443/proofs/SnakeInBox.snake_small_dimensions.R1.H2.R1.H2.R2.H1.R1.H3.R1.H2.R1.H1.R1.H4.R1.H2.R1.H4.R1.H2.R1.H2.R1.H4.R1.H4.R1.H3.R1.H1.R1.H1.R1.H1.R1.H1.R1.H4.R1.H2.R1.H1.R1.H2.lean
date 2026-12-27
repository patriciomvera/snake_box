import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s26961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 319523) (lf 954868681635692608) (lf 319523) (lf 319523)) (node (lf 14295801989) (lf 882790195534528538) (lf 14295801989) (lf 14295801989)) (lf 7852433461)) (node (node (lf 1188972293469052932) (lf 107214464221236) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15906218125) (lf 10737836064) (lf 15906218125) (lf 15906218125)) (node (lf 1108003719927611542) (lf 9445624786226239815748) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153060609606975676)) (node (node (lf 7822230218758660702340) (lf 138550008840236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023575) (lf 108860778528776) (lf 2023575) (lf 2023575)) (lf 130307766132933) (lf 3244303)) (node (node (lf 33537050976269) (lf 9297915703657241051164) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138605) (lf 9445804899425009385484) (lf 106115557138605) (lf 106115557138605)) (lf 13429734148749317144620) (lf 3227975))) (node (node (node (lf 1138823) (lf 13087703092) (lf 1138823) (lf 1138823)) (node (lf 15369412741) (lf 1135033558256975974) (lf 15369412741) (lf 15369412741)) (node (lf 1908873) (lf 7305757417884556427296) (lf 1908873) (lf 1908873)) (lf 2040055)) (node (node (lf 94568470126730) (lf 1135043458626453624) (lf 94568470126730) (lf 94568470126730)) (node (lf 7583686701) (lf 1044942877702815812) (lf 7583686701) (lf 7583686701)) (node (lf 16846119067) (lf 127556637229126) (lf 16846119067) (lf 16846119067)) (lf 9445881518900173848766)) (node (node (lf 18143619768329) (lf 117660629778496) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526441) (lf 9445804897225986129928) (lf 12953526441) (lf 12953526441)) (lf 9076870068535266394310) (lf 3326235)) (node (node (lf 846764701413228692) (lf 9297996768450533867548) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4362592315) (lf 127552879132686) (lf 4362592315) (lf 4362592315)) (lf 62129856897071) (lf 3342685))) (node (node (node (lf 4630618117) (lf 17046790270) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 1153057303420731400) (lf 11745419399) (lf 11745419399)) (node (lf 5302181903) (lf 8781541979780278698016) (lf 5302181903) (lf 5302181903)) (lf 8523849851)) (node (node (lf 82814444134824463330082835) (lf 125354795368476) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482931) (lf 17181335680) (lf 1482931) (lf 1482931)) (node (lf 17114587351) (lf 130857453863016) (lf 17114587351) (lf 17114587351)) (lf 141304359002305)) (node (node (lf 1269787) (lf 16912449648) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 84671790792716) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13282160193960349040680) (lf 3244337)) (node (node (lf 88521357582479) (lf 783718701655769128) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 8781370836397368541204) (lf 17114325151) (lf 17114325151)) (lf 70926084202601) (lf 3244397))) (node (node (node (lf 2617368583) (lf 783713205909569566) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966965370924) (lf 12013649934) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 64327672045589) (lf 9445804910420125663264) (lf 64327672045589) (lf 64327672045589)) (lf 70926889607261)) (node (node (lf 83418980840616371656237060) (lf 116559507521576) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 466967) (lf 8559928836122088685576) (lf 466967) (lf 466967)) (lf 15504007331) (lf 3514795)) (node (node (lf 18143888236565) (lf 864774698855563288) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738221912093) (lf 9445615748240659480588) (lf 35738221912093) (lf 35738221912093)) (lf 8255299691) (lf 3277117)) (node (node (lf 35736342732825) (lf 6862999537914772619308) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231151800) (lf 1062930883168403476) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2056419) (lf 3539315)))) (node (node (node (node (lf 155655) (lf 10470121500) (lf 155655) (lf 155655)) (node (lf 11611218083) (lf 1035933474928508992) (lf 11611218083) (lf 11611218083)) (node (lf 12027736550504854511682) (lf 10335518746) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16712114357)) (node (node (lf 756688309476966532) (lf 1035935129564659776) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 385039) (lf 135800424202272) (lf 385039) (lf 385039)) (node (lf 6241869907) (lf 129755526299716) (lf 6241869907) (lf 6241869907)) (lf 2089087)) (node (node (lf 5838675991) (lf 11677859886) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 122054918258696) (lf 3825639449) (lf 3825639449)) (lf 16443613413) (lf 3391763)) (node (node (lf 88521223397525) (lf 7084324429206577840156) (lf 88521223397525) (lf 88521223397525)) (node (lf 139101174472877) (lf 84671925010446) (lf 139101174472877) (lf 139101174472877)) (lf 139104127639781) (lf 3260747))) (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 1026919682362589316) (lf 1144052852273938544) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 745539) (lf 8781496943784004911136) (lf 745539) (lf 745539)) (lf 13872528070710259515496)) (node (node (lf 1216014783430647814) (lf 95667712540696) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362444841) (lf 974940) (lf 4362444841) (lf 4362444841)) (node (lf 1567303803656110108) (lf 1062958370959097926) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 70927023841393)) (node (node (lf 10330428896601853558792) (lf 138551351017536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622825) (lf 5903624713299868942348) (lf 16711622825) (lf 16711622825)) (lf 9076870067985174806694) (lf 3244321)) (node (node (lf 1302559) (lf 1026906484464451612) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 6936669407425293664276) (lf 4228243487) (lf 4228243487)) (lf 110620845065368920025317422) (lf 3342687))) (node (node (node (lf 1122437) (lf 878296495806578716) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 1112492471449255948) (lf 1384489) (lf 1384489)) (node (lf 5839167571) (lf 127554087092256) (lf 5839167571) (lf 5839167571)) (lf 8523833403)) (node (node (lf 10403111059) (lf 138548935098396) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 135805524607068) (lf 1482805) (lf 1482805)) (node (lf 1144036915530088606) (lf 140753461313646) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224751809)) (node (node (lf 10404369013426366930962) (lf 139654889193596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026797) (lf 7231844329804901122060) (lf 35738222026797) (lf 35738222026797)) (lf 136904835915945) (lf 3391797)) (node (node (lf 105014032031887) (lf 8486529186987256873000) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362575905) (lf 7305793440084505690132) (lf 4362575905) (lf 4362575905)) (lf 7584194665) (lf 3162479))) (node (node (node (lf 11208302727) (lf 1116979578335592478) (lf 11208302727) (lf 11208302727)) (node (lf 499757) (lf 9932529684) (lf 499757) (lf 499757)) (node (lf 134154714497220) (lf 891816086486958140) (lf 134154714497220) (lf 134154714497220)) (lf 70926889361469)) (node (node (lf 117108525670547) (lf 136350717116456) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564857) (lf 666607517815701512) (lf 1564857) (lf 1564857)) (lf 59930162520133) (lf 3227913)) (node (node (lf 15944730714125) (lf 1026904285441196056) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 9395994636) (lf 68723570810909) (lf 68723570810909)) (lf 15906726115) (lf 3375425)) (node (node (lf 88521357631641) (lf 9297996777246626889772) (lf 88521357631641) (lf 88521357631641)) (node (lf 565315) (lf 9445777882225291624468) (lf 565315) (lf 565315)) (lf 1728691) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 11275427880) (lf 548883) (lf 548883)) (node (lf 15369412771) (lf 1035944470044786772) (lf 15369412771) (lf 15369412771)) (node (lf 15503909063) (lf 130852219371546) (lf 15503909063) (lf 15503909063)) (lf 16443547861)) (node (node (lf 1155085) (lf 1035953271707844708) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 12617932860) (lf 7449468943) (lf 7449468943)) (node (lf 8255168603) (lf 1062957271447470148) (lf 8255168603) (lf 8255168603)) (lf 141304358985967)) (node (node (lf 10268893319) (lf 12080513076) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 140746616209416) (lf 8120705081) (lf 8120705081)) (lf 1892455) (lf 3277077)) (node (node (lf 103914386186389) (lf 6862972507520915324956) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905971869) (lf 8560136005003482988558) (lf 139100905971869) (lf 139100905971869)) (lf 138554371817700) (lf 3359063))) (node (node (node (lf 1597587) (lf 15301959780) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 1112497968739041288) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 8191237162221244547104) (lf 1794243) (lf 1794243)) (lf 141303956283625)) (node (node (lf 86871016292486) (lf 86871887822876) (lf 86871016292486) (lf 86871016292486)) (node (lf 1369129474180087848) (lf 15570722920) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1826911) (lf 15838576732) (lf 1826911) (lf 1826911)) (lf 70927023743041)) (node (node (lf 101715631349909) (lf 138552693194836) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228358203) (lf 666609716838957068) (lf 4228358203) (lf 4228358203)) (lf 57731273498665) (lf 3162411)) (node (node (lf 18144022421519) (lf 1035913683719208988) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 9445426601454356086804) (lf 12953575599) (lf 12953575599)) (lf 139654017663206) (lf 3359079))) (node (node (node (lf 1220741) (lf 878304192388087836) (lf 1220741) (lf 1220741)) (node (lf 11342766217) (lf 9396215820) (lf 11342766217) (lf 11342766217)) (node (lf 14698602707) (lf 1044923081460252704) (lf 14698602707) (lf 14698602707)) (lf 16980598971)) (node (node (lf 46730922074131) (lf 102265185058846) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685090997) (lf 1153057310131617900) (lf 12685090997) (lf 12685090997)) (node (lf 2105505) (lf 1153051255569743964) (lf 2105505) (lf 2105505)) (lf 3162371)) (node (node (lf 120407194837147) (lf 9150287705672744402968) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504349) (lf 7231970430594467725324) (lf 33539064504349) (lf 33539064504349)) (lf 15638241449) (lf 3408183)) (node (node (lf 122608365592719) (lf 9150620980841263448104) (lf 122608365592719) (lf 122608365592719)) (node (lf 8657575969) (lf 9445624759837960749076) (lf 8657575969) (lf 8657575969)) (lf 2023669) (lf 3309935))) (node (node (node (lf 13356032135) (lf 1116999921246863400) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 135799618895892) (lf 7315365933) (lf 7315365933)) (node (lf 134154714382484) (lf 127555966140476) (lf 134154714382484) (lf 134154714382484)) (lf 114852675792889672658419772)) (node (node (lf 117108525703317) (lf 98967589650476) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564851) (lf 8191047997842755108872) (lf 1564851) (lf 1564851)) (lf 13134604257418583777378) (lf 3178765)) (node (node (lf 51129237069837) (lf 1116976278525575192) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714830349899516968988) (lf 130851279847436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1126030764565946594) (lf 3178821)) (node (node (lf 10805829785) (lf 837765195719196718) (lf 10805829785) (lf 10805829785)) (node (lf 1728707) (lf 6936696432321592819738) (lf 1728707) (lf 1728707)) (lf 8121131109) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 11678081070) (lf 1138821) (lf 1138821)) (node (lf 15369412777) (lf 1035953266137808996) (lf 15369412777) (lf 15369412777)) (node (lf 1908935) (lf 1153006175592874010) (lf 1908935) (lf 1908935)) (lf 991351)) (node (node (lf 1206988891270258692) (lf 126456924340326) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130854635823270) (lf 13154312260) (lf 130854635823270) (lf 130854635823270)) (node (lf 14967070931) (lf 8707863109667572662340) (lf 14967070931) (lf 14967070931)) (lf 140203773386943)) (node (node (lf 10671546503) (lf 116560715481146) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 8781650052977196253192) (lf 12953526453) (lf 12953526453)) (lf 108203214755541699262988326) (lf 3162395)) (node (node (lf 103914654638221) (lf 6862999529118679597084) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697948) (lf 8781532962685419290638) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 138554371768492) (lf 3195229))) (node (node (node (lf 872488965) (lf 16644137080) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 999897532694511624) (lf 11342766215) (lf 11342766215)) (node (lf 1925259) (lf 891800693324169248) (lf 1925259) (lf 1925259)) (lf 1153058410315284664)) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 15973376110) (lf 434227) (lf 434227)) (node (lf 12913288357382577635406) (lf 129757271130206) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 70926621089857)) (node (node (lf 828750302635278484) (lf 136354743648356) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8254873627) (lf 5903651734897633214476) (lf 8254873627) (lf 8254873627)) (lf 66528037642341) (lf 3309867)) (node (node (lf 86441664369572614550798358) (lf 9298275991627431346204) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 87970862596116) (lf 12819325087) (lf 12819325087)) (lf 1144045712696983726) (lf 3539303))) (node (node (node (lf 1006706695) (lf 107212853608476) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 1044933529236733964) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 8781650066171335786528) (lf 1744981) (lf 1744981)) (lf 16846250171)) (node (node (lf 83417800140907063963435012) (lf 94569274638376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16443220149) (lf 630578720796672008) (lf 16443220149) (lf 16443220149)) (lf 6778806307) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 756688307798474776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860061) (lf 8560136003903971360780) (lf 68723570860061) (lf 68723570860061)) (lf 7449976939) (lf 3440955)) (node (node (lf 8191210140627843104910) (lf 6862972516317008347180) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557171361) (lf 129752305074196) (lf 106115557171361) (lf 106115557171361)) (lf 2007219) (lf 3391859))) (node (node (node (lf 9740061028098481635332) (lf 1135014320024813612) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234829) (lf 16577151002) (lf 7315234829) (lf 7315234829)) (node (lf 12618104419007622332438) (lf 1044938474623041596) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304224719037)) (node (node (lf 117110136348821) (lf 125355869110316) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564823) (lf 9445453616455050592264) (lf 1564823) (lf 1564823)) (lf 130307497681093) (lf 3293453)) (node (node (lf 51129505521685) (lf 8412471988117571960860) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100906021045) (lf 1071933684510851084) (lf 139100906021045) (lf 139100906021045)) (lf 62129722662957) (lf 3293509)) (node (node (lf 12953329821) (lf 9297996781644673400884) (lf 12953329821) (lf 12953329821)) (node (lf 1459212463387459588) (lf 7305757414586021543962) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8389566549) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3178881) (lf 155653) (lf 155653)) (node (lf 811043) (lf 9298113881832055013440) (lf 811043) (lf 811043)) (node (lf 15369543813) (lf 8191237158922709663770) (lf 15369543813) (lf 15369543813)) (lf 16980582645)) (node (node (lf 10268778631) (lf 1116999922052169780) (lf 10268778631) (lf 10268778631)) (node (lf 130304812884109) (lf 12013797408) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553853078) (lf 13154091076) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153060609606910140)) (node (node (lf 7822230220957683957892) (lf 139649520484396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361316282518) (lf 8191246156226359771144) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15906709733) (lf 3260687)) (node (node (lf 51129237020685) (lf 6420241642551826022428) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557138589) (lf 81373390077966) (lf 106115557138589) (lf 106115557138589)) (lf 13429788193594314407980) (lf 3293511))) (node (node (node (lf 1204359) (lf 12483387450) (lf 1204359) (lf 1204359)) (node (lf 810742502202294404) (lf 1144040757645934694) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 127556637982856) (lf 103364830920736) (lf 127556637982856) (lf 127556637982856)) (lf 2089207)) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (node (lf 4362461225) (lf 16577511494) (lf 4362461225) (lf 4362461225)) (node (lf 1126021967331868826) (lf 129755660517446) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 9408965512754617893054)) (node (node (lf 18143619751945) (lf 125357211287616) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 78074720927756) (lf 12953526425) (lf 12953526425)) (lf 9076870068535266394278) (lf 3440927)) (node (node (lf 846764701413228684) (lf 7822284264148849655836) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362592287) (lf 129751902421006) (lf 4362592287) (lf 4362592287)) (lf 69826572574767) (lf 3162463))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 806225706555179020) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 9445624766435030515744) (lf 7449862223) (lf 7449862223)) (lf 8389615723)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 17180917879) (lf 1532083) (lf 1532083)) (node (lf 14967038111) (lf 140753058660456) (lf 14967038111) (lf 14967038111)) (lf 17249067257)) (node (node (lf 10404224882845128286226) (lf 17046683760) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 693631314603229196) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 136904835916005) (lf 3309873)) (node (node (lf 105014166282383) (lf 810740299420041256) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 9445453623052120358932) (lf 1581121) (lf 1581121)) (lf 7584211049) (lf 3260781))) (node (node (node (lf 4764852231) (lf 837756401438113822) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966965354530) (lf 1112477078823108628) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12544308438262509879316) (lf 107764756545596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727732019293)) (node (node (lf 86321931657363) (lf 125355600674856) (lf 86321931657363) (lf 86321931657363)) (node (lf 516119) (lf 8781289765007005958152) (lf 516119) (lf 516119)) (lf 8634112179769926238370) (lf 3383707)) (node (node (lf 18143888236557) (lf 954846691403137048) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311917) (lf 108861046964236) (lf 68723839311917) (lf 68723839311917)) (lf 909419) (lf 3309885)) (node (node (lf 1297054836638056472) (lf 7084360466799689891884) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1153027620231151776) (lf 1153002877057990676) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 2056403) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 13087506460) (lf 286727) (lf 286727)) (node (lf 15369314467) (lf 1116998268758130752) (lf 15369314467) (lf 15369314467)) (node (lf 12027664488512300269574) (lf 122056126218266) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16980549861)) (node (node (lf 1155211) (lf 107215269527616) (lf 1155211) (lf 1155211)) (node (lf 909359) (lf 1112516662047604768) (lf 909359) (lf 909359)) (node (lf 8255152219) (lf 130855037943876) (lf 8255152219) (lf 8255152219)) (lf 70927023726687)) (node (node (lf 5838725143) (lf 102266661453876) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 127552476479496) (lf 8120639541) (lf 8120639541)) (lf 15906676933) (lf 3178773)) (node (node (lf 88521223397517) (lf 8412490002516081475612) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472861) (lf 87970459942926) (lf 139101174472861) (lf 139101174472861)) (lf 130307900350637) (lf 3293515))) (node (node (node (lf 1335435) (lf 14228676692) (lf 1335435) (lf 1335435)) (node (lf 1026919682631024772) (lf 806221308240166920) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 876611) (lf 7305793446681575456800) (lf 876611) (lf 876611)) (lf 113643749955258445950943288)) (node (node (lf 1216014783430770703) (lf 105563317338136) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7583670313) (lf 2023516) (lf 7583670313) (lf 7583670313)) (node (lf 1567320846287716380) (lf 1153030364848685126) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 70927023841345)) (node (node (lf 88520954929301) (lf 139650862661696) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 6936642381429482881036) (lf 16711622809) (lf 16711622809)) (lf 1908841) (lf 3277089)) (node (node (lf 18144022454295) (lf 9150611967044938924060) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341871) (lf 7231817312605183361044) (lf 8523341871) (lf 8523341871)) (lf 110621361578709332567638062) (lf 3514795))) (node (node (node (lf 10000375941) (lf 783712106397941788) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 882803942651101196) (lf 2751782921) (lf 2751782921)) (node (lf 14430150867) (lf 129753110380576) (lf 14430150867) (lf 14430150867)) (lf 17114833147)) (node (node (lf 14161240211) (lf 139648446742556) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136882) (lf 140754065293404) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2105567) (lf 1062977062656868444) (lf 2105567) (lf 2105567)) (lf 17249050817)) (node (node (lf 10404369013426501148690) (lf 7822122132363240767512) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026781) (lf 87970325725196) (lf 35738222026781) (lf 35738222026781)) (lf 15638257833) (lf 3473717)) (node (node (lf 122606218076303) (lf 1026913081534218280) (lf 122606218076303) (lf 122606218076303)) (node (lf 8657575997) (lf 107762072190996) (lf 8657575997) (lf 8657575997)) (lf 8657969261) (lf 3211631))) (node (node (node (lf 10134610055) (lf 1026927928699289640) (lf 10134610055) (lf 10134610055)) (node (lf 368653) (lf 12013699092) (lf 368653) (lf 368653)) (node (lf 117112082825364) (lf 8781541995173441486908) (lf 117112082825364) (lf 117112082825364)) (lf 68727329366109)) (node (node (lf 117110136283283) (lf 138549740404776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515687) (lf 9445399573259522048008) (lf 1515687) (lf 1515687)) (lf 59930430971973) (lf 3260681)) (node (node (lf 33537051025429) (lf 9150611964845915668504) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 122055186694156) (lf 68723570745373) (lf 68723570745373)) (lf 16846266603) (lf 3408193)) (node (node (lf 106113677910173) (lf 864785693971841068) (lf 106113677910173) (lf 106113677910173)) (node (lf 581699) (lf 8781713109969049321492) (lf 581699) (lf 581699)) (lf 9224480056518695862450) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 13087604776) (lf 548899) (lf 548899)) (node (lf 12148121769) (lf 1135023662652325972) (lf 12148121769) (lf 12148121769)) (node (lf 15503777927) (lf 140747824168986) (lf 15503777927) (lf 15503777927)) (lf 16443547829)) (node (node (lf 147336437276676) (lf 125357412712548) (lf 147336437276676) (lf 147336437276676)) (node (lf 131403384938639) (lf 135802303250492) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087579) (lf 1071964470836428868) (lf 6376087579) (lf 6376087579)) (lf 141304358887647)) (node (node (lf 14429659287) (lf 136351522422836) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 1044909887320719368) (lf 3825541145) (lf 3825541145)) (lf 61029942616135) (lf 3375385)) (node (node (lf 103914386186381) (lf 7822203199355556839452) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 7305793436785970806798) (lf 139100905906333) (lf 139100905906333)) (lf 130307833233580) (lf 3408215))) (node (node (node (lf 1597603) (lf 15302418532) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 12013600776) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 8707745996286051516448) (lf 1925315) (lf 1925315)) (lf 141303956185273)) (node (node (lf 95667109314694) (lf 92369446043676) (lf 95667109314694) (lf 95667109314694)) (node (lf 1369155862459154472) (lf 16577790056) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 69825364451415) (lf 15972810844) (lf 69825364451415) (lf 69825364451415)) (lf 70926889590897)) (node (node (lf 101715094446217) (lf 14362214486) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124059) (lf 8559955859918876213260) (lf 4094124059) (lf 4094124059)) (lf 66528037642343) (lf 3195179)) (node (node (lf 34636831121423) (lf 9150620974244193681436) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575583) (lf 6936696429023057936404) (lf 12953575583) (lf 12953575583)) (lf 131407344877742) (lf 3408231))) (node (node (node (lf 13221666949) (lf 864776899690758172) (lf 13221666949) (lf 13221666949)) (node (lf 15637749927) (lf 16577036300) (lf 15637749927) (lf 15637749927)) (node (lf 14430134419) (lf 1062937480238170144) (lf 14430134419) (lf 14430134419)) (lf 17114816747)) (node (node (lf 29139004497941) (lf 105563719991326) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 5239505895649074839560) (lf 103916265447573) (lf 103916265447573)) (node (lf 17181687968) (lf 1153052355081388124) (lf 17181687968) (lf 17181687968)) (lf 3187075)) (node (node (lf 120407194820755) (lf 9297861658262689251352) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860085) (lf 7305757406889440149516) (lf 68723570860085) (lf 68723570860085)) (lf 16712016041) (lf 3424567)) (node (node (lf 7010483411371519295630) (lf 1116985074618597416) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788228421268288241696) (lf 9932865556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2056437) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 878304193461829676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 1112518860265586708) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 129754989428796) (lf 1761367) (lf 1761367)) (lf 141304224768189)) (node (node (lf 99516071190661) (lf 105564659515436) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466535) (lf 8707556831907562078216) (lf 1466535) (lf 1466535)) (lf 13134604255219359170628) (lf 3195149)) (node (node (lf 51131384569883) (lf 1134990677303492632) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 140746884644876) (lf 106115557187741) (lf 106115557187741)) (lf 1941613) (lf 3195205)) (node (node (lf 12953329823) (lf 1026916380069101614) (lf 12953329823) (lf 12953329823)) (node (lf 1859779) (lf 87971265249306) (lf 1859779) (lf 1859779)) (lf 8121131093) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 11677491246) (lf 1204357) (lf 1204357)) (node (lf 15369314437) (lf 9150621013826612281444) (lf 15369314437) (lf 15369314437)) (node (lf 1630345) (lf 9445777885523826507802) (lf 1630345) (lf 1630345)) (lf 1040503)) (node (node (lf 774704907278172292) (lf 1117019164512288870) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130853629116558) (lf 16577495108) (lf 130853629116558) (lf 130853629116558)) (node (lf 16846151899) (lf 8707908145663846449220) (lf 16846151899) (lf 16846151899)) (lf 9445881521099734106334)) (node (node (lf 14429708439) (lf 12483166266) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 8707908112678497615880) (lf 12416622761) (lf 12416622761)) (lf 131407277777123) (lf 3195163)) (node (node (lf 103914386137229) (lf 7084360458003596869660) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401632412) (lf 108861181181966) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1957999) (lf 3244381))) (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (node (lf 15503532199) (lf 1112511162878771208) (lf 15503532199) (lf 15503532199)) (node (lf 128657491771530) (lf 8191246169420499304480) (lf 128657491771530) (lf 128657491771530)) (lf 1121531563521933496)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 483379) (lf 15972884590) (lf 483379) (lf 483379)) (node (lf 12913288357382577569822) (lf 130856782774366) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 14167680482238421401664)) (node (node (lf 828746454143238280) (lf 15435956326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558541550665754) (lf 6936669403027247153164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62129454227497) (lf 3326251)) (node (node (lf 88521357615247) (lf 9372080982320913285148) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 720657310414012436) (lf 17114325179) (lf 17114325179)) (lf 62129856946281) (lf 3309929))) (node (node (node (lf 1543577607) (lf 1116978478823964700) (lf 1543577607) (lf 1543577607)) (node (lf 3959808045) (lf 1112516660705427468) (lf 3959808045) (lf 3959808045)) (node (lf 51132995625029) (lf 8707908125872637149216) (lf 51132995625029) (lf 51132995625029)) (lf 16846119099)) (node (node (lf 83418980732527781374738436) (lf 95668786282536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460757) (lf 9445363544462503018504) (lf 134702859460757) (lf 134702859460757)) (lf 15504023779) (lf 3285391)) (node (node (lf 8043618171440365453450) (lf 7822194189957278826520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 107761535320076) (lf 35738221977645) (lf 35738221977645)) (lf 8255283307) (lf 3522875)) (node (node (lf 8191210140627843072142) (lf 7084333445201925619756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197728441) (lf 130851816718356) (lf 141300197728441) (lf 141300197728441)) (lf 2056439) (lf 3424627))) (node (node (node (lf 1188963496369373188) (lf 878307492533633076) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477723149) (lf 1112518860668239898) (lf 59927477723149) (lf 59927477723149)) (node (lf 122609976631495) (lf 1062952873400959036) (lf 122609976631495) (lf 122609976631495)) (lf 141304224653501)) (node (node (lf 6641530511650192507012) (lf 126455380754476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023615) (lf 103363220307976) (lf 2023615) (lf 2023615)) (lf 15906676963) (lf 3326221)) (node (node (lf 33537319477261) (lf 8486258964412544385052) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399599773) (lf 1152998479011479564) (lf 103916399599773) (lf 103916399599773)) (lf 68727060930605) (lf 3342661)) (node (node (lf 12953329817) (lf 9298023803242437673012) (lf 12953329817) (lf 12953329817)) (node (lf 1459221259480481796) (lf 103364428267546) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8389566517) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 3211649) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 9371900858127027437632) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 108861986488346) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712114405)) (node (node (lf 10268778629) (lf 1144021520219095098) (lf 10268778629) (lf 10268778629)) (node (lf 129754989961356) (lf 10738393120) (lf 129754989961356) (lf 129754989961356)) (node (lf 1794139) (lf 122058944790596) (lf 1794139) (lf 1794139)) (lf 1139548161054703804)) (node (node (lf 7822230220957885309060) (lf 105564793733166) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 8707754990291166740488) (lf 1515577) (lf 1515577)) (lf 16443580645) (lf 3293455)) (node (node (lf 51131384569877) (lf 6641602571436743295004) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472885) (lf 8559955861018387841038) (lf 139101174472885) (lf 139101174472885)) (lf 13429788191944845590572) (lf 3162443))) (node (node (node (lf 1335431) (lf 13087752250) (lf 1335431) (lf 1335431)) (node (lf 1026919682631073954) (lf 1135043453861691504) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 745551) (lf 846764697050382368) (lf 745551) (lf 745551)) (lf 2023655)) (node (node (lf 1215997190170861574) (lf 92369177608216) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7583686697) (lf 753715) (lf 7583686697) (lf 7583686697)) (node (lf 68725718605909) (lf 130855172161606) (lf 68725718605909) (lf 68725718605909)) (lf 2105473)) (node (node (lf 31338296188937) (lf 12885819456) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711688377) (lf 639588119074684940) (lf 16711688377) (lf 16711688377)) (lf 9076843046387410583718) (lf 3178785)) (node (node (lf 846763051944411276) (lf 8412670146501176623132) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523358271) (lf 130851414065166) (lf 8523358271) (lf 8523358271)) (lf 110621361578709332567834702) (lf 3277151))) (node (node (node (lf 9463472261) (lf 711654512359882780) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 1112477078286237708) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 10738171936) (lf 6375989263) (lf 6375989263)) (lf 8389615707)) (node (node (lf 10403094675) (lf 10469900316) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 17181892736) (lf 1466531) (lf 1466531)) (node (lf 17114587295) (lf 130857722298476) (lf 17114587295) (lf 17114587295)) (lf 17249067201)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1548349) (lf 9445426597056309575692) (lf 1548349) (lf 1548349)) (lf 15638257893) (lf 3326257)) (node (node (lf 122606352326799) (lf 864783494948585512) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592289) (lf 103364025614356) (lf 4362592289) (lf 4362592289)) (lf 8657969263) (lf 3309933))) (node (node (node (lf 9597689991) (lf 864777999202385950) (lf 9597689991) (lf 9597689991)) (node (lf 1342130966965370914) (lf 882786895388893204) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 117112149942421) (lf 8781532987974186729532) (lf 117112149942421) (lf 117112149942421)) (lf 70926889492573)) (node (node (lf 99516071190675) (lf 126455112319016) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123072213014) (lf 9445372551661757775880) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1876069) (lf 3178761)) (node (node (lf 33537319477275) (lf 9298113859841822457880) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661785629) (lf 891789698207891468) (lf 33538661785629) (lf 33538661785629)) (lf 1007723) (lf 3326269)) (node (node (lf 1297071879269629980) (lf 9297969755648862617644) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1153027620231119008) (lf 8707908119275567382548) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1859795) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 10604339230) (lf 548871) (lf 548871)) (node (lf 12148121763) (lf 1144019866925006912) (lf 12148121763) (lf 12148121763)) (node (lf 12027736546106338197510) (lf 127553684439066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980549845)) (node (node (lf 1171595) (lf 1116999922857476160) (lf 1171595) (lf 1171595)) (node (lf 3154436111) (lf 1062947929088426016) (lf 3154436111) (lf 3154436111)) (node (lf 6241869851) (lf 140750642741316) (lf 6241869851) (lf 6241869851)) (lf 115457138711704186634747966)) (node (node (lf 10268893331) (lf 105565196386356) (lf 10268893331) (lf 10268893331)) (node (lf 4362543145) (lf 129751499767816) (lf 4362543145) (lf 4362543145)) (lf 16443547845) (lf 3195157)) (node (node (lf 103914654638235) (lf 774704905331245084) (lf 103914654638235) (lf 103914654638235)) (node (lf 103915996946589) (lf 103363622961166) (lf 103915996946589) (lf 103915996946589)) (lf 139104127639725) (lf 3342667))) (node (node (node (lf 1597579) (lf 14362435670) (lf 1597579) (lf 1597579)) (node (lf 1026919682631073924) (lf 806225706286743560) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 876635) (lf 107762877497376) (lf 876635) (lf 876635)) (lf 13872528070710259515448)) (node (node (lf 9961593105864873598982) (lf 116558433779736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7583834157) (lf 14899634270) (lf 7583834157) (lf 7583834157)) (node (lf 12839492372788973043740) (lf 14898937948) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808625)) (node (node (lf 84122774184073) (lf 14227996756) (lf 84122774184073) (lf 84122774184073)) (node (lf 9150449853405299277976) (lf 7231790286609372577804) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62129454243941) (lf 3293473)) (node (node (lf 18144022454287) (lf 9298185919634883772444) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341855) (lf 84672327663636) (lf 8523341855) (lf 8523341855)) (lf 131407411994799) (lf 3391845))) (node (node (node (lf 1155205) (lf 810733704162213916) (lf 1155205) (lf 1155205)) (node (lf 3825541129) (lf 9395658764) (lf 3825541129) (lf 3825541129)) (node (lf 14698586323) (lf 130852622024736) (lf 14698586323) (lf 14698586323)) (lf 16980599019)) (node (node (lf 7748434236364146507923) (lf 92369580261406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1112516666208354398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826977) (lf 1071984262045827164) (lf 1826977) (lf 1826977)) (lf 17249018049)) (node (node (lf 87421711769747) (lf 8412417942723020161048) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311931) (lf 720652912367501324) (lf 68723839311931) (lf 68723839311931)) (lf 16712016101) (lf 3506485)) (node (node (lf 122608365592731) (lf 9150611973642008690728) (lf 122608365592731) (lf 122608365592731)) (node (lf 70922862567457) (lf 882786896999645204) (lf 70922862567457) (lf 70922862567457)) (lf 8657969257) (lf 3244399))) (node (node (node (lf 11208351879) (lf 1035935127954047016) (lf 11208351879) (lf 11208351879)) (node (lf 892973) (lf 9933086740) (lf 892973) (lf 892973)) (node (lf 134154714497172) (lf 12617220156) (lf 134154714497172) (lf 134154714497172)) (lf 68726792364093)) (node (node (lf 86321931657349) (lf 139649252048936) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515671) (lf 84671522357256) (lf 1515671) (lf 1515671)) (lf 64328477483077) (lf 3293449)) (node (node (lf 51129237069845) (lf 1035911484695953432) (lf 51129237069845) (lf 51129237069845)) (node (lf 95507501207548606221221916) (lf 127552744914956) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16040943843) (lf 3440961)) (node (node (lf 10805829789) (lf 9298023798844391161900) (lf 10805829789) (lf 10805829789)) (node (lf 1614019) (lf 9445795896623801139220) (lf 1614019) (lf 1614019)) (lf 2007157) (lf 3473785)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543863340) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611218053) (lf 1144030862041284692) (lf 11611218053) (lf 11611218053)) (node (lf 1035945575395639430) (lf 1044919782925369370) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16443416757)) (node (node (lf 147337511018500) (lf 1117018065000661092) (lf 147337511018500) (lf 147337511018500)) (node (lf 131404458745999) (lf 891820486345408580) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107586587) (lf 1153029265337057348) (lf 6107586587) (lf 6107586587)) (lf 141304358887615)) (node (node (lf 10671546515) (lf 138550545711156) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 1071931485487595528) (lf 8120639529) (lf 8120639529)) (lf 61029808365639) (lf 3408153)) (node (node (lf 88521223348365) (lf 8412499009715336232988) (lf 88521223348365) (lf 88521223348365)) (node (lf 7084401006900703232156) (lf 107761669537806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 138554371817644) (lf 3473751))) (node (node (node (lf 7158066364012550996100) (lf 15436636262) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 16577003528) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 8781532972581023940640) (lf 1925339) (lf 1925339)) (lf 1153058410315284712)) (node (node (lf 95668115988618) (lf 94568469331996) (lf 95668115988618) (lf 95668115988618)) (node (lf 1369155863667130412) (lf 16577822828) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 52232909938719) (lf 17180917852) (lf 52232909938719) (lf 52232909938719)) (lf 70926889590849)) (node (node (lf 101715631349897) (lf 139652339056726) (lf 101715631349897) (lf 101715631349897)) (node (lf 8254890043) (lf 8707529812508821061644) (lf 8254890043) (lf 8254890043)) (lf 62129454243881) (lf 3244331)) (node (node (lf 52229017165839) (lf 1116978477548830748) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114341567) (lf 7231844334202947633172) (lf 17114341567) (lf 17114341567)) (lf 139654017663150) (lf 3424615))) (node (node (node (lf 1613957) (lf 954870333855924252) (lf 1613957) (lf 1613957)) (node (lf 12416524425) (lf 98415686680588) (lf 12416524425) (lf 12416524425)) (node (lf 14698569875) (lf 1071944679627128864) (lf 14698569875) (lf 14698569875)) (lf 17114816731)) (node (node (lf 46731190542357) (lf 10604118046) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622741) (lf 7231754255613330292744) (lf 12416622741) (lf 12416622741)) (node (lf 6913040483) (lf 8707908159957497610334) (lf 6913040483) (lf 6913040483)) (lf 3219847)) (node (node (lf 120409073901723) (lf 8412471985918548705304) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064438813) (lf 103363488743436) (lf 33539064438813) (lf 33539064438813)) (lf 1117020816129425576) (lf 3522871)) (node (node (lf 8191075032088930599054) (lf 1134999473396514856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421857) (lf 122055723565076) (lf 106115691421857) (lf 106115691421857)) (lf 2007267) (lf 3482023))) (node (node (node (lf 1122313) (lf 1026927928967725100) (lf 1122313) (lf 1122313)) (node (lf 4094009357) (lf 1153002877058211860) (lf 4094009357) (lf 4094009357)) (node (lf 52232641372183) (lf 130854501072956) (lf 52232641372183) (lf 52232641372183)) (lf 139105067180221)) (node (node (lf 117110136316053) (lf 116559775957036) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466519) (lf 9445426594857286320136) (lf 1466519) (lf 1466519)) (lf 130307766132963) (lf 3244301)) (node (node (lf 18143888187405) (lf 6346436651858344083484) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399665325) (lf 1044912086343974924) (lf 103916399665325) (lf 103916399665325)) (lf 68726792478821) (lf 3227973)) (node (node (lf 106113677893785) (lf 1116988373153480750) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 720660608948895770) (lf 1613893) (lf 1613893)) (lf 8121131061) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 13087653934) (lf 1335429) (lf 1335429)) (node (lf 12148121733) (lf 1117018059967430756) (lf 12148121733) (lf 12148121733)) (node (lf 1908933) (lf 9445795899922336022554) (lf 1908933) (lf 1908933)) (lf 974951)) (node (node (lf 85771370446980) (lf 136352529055856) (lf 85771370446980) (lf 85771370446980)) (node (lf 130854635823246) (lf 107764152762436) (lf 130854635823246) (lf 130854635823246)) (node (lf 14967070875) (lf 13288308806) (lf 14967070875) (lf 14967070875)) (lf 9445881521099734106302)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 8781695088973470040072) (lf 12416622745) (lf 12416622745)) (lf 131407277777063) (lf 3277083)) (node (node (lf 6936696433977169445004) (lf 7084387479601361141788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9298023808193998979228) (lf 9530212366) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 62129856929895) (lf 3277149))) (node (node (node (lf 4630585349) (lf 16912572540) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 1112518859460280328) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 8560181050895361425440) (lf 6375989319) (lf 6375989319)) (lf 1153058410315186360)) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 417827) (lf 16577839214) (lf 417827) (lf 417827)) (node (lf 17114587355) (lf 140752387571806) (lf 17114587355) (lf 17114587355)) (lf 141304359002361)) (node (node (lf 828750302635278472) (lf 136354877866086) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844221082) (lf 7231817308207136849932) (lf 855787295844221082) (lf 855787295844221082)) (lf 66527500738601) (lf 3178801)) (node (node (lf 105014166282395) (lf 1035914783230836766) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819226783) (lf 8191075026037589147668) (lf 12819226783) (lf 12819226783)) (lf 70926084202605) (lf 3178861))) (node (node (node (lf 2617319431) (lf 1134992877333479452) (lf 2617319431) (lf 2617319431)) (node (lf 1342104577880981538) (lf 1153019920293822476) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 64327672045637) (lf 9445777888822361391136) (lf 64327672045637) (lf 64327672045637)) (lf 9372081034554964132026)) (node (node (lf 83418980840614172431630340) (lf 98967321215016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16443154581) (lf 78074452492296) (lf 16443154581) (lf 16443154581)) (lf 15772459235) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 7822203197156533583896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 882782498953134092) (lf 35738221977629) (lf 35738221977629)) (lf 893035) (lf 3178813)) (node (node (lf 1318945) (lf 7822203208151649861676) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 140747421515796) (lf 141300197695649) (lf 141300197695649)) (lf 2023651) (lf 3473779))) (node (node (node (lf 1188972292462395396) (lf 1026927929504596020) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12684992653) (lf 1112492472791433248) (lf 12684992653) (lf 12684992653)) (node (lf 1108007568553951430) (lf 108864805060676) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664527037)) (node (node (lf 7822122132367603810436) (lf 11543642156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1368215) (lf 846751502910849032) (lf 1368215) (lf 1368215)) (lf 15369789637) (lf 3162383)) (node (node (lf 51129505521677) (lf 756690506821730332) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021037) (lf 8707908114877520871436) (lf 139100906021037) (lf 139100906021037)) (lf 68726792429613) (lf 3162439)) (node (node (lf 864779649745649816) (lf 1026919678603984948) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11953940565910645915652) (lf 846761398515499034) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7852564565) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 10201686040) (lf 548869) (lf 548869)) (node (lf 1859747) (lf 1026926275673751616) (lf 1859747) (lf 1859747)) (node (lf 1630279) (lf 9445624763136495632410) (lf 1630279) (lf 1630279)) (lf 16712114389)) (node (node (lf 11342651529) (lf 1026927930309902400) (lf 11342651529) (lf 11342651529)) (node (lf 1433647) (lf 16577200160) (lf 1433647) (lf 1433647)) (node (lf 6376104027) (lf 127556503011396) (lf 6376104027) (lf 6376104027)) (lf 1153060609204256956)) (node (node (lf 2080579607) (lf 116559910174766) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 9127559176) (lf 4362543157) (lf 4362543157)) (lf 134706081079493) (lf 3326223)) (node (node (lf 51131384569869) (lf 6862963500321660567580) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557073053) (lf 6936669404126758780942) (lf 106115557073053) (lf 106115557073053)) (lf 13429788193594314358828) (lf 3195211))) (node (node (node (lf 1597575) (lf 12886040640) (lf 1597575) (lf 1597575)) (node (lf 1026915284316078212) (lf 1144050653250650224) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 876623) (lf 8707709967489032486944) (lf 876623) (lf 876623)) (lf 2023639)) (node (node (lf 1216014782356905990) (lf 94568200896536) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7583834159) (lf 1466460) (lf 7583834159) (lf 7583834159)) (node (lf 1567320846287716436) (lf 140750776959046) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 70927023841401)) (node (node (lf 10330428900450345598996) (lf 136352327729216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416524441) (lf 5682263784414951669772) (lf 12416524441) (lf 12416524441)) (lf 9076870068535266164902) (lf 3211553)) (node (node (lf 846764701413179532) (lf 8486529180390187106332) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8523341883) (lf 140747018862606) (lf 8523341883) (lf 8523341883)) (lf 110621361578709332567834670) (lf 3318163))) (node (node (node (lf 10000343173) (lf 756690508633669660) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 846775145632071692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 122056528871456) (lf 7449731087) (lf 7449731087)) (lf 8389615675)) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 135805256138844) (lf 1466515) (lf 1466515)) (node (lf 122610245099679) (lf 140753327095916) (lf 122610245099679) (lf 122610245099679)) (lf 17249050873)) (node (node (lf 10404369013426501156891) (lf 139654620758136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026805) (lf 6936696424625011425292) (lf 35738222026805) (lf 35738222026805)) (lf 16712016103) (lf 3375413)) (node (node (lf 87421577519247) (lf 954855487496159272) (lf 87421577519247) (lf 87421577519247)) (node (lf 8657575999) (lf 846758099980615700) (lf 8657575999) (lf 8657575999)) (lf 70926084186217) (lf 3342701))) (node (node (node (lf 10134560903) (lf 86870747643934) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 882803943187972116) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 108864268189756) (lf 134704470204565) (lf 134704470204565)) (lf 70926889492541)) (node (node (lf 99516339626131) (lf 11275206696) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515699) (lf 81372987424776) (lf 1515699) (lf 1515699)) (lf 57731139264581) (lf 3211529)) (node (node (lf 51129505521691) (lf 8486529178191163850776) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810925) (lf 9445624755439914237964) (lf 68723570810925) (lf 68723570810925)) (lf 16040960235) (lf 3350935)) (node (node (lf 1297071879269613592) (lf 7084387488397454164012) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1153027620096901280) (lf 8781695095570539806740) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 1859763) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 13087522846) (lf 286739) (lf 286739)) (node (lf 15369347235) (lf 9298276011418640646208) (lf 15369347235) (lf 15369347235)) (node (lf 12027736550504384708614) (lf 129752707727386) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16980549813)) (node (node (lf 1269899) (lf 1135014321366990912) (lf 1269899) (lf 1269899)) (node (lf 7449468943) (lf 1112518861070893088) (lf 7449468943) (lf 7449468943)) (node (lf 6376087635) (lf 1044942872669552708) (lf 6376087635) (lf 6376087635)) (lf 115457138711704186634616894)) (node (node (lf 10671562903) (lf 116560312827956) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 130851011411976) (lf 4362543129) (lf 4362543129)) (lf 9003074085041039229124) (lf 3227925)) (node (node (lf 86322065875085) (lf 9297933718055750565916) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971885) (lf 846754801445732366) (lf 139100905971885) (lf 139100905971885)) (lf 139104127590573) (lf 3490133))) (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 882803942382665736) (lf 3154452519) (lf 3154452519)) (node (lf 1486246157188972610) (lf 882793494069411872) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 13872496543863466164280)) (node (node (lf 96217938911367) (lf 10201464856) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583834153) (lf 16577708126) (lf 7583834153) (lf 7583834153)) (node (lf 1567320846287667228) (lf 15570108508) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 70927023808577)) (node (node (lf 88520954912905) (lf 136353669906516) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 81373255860236) (lf 1531963) (lf 1531963)) (lf 66527500755045) (lf 3326241)) (node (node (lf 52229017165851) (lf 9371972895929856196636) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575611) (lf 693635712649740308) (lf 12953575611) (lf 12953575611)) (lf 140203773485231) (lf 3457381))) (node (node (node (lf 13221601413) (lf 837755301926486044) (lf 13221601413) (lf 13221601413)) (node (lf 7046766601) (lf 12013633548) (lf 7046766601) (lf 7046766601)) (node (lf 14295916691) (lf 140748226822176) (lf 14295916691) (lf 14295916691)) (lf 16980599003)) (node (node (lf 1220629) (lf 95668115193886) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 1153057309863182440) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 17248805025) (lf 1153049056546455644) (lf 17248805025) (lf 17248805025)) (lf 1157564759124410560)) (node (node (lf 102815008792731) (lf 702645112269930520) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504365) (lf 8560009903114404757516) (lf 33539064504365) (lf 33539064504365)) (lf 136904835899561) (lf 3359031)) (node (node (lf 122606218043535) (lf 1035920280788975656) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543137) (lf 108861583835156) (lf 4362543137) (lf 4362543137)) (lf 111830139851395718072385586) (lf 3285391))) (node (node (node (lf 13355835527) (lf 107213658914856) (lf 13355835527) (lf 13355835527)) (node (lf 4094009357) (lf 16577101844) (lf 4094009357) (lf 4094009357)) (node (lf 1098995421161226388) (lf 122058407919676) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 114852675792889672658419804)) (node (node (lf 99516339658901) (lf 95669054717996) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023609) (lf 693629115579973640) (lf 2023609) (lf 2023609)) (lf 64328745918533) (lf 3326217)) (node (node (lf 33537051025421) (lf 9150620972045170425880) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899919622172) (lf 129751768203276) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16846282987) (lf 3547567)) (node (node (lf 106113677910169) (lf 810743597954924590) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630403) (lf 9445804903823055896596) (lf 1630403) (lf 1630403)) (lf 8389599349) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (node (lf 15369347241) (lf 9372081013107238862932) (lf 15369347241) (lf 15369347241)) (node (lf 1630405) (lf 1062934181703286810) (lf 1630405) (lf 1630405)) (lf 9298276040562678857908)) (node (node (lf 147337511141389) (lf 1135032463510175844) (lf 147337511141389) (lf 147337511141389)) (node (lf 104465350049934) (lf 13154803780) (lf 104465350049934) (lf 104465350049934)) (node (lf 8255135771) (lf 8560289157077627813956) (lf 8255135771) (lf 8255135771)) (lf 140204578824415)) (node (node (lf 14429642899) (lf 105565599039546) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 8560289124092278980616) (lf 8120639513) (lf 8120639513)) (lf 108203214782563847118798886) (lf 3490073)) (node (node (lf 103914654638229) (lf 9297942725255005323292) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808194401697964) (lf 8560172033800502018062) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1135037413930598572) (lf 3178845))) (node (node (node (lf 1089541) (lf 1597552) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 98415418245128) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 108862389141536) (lf 1794187) (lf 1794187)) (lf 9445854497302812360888)) (node (node (lf 783713206178758790) (lf 95667980976156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1369155863667114024) (lf 15972810803) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 69825364418591) (lf 127558247841886) (lf 69825364418591) (lf 69825364418591)) (lf 70926889525313)) (node (node (lf 720660063086346376) (lf 15301738596) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341787) (lf 9445399575458545303564) (lf 4228341787) (lf 4228341787)) (lf 66527500754985) (lf 3260715)) (node (node (lf 52228882915343) (lf 1134992876326748188) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 7305631310497920057364) (lf 12819325103) (lf 12819325103)) (lf 139654017630382) (lf 3457383))) (node (node (node (lf 1105927) (lf 85771236016156) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 135799082024972) (lf 15637881001) (lf 15637881001)) (node (lf 8043744303020015894674) (lf 1153009474127757344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816699)) (node (node (lf 46732801155093) (lf 139648580960286) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058197) (lf 76974940848136) (lf 12685058197) (lf 12685058197)) (lf 7181475939) (lf 3227907)) (node (node (lf 6862900449933387776138) (lf 8486258962213521129496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860077) (lf 846753701934104588) (lf 68723570860077) (lf 68723570860077)) (lf 1925227) (lf 3391803)) (node (node (lf 8191210140627843104918) (lf 1144006672785473576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744801) (lf 127553281785876) (lf 141300197744801) (lf 141300197744801)) (lf 2007251) (lf 3359091))) (node (node (node (lf 22541666164743) (lf 107213927350316) (lf 22541666164743) (lf 22541666164743)) (node (lf 7315365933) (lf 12013748250) (lf 7315365933) (lf 7315365933)) (node (lf 12618104422856248672278) (lf 140750105870396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224719085)) (node (node (lf 117108525670533) (lf 117659287601196) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564839) (lf 87970057289736) (lf 1564839) (lf 1564839)) (lf 15638241507) (lf 3260685)) (node (node (lf 33537319477269) (lf 6862945485923151052828) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399665309) (lf 1062926485121892364) (lf 103916399665309) (lf 103916399665309)) (lf 68727060930661) (lf 3260741)) (node (node (lf 10805813401) (lf 7084387492795500675124) (lf 10805813401) (lf 10805813401)) (node (lf 1459221260487139394) (lf 8707583863400931000346) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 8389566565) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 12080734260) (lf 1597573) (lf 1597573)) (node (lf 15369412781) (lf 1117019159479058534) (lf 15369412781) (lf 15369412781)) (node (lf 1613961) (lf 7231970441589584003104) (lf 1613961) (lf 1613961)) (lf 974935)) (node (node (lf 94567463469188) (lf 138551552344176) (lf 94567463469188) (lf 94567463469188)) (node (lf 3154485289) (lf 135802840121412) (lf 3154485289) (lf 3154485289)) (node (lf 14698569883) (lf 122059079008326) (lf 14698569883) (lf 14698569883)) (lf 9445881521099733975230)) (node (node (lf 13745439023113) (lf 116561118134336) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 8781713103371979554824) (lf 16711622837) (lf 16711622837)) (lf 131407143526599) (lf 3293467)) (node (node (lf 720662262378037388) (lf 8412553052910864777244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564735) (lf 122055320911886) (lf 1564735) (lf 1564735)) (lf 69826572574823) (lf 3293533))) (node (node (node (lf 1409392645) (lf 16913031292) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 1153019920025387016) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 8707755003485306273824) (lf 7449731143) (lf 7449731143)) (lf 2056315)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (node (lf 417811) (lf 17180917811) (lf 417811) (lf 417811)) (node (lf 14967070879) (lf 129757942218856) (lf 14967070879) (lf 14967070879)) (lf 17249067261)) (node (node (lf 828750302635262088) (lf 16643981424) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1126004373065261234) (lf 7305604284502109274124) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 66528037642281) (lf 3211569)) (node (node (lf 122606352326811) (lf 7822194198753371848744) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325167) (lf 8560009907512451268628) (lf 17114325167) (lf 17114325167)) (lf 7584211053) (lf 3195245))) (node (node (node (lf 4764803079) (lf 774706006654812190) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966160048162) (lf 9529876494) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 51132995510293) (lf 9445795903220870905888) (lf 51132995510293) (lf 51132995510293)) (lf 2072701)) (node (node (lf 83418980840616371454885892) (lf 105564391079976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424759956) (lf 8190993954647226564616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15772475619) (lf 3326211)) (node (node (lf 1286173) (lf 9150395792063801491480) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 8560172032700990390284) (lf 68723839311925) (lf 68723839311925)) (lf 7449960547) (lf 3195197)) (node (node (lf 35736342749209) (lf 783720900679024684) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305118368) (lf 1044916484390486036) (lf 869299194305118368) (lf 869299194305118368)) (lf 2023635) (lf 3506547))) (node (node (node (lf 1188972293469052934) (lf 1035935128759353396) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15906349229) (lf 1112496870838009888) (lf 15906349229) (lf 15906349229)) (node (lf 1108007568553951382) (lf 891820484533469252) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153060609606975724)) (node (node (lf 7822230220957885309074) (lf 136350985551916) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023591) (lf 107761266884616) (lf 2023591) (lf 2023591)) (lf 134706081112293) (lf 3211535)) (node (node (lf 51131384602653) (lf 9150341751067296202780) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021021) (lf 9445777877827245113356) (lf 139100906021021) (lf 139100906021021)) (lf 13429788193594314408036) (lf 3211591)) (node (node (lf 1335331) (lf 9298023806540972556346) (lf 1335331) (lf 1335331)) (node (lf 15369674949) (lf 107762474844186) (lf 15369674949) (lf 15369674949)) (lf 7852564533) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p26961 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x217c43044718c4211c26cac6f51b2701f46b4c7e30dd118f6310863c90c70a5c12185b090bf217c12d88628ff735a43fd4d918dfe1efe3f987be9a1b18846864d75811e02346ba4d539aa60b326c7c32b1a1936360cf884486770aec19d4d8b85da0ba40e94d898ed21ff63fe87fa9b0f124c0db81449b0b0be41f24d83817a05126c0c6ff0ee71fcc3b94d7f828a35f667286f09af335e404944718aa611c26bdc44b090135e61fc8d778df61d9c3bd4d75877a0a5c17e81d29ae71e043f187009a930ef414b4bab82e22eaa1bcc08f06f235226b8c82710721abc4204d6f847614926b5c3b11ad513d627a85ea9adb07641664d6b846e0a5a6b0c619061635823c8c5e30d011d4e1df85b28e4718642f98cdd0c5e35a43c841b983720b943a987229ac706145a148678776358a166c2b90599214e311864b0d351fbe42986b910ad04a63f78128870b0b041c283190c1e0b7a432c8650d72219a3a7c2e50c5e1d3c6b4c7fd0fc9359e41e86b5104d3596047808d098a07526b1c08f0586195c1a1476d8eda1fa63f587e88fdf1b843f747d7811e0b0c3eb4d618c5e0b2c0ecc7490fcd07560ea82f903b1357e0b68b389abb078c6adc6f31ab31fcc3934ba9975205c45e34d57982a2dd40b18c508faf0ebc19e47b78f2a1f543db46378c42182418f86368dc71b8c3eb85ce8e27352c38947158e921c526aac4db0a49354e3b587498ff21d226a8c6570d3d353e371874f05c91ec63fe87b099fb049c1728cfd0e251c5e0b8816317751b8637087169a9b09cc2ae85829a971ff43c8429d8c961a7214dc29b05ee0a72123c205048d1c463bb86878f9e1c42341c6870ba61a0a6a4c2c30ca20d026a3c6210c0a34c26a2c2c30679289e3108a269a8718343424d2d8c4234b21f3c625047e1384291413f8ba6178c2364137827e0bb409b43e387ce0ba41f14a278652181c31d4a25941628943558a269a8318442874d3f8d8a0ed434f4d3d864e096269dc04d04c906560ca8d369a7303c469bc08b009602723ddc7790a821b7636e87ba813f022c140804d013d1f063e087758fc61dd23a9c7eb0ea534d6045804f013d11c6194863c88d711ac2eb84709a67174c2f184689a630ca431d4d2f865618f2696c32b0c75339e04680b299bf181431a49c1812a1b6615986d38de61fcc39f42658116027a068c7f10e6100ae1328cc719be07fc2ae802b050e097c39887350da61b6437286f10e7a1dc43de86d713822c446968ca707d6017c6978cc3083a323401e83f9002a116402f8265198e337c017801d00f6025408e80d116e62f74673820d020134be5888265198e337c2e4824f056534b61328cc7082e10646468cc31a570fa4275803d07f527061328cc719be108420f8cc3191a1b6e2e489f280570994663855d19be07fc015802513822c44210841f198632342e489f30db61ef24e0c9c11a5600e46738b728db71b4c36d4d2b938209946638cdf19ce2dcc04a86f10da634b24e0c265198e157466f802f003a08344e08419083a10846538c8d16220fac02f803d1a5a1b4c37286f10eba1dc4695807d00f602541fc83fb055e04745b984590aee040413e8bdd18ee035406b83709a5b0994663855d19be07fc01580250db71cc436d825e9a5700f437887bd0b0602545b9827d1a5331dc3368cb493e713ac2c049c184ca331c66185c9041e00ac01289c11622107c05989f3191927061328cc7198617240158033005e009410a824f0db6270268ec12317b927ce2758ba7051227ca67ac1870cda025c679c4ab19d31bdc560c7cf0f391df60d6873380c6110405346db851233ca132cac1158a1b6c20b841d04ca332469482070ace1ccc019801d0a4a142c2d884050b221954306844d0bd51cce11f823d0b651b5630585ea84cb1b6c20b8ca7087e107c588805f07d610746618513081a1dfc36a87330efa1b4c3cb81ff006600742b18ce916e633d412f826504ce0cbc28584050b26166422c84350cbe32d468e84ae99d3158c0ff8ce919ea097a39cc6dd0e7134a6019802b1a4f159c21d4d2587f6341668287749a4712642f546db8db6323268ec02f0056057c0b8815b18251b6e68e8b73008207fc019802b04d6348c107827f18ee025437886f70da61b6c398879d1a1e33242b3843b0b22197c2428cb5030e12aa691cd1d16e609ac02080951a3a2dcc135804107d207fc37886f50da61b6439887751a1e0fec6648d2189ca347e2b385929a3b00ac00e8281013d346e3f987329a33018c68bc28f015134560548ce199c21cca689c49d0875344602f807c9a1f158c145825e9a1b180c31c4d0b86460f92684c4770b9e1e4c683c7f90fb1341636c86f50129340e3f8877c9a0316fc2c04cff8aba160267ec7fd0e9d33ee09181e299f31cc43f886f099ef018c0544cf580560094143829119e702cc5d34cf18082025266dc3c10c96336a677c42704bd33b63788ceb8fe21bf2674c26719cf00ac00e809e99cb1fc438c4ce38e3633863f986fe99bf099c015801d04e6027c5b942e38f8a1e9c37c42e185c20b8c1e94cdd889211da66dc623098a1afc34f40ed81c603b401a4a1f8c4a08ec181420b8416086c01a49d3848614a24e8c9d3143e14ec4e849d38a5a14c44e94cd98a5a13542784cd789aa145a10ac209042a00d2314c6190c51257e183830f12bd) (q (ReplayFast.packedGroup 6 0x33760c48cdc89fb13f428685ea9cbf117c1fe4e4b80a2392a72ec4870dbd396e672848d0292004436f4df1891a37c272cc5130819395e2068e558b52394e3e887829ca303140ac4e4f8072024a70bc12f1c2d1f6e24987da9bc701640534da384f236ea6bfc12b02620c0a28dc4f70a36138a6b0c0590151349603780b699bb031407e4cd78aba0a2413047f98cae0eec19f47f7851e33da3f9c1b71b0e1fc600480a68fd7156414785aa8fc701bc05847e180b21bc467580a88fbf02a4005825e8f770fa43dd47dd808234923edc03f1afd1c361f4870c8fb317d46b047d58c3a368a38bc1690e2d1eae30e8cd68a33187428c45178c3a145a1fcc3e907f10ff61f483fc87ef0fa41fb43fb87d20fea23bc61f08ed1e1e30f8cdc8c5b1864316462b8c3218aa317c6190c5d11e630f84788d1f186c347468d8c361a32204c3eb0811103e1f5840e881b0fac20642cb85720b2a167c2b9059d102e1f5840a8edf0b0c6f1475b8ede1d6a3b3c7eb0f0d00563b380148ecb1d9c3b2473b8ece1cea390c7670e411c1e3b387068ea31fcc3a8478f8f561e3a3d7c7d50f5d1f263fc87d881831fe406047ad8ff21fda3d3c7f90f591d5e3fc87568ec71e9c3b146d78fc61b5a3c0c7e30f011b7e3f886de8da31fc436847a38fe21f223c5c7f10f45173e3f085ce8f131f7c2e747878fb6173a3c2c7dd0b9d10be3c4842e8ea31e1c21747098f1610ba36fc785085d0b963a882e481831c2406040158dbe005236bc6d700291b4636880149c9b0fa4275803d1c85367e0c5809c99ef110467b4d8f8c42363a6cdc3ab1b3535be3128d6e9aab114c6cf429d8c460a726a3c6251aa934fe3118d3e9a5f18846974cdf8c42337a698c6211a61055e047815682b7023c0ad415d811e057220ac3ef082902de04680b68d37188c34d495f8622257a1a1c2c306850d0616183408d47188c351469d8c461a720acc08f02b1115e1f884568143022c050409b8116026a31dc6210c7518d631086348d43188c35040cd858e033216fc2c105bd1496312852493a718944e945298c4a14a2290c6250a41148e31285228a4f189429344e387e6138a202c3ed080902c604680b0813b022c04e447d8c4e11f223fc62708fd120e31384828f9f153c6a347a58f9e1e926bfc169017a35fc04c4e4b860604c416a80fa9c931dcc37347d18f4e1f42723c68b0b55019e0338069060539162ac85aa9c870fec720c7c10b011bbe3b386ee9c7f1bcc0494e3d8cda12aa71dc05f1b69341e17285cf1a0e1d426fdc737054e37ea39bc4250e6d08b612b8302844b08b400e8224816702340368293016538e630586849c6f11342514e35838e0c0a719c1a3116938c639c871e8eab0b943b787548e371fcc38d472b83ce01fc375c6eb0e5538be01781009ab30c841ef479983ce35643cc4e2d850a08b26ffc08d093a072c6ff4bf197e22d1c59d816716ad2fc65f8816302fa2ff25f8cc2502e22fc2715c24f00fd38a637386f38fe61bca713c3d1124938961e886651251388e01c8e049c430f4463b4dbd811e36f23cec79d0f9e1dda6ffcdff02b1387e32a869e9c3b19b42c146d38072093c04a86d3056d36de01c8db69c371b4c15a4e1989ca08a270bc04701111a5634a82950b6937661f188ba97eb022c6ec4b39967205ec0b2817f16852ce65fa818702e62ce25facb4d02de2fd2704c427084a19b47044e158cd232c2709c66d125138461e482b49c1f0f2c1b747b58fd61ed23a2c7670e89380600b8e009c1b052400782629c1718cc1814e099b8a160a703c6330d9d38161278d108fb31f642e74dfb884a37ea701c025044d380601282229bff008c0584dfd850e06a405a4dfb86de051c672875c9bf313942c046eb8f9e1baa386c04109d63492040c7f30e1901fe040800100fd37de17c83de9beb0adc374c6e90fc61d026f9c6f71b9e079a387c7e30e1d37c605e81488e331c643f887709bdf08dc14c433f85860cfa6f6c7190fe21c92397c7670e5d35ee3138d7a9bd715bc2b685ea816b023405a4dc38792079239bcdc306661cdc38e81469bd309241144de784520b541814de58baa17843424de38ca20cfa6f0c3f30bd5377e14482b48ebf1fcc3af4ddd86460f7a6e1c4271b85376e06887bc9b0710946c14dd9809a02726ebc06519cd37561338d3a9ba71f0c1b787618f9e1d8237dc7670df5374608e807a9b9f1f3c3954dcd8e7e0ad2398c7310fe21cf26e5c7f30f3137263da87eb1001120631384809b8f0ccc48e4dc58f862b042554dc3866609826e0c17f095536fe0468065016136f6062849d02b136ee01c80949b73189c31184c88f771eec1fd4db781261bc437987f10fe61c643738145001201f26dac03900f936ce0b18da7017a35fa38ec7cf0e3919ce33986790bd536c614b85b89b5f36a404a4dad8cda09ec0c3858305c6025a1eec7c50f3d0f5e1eb83dd060536ae16382c5006936a61718582938300e412789c08e871e9c3a14d79808235e26d3c03f02ea024a6d2c1c103860c0a6d1c23119ad1f163d387c49b430c9c09e4d9f822e11fa6a8c6230776354234fc6230d3d0cf6161837505be0cf4028820d018a00d26cec32904b1366e320861b0d52168c3464861858621826ccc07b0dfb1bf43f886e49b2f359c41c478d8f1a10ba430c3b9067918e6310863890bf) (ReplayFast.packedGroup 6 0x16427a2c5f51e8926c629b89b08dd31ba41584ff7808234141fc4ff5886a3fce31286230b613fc602c807c9fdf014407d4fed818603ea752c03d1d491f761f487dc9fd710c421b82f500e636aa7f4c2b51eee33da7f3cef31b0f338c6c34f6980a203fc07e82c11ed13f9637880949fc7072c6df4fe184f216fc2c147f18fe205127efc1831f723f7667484a89fb71dcc75b4fd987920ac27ebc06308193f561de82989e6305847984fd380823e327e8cac1095d3f3e34584ba9f9b006c04e4da99b5202626f8c0630815037e6f880df06a612b27e5c66d09593a5e2468e969f931e7425647658eca1e827e3c3330f1a1cec1304fc587f23f0e3ce84a89f8306ec0584fbf837636fa7dec26b04b93eee2ae82629f7300fc0c180929f6f017c2054fb582e2360e02080928e17048c0b080bd01b61c2c6758ce51b053ece350869b05d2174c31c4d318aa634c27d8c5f10c5134fe12185228983192c2608d3e9f5f00d46d5823d06051936326864f08750eae1d5868c9f5b005c012822a83870a540e180b49f570a2c1304fa980de339a7d3c6ab1f4b0e941e94fa381ae049a1d1c3a30edb1ad4188862d0eda0f4a7d0c5670b293e7e325869e9ed7121c25546dd836e124c7b580a68a83144c2a086dd0f053e761e086a29f37155c32f85949f331b7c3de85829f2f159c2c84f3b9e7639427cac4350b253be601d8ef89f27119c7334f91831e39427c7c0391f1b05f40494e939d261b927c5c171091a12a27c4c42f1582129a0dfc189037e39427c3c6210aa93b9e24e8ee69f0b0e141124f83838a02c27c0cced1cf93dfe0d680a69efb017c72cc0391cb13dee24687509ef300fc04a4f7799d61cf27bac445036a02aa721c3e909d617247214f7399d61cca7b8c7390e0a02927b7c26d088234527b6c5670b693dae383878c9b0300f42208de31b020fea6dec1cb1b793da606183029d4f3a9c0a44f67867e196421d4f6585163d32726c5c91c993d8e08e81009e9b15743c687210e763d32796c26d1e593d86377807c839f073c0584f5f801201e27aec71b1a363d367a6814489f3126c24c84f89eb71f143844f598aba1b7a7abc55d0ea1264e14d89929eab0a3c0554f538aba09b412f4f5185123d3e2ae825e9e933d241fc4f4d801e097a68bc4471a2d3d2e22f8eb71e931e747504f478cca12ba7a2c30b0c553d0e17e82989e831ddc3bd86870dde3cfe06d800900f5195e05e8ec88777195c1dd869c9e7b01640218ef91c923ada79dc3b902b53ade0218eb69e7304fc2b84f378942127c27cc4f90a0e17aa79ac05f00761e3c74c8ef89e673a8478487070f41360e02c8d829e6300ec02c8ef90dce1b9438d8ceb1b053cbe08d84829a0315646804f2d8aba1b6a795c4931e53110c36f4f27863a0b7a792ceef01313c8e149829506053c863788d030df21ce43c7800b1a1d3c7e0e781d10605114e22984809e3b0a1c6734f1b818a056a78cc43b02b6196419f4e4f8dce1bcc7274f17842200d23adc7470595173e19d875b0b9d3c5617481d69d9306bc24981449cb305d47648ef888ef1034207843d08ed38d6035806d060513f602a84a1093e13f4202478f887e396224bc1c91c69125624a849708c61e263c787889e2712340d68e9102893c4601282289e1f0fbc6934f0d9b9e1c0a784c4451e113c2e09b88a29b0706b46c180a69e1306d40534f0780c611040d681631e0b029c67680929e070f444794f018ace344e0478d129dff016403d4efd808213ac77dceef01253be6091807a9a0f10346b980a68673011404e4337866e0ce46834ef79aee397a77ac6870ded3b5e3048ed69ddb3bb467b4ef3888a06dc0554ef181f6185407e4eef9aee0fea776c6ff1dd71bcc04a4ee98ad615a42f54ee7837e0562772c0bd02d2361a06ec02f0172088c16480dc9dc7103414385110b653b8613585631b761bec3c64edf84d636ea76ec4e507f53b6e1f6843a9db3092403e4ec3888a3b0a76bc31f0c713b560638456820b10346b98cf681ff041400d80fe9da7162421d4ed1893e17aa767c7b30f4e13c2766c1bb1ced3b2e0288227005e03f23b7c3b70edd3b1e7638e229d9338a40494ec79c5236ea762c18308be35e2761c1b7014d3b063788ead99d63ab275fc45f01b539b60d48e6c9d7b16a43e587cd1a361e046878ebb801610323efc6f90de21ce467587de9d7333e46874eb788be0fe275acead0dfe1bcc04b4eb38cbe1642758c6f1013113fe02a850b080913d627f84f49d5f170c4e0478589e21ebc3c24ead851233da755c0b11d5301ac1814e7d888e39f2753c71d085d3a96127807d1c920fe2751c48d02913a8624384a89d3f1bec0494e9d9a061dc271fce3f0efd3a6e30686809d33340c3724e8380863a0a74bc0bd02da051274ac303022b045408c80349d2733ac0534e918e3a1c0c0534e8f8cca172c2c34e8d8ee2123436f4e8b8caa17aa744c6650b96160a743c2891d0a1bfc0544e859a36157414487510026097a68ac2891a2a335a740ce8104bd3a0e2c087c11cbd3a0639d878c9cff013c04e4e7d80b2345a28dc2070a3539ee3e487b29cf314ec03e4e778312394273ac3d30eae1daa739c6f1012d39c62a986ce9cdf121c3c64e6d850e02da735c205006939a624681469ccf11942f54e65830600fc04c4e6380a61012730c42d0955))) (q (q (ReplayFast.packedGroup 6 0x10e42ca8385072241c416d476d811602340108b23011e1db45a047d7811600840478b41011a2c8c16b876d86ee2d523b0c3bf1f3d1c7624690431afa025a304c8470a7e216a267c1b5181512de01c80591c9e01f21c1c4e51df50c7e304831e83a7074c0a2431f863e18ea1bcc4410e390c3e3b086f685b71fbc42d4021861e023401082db171a09bc19988151046084c1bc881085b70b6c404838d04d620520e9c425014d008616d8809061e074c00c802104d620541c6821301120ddc57d803901321bc467587f318de0a2405281ad099a308a1bcc08f0fae35141db8827054620621bbc33310461f5c1bc8827096e20f2187c2db011e0c3c133827304de303c5fd837705b20b446098639101220e41c883831acd12de047834d104635141db828910310c3e04782db101220541c6808b034607e416d8809011e022c1c681a318122fec413830f107a19a41a68c13104607b426788671a8a0d044068c0b10820be42f184b708fe20b2187c2db1012023c045838d034a0b54307808f05b620241c6808b0346134431c8c130d02192c6b842db83a6023c00c802902be21144328c090306061c5d68bfb1de20b6c1698807102a0e3c1c08375107a1db441388230c720c3c1d086470d4a39d419d486582e241cc0b7906c909721145f98171188921160b1817d18111db6413883d102a20e42f783750eda0e8441147178e2e2eb40ba8bf286ef10e433d859485b709bc43241d386ee03bc047808b03a62d0416d907717e50b6e0f882da83a70b6c04581d320ea07c45a541d385b6023c046810f03ba074c1bb80ef077a0f0442281631011211621c808b011a2c8c5b4816710960a442da8b7085b70ddc077808b011a21a483c82db164606b4422816505ae2d5216dd07905b621a41bb80ef011a058c837884510be132c5ce8ba720fa2174334907aa0fb0ddc077808d06f2213c199907b85ae2e3283cc2db10d20ddc0458b4b20f605bc83c507b85b621a41bb80ef011a211442f84cb188a313c83d885d0cd241e283dc37701de0de4427833320f30b5c6114869811e022c5a082db17e60ddc077886917f605ec4045077981205f4404486985ae0dda16dc37701de023c04582db16823024404818710cb0b5c5fd42db86ee022c83a8b6920ee05cc5aa82db011a2c8c18e84d1099a07ec5b9863916d606dc4328868a0ef0ddc0778808a0eb0ddc077880902de05c4836c2d718d90dde0479075175a41b41bb8c090306202283ad06d06ee2024839c16902e22f4a837c163035a2112836c08f011607dc0cf485f90be2e2c0d78b9e90bf06dc0d68c4686ef0c74047808b011a2cbc5918b4120da41bc09c8b4b05f20bf40878161035a21141bb838d052e217a837c08b011e2d04597906f20e305b45b4506f83ee2022836c08b011e2d04597831d05be2d542e9833302d60d0442781f7033941ae13980989d6b09ac75a4f1187de0fc478850698d7a3432833c023016135ce6b9878e8f531c1c3d44e31891a0ccc8248e311f5541962388d2f0111418e1c383e2a0c302ac7bb82b48d770f2c33486baa0bf05f404b430d85660c3415a40bf817e041c0a2405d80b6017282ec2d104ae088a82dc18f1a6d415e73e828f20ad26162228984a0b30a2482090579eee0aca828c04d20a14156026905384fa09926fec48d066641240078dfca0a309f404d504f82460f240f3442b879610aa7d5c5631f554136031878e9cb70ccc2b18e5a9d273a4c03d4e77818a39dc24f904b9de211a407e4e03802e380a72ac43f1caa10323e9c73b0fa53a6626d85209a230114132471f80be344474c878e8db31b6404b442b8cd20dba214c429002210ac82483330e3e1ce41315049866605cc0a450478332026a822c2d7044536f60c88dbca08705c40a25041851202a281fc50909f617aa81ec24909ca089281dc1ed0fc540de1189036a073014416b82291c9700bc16282051c9540de26a8518a06b06d44f04fbb8aba3932771c26b012915862ac85610f091c760318ceb1a063b8c054470985b217aa217c55d04e20ccc21787090e3a1ce40a4800f1f7540ce14180a0a06312340b381449c7b05fc2438e3c9bfb339406881471bfa0972817c04107f139ee26a84eb0ab639ec3d5440d80be1032816c26b05122702815c279012940a61fc879d094d409e3bc87c50afd409608d847ea047140c2cc502182fa3a7e2558e9f0f41407e0658456a03b3f7404c501b8c1a11b20e2c1c50fc5406633d8598a02f05f480acfdd012d3e8e1848fa2a0270c2c31650118fe61bc2807c1cb02b940360278404a017017c03d405d80ba353a804c43f0815401e017801d020138be0288e2f0455118e2248462a00b0cfc0ad500387de10ea3a7c53d04961d3a800c1631b053c4608984809be30be4174813c9bc71e9c3f349ed802e3c424f4c1d9059d279e028810113c700bc1144987888237c245cc8a31172035c45e4985836e378a1b2c60d0cfd0d8602a840486ab0d841b2835513ed0d464c3834b130a0d1c4c4434b930e0d2c1a889e293c30164749807c930f261c4f0835d13cd279680089ed13ca0d1c4f45001a002279c1a989e2a0030d341af89e09fff044408680349b3301646cc80a88fe7339467584450fe53ff627583fa9df7010477d40a580b20292056c063088202b27fdc98d131615dc4c74ff9886a) (ReplayFast.packedGroup 6 0xa72885cd5508293d061d882989d4f0fec3e085849bdb15643eb479982ca3a9c6f690ba8e5738f40bf87988dd7047439541e78dd6079a684c45d08b6342275fc03d02463adc22f81791e811c4675b87111d7d442613b91078cda42d2350c92512860ed43505105823a440e12489e69bfb05cc6fe5101a00e088a87fc55d10713f4675b845f02f23f443bb50fd8cb20d0287dc1651d4f0ccc75350f988be311287bcc450cda308a87ac0c503ad43ce10384e2a1e315741368582a1cf0f2487350ef83c225f2876c45913cd43ae19981651339432e1258ece9ba7013486547898796374a231c4490f12118a874c5590b05439e145826905693c6e0c78f1a9d9f13547678516a1cb0b544f350e38f921ecc3ea50e185ae279a86fc24f16f93d8e0f180b91ec5437634286ce9bb717246ed50c58266431286dc38d04513d0e17c8f42a1b303447a950d787660e1c1ef50d585162422869c35f03b1434616082c50451432e13e90caa19f000c81850cd8fda1ebc27850a98a2642a2865c19b0135179e16082c50bb2179c287822884a309541288302a19306440ad50c7821e0c0a862c2d51fdd384613b8e10a187340c3c750bb835e42ea6edc4eb0aba09b46ed80051c8143062468173085d376e7968ddb1ea542fe1db8298a153158c85450bd805e088a85dc1651b8542e614a8d249d7f059c01e8123017a3afa70ec2771c39419e0e5906702b933fe1368cfea16f0a1c7d445ab851616aa85ac5590b7e3e626e9c2770b96199c6e98582a1670f440f250b190721e5c71e422d84a608b2064c0c902b9147628e8246a15f1efc39f4ea182f23a82506c68b141942b606281911fdd3a8622f8ea09d57127475550ab85ae04e27eac7e31faa3ea2854c28b0b51429e1d983dea14b063c40a50a387a20ada850c17b03c9427e1e681e4a13b023403280491b553c5e032806f084508861108f16a1370b04162822a9db3015c76c8e028197057416380cb1dd142660d38eab0345425e0208171212642566748098839f01ac0e75093891a05c42555091816e008c0ae4bbb8c4a189c037841497672eec0c3818317652eee612818117753f0e22f8fc31d6d423e04c8d7707f14236246848715e11c6675b87191d2d422e553845f14d5359e6b38eb6a11331440c18bbea10f05f47505085887e3eda841c4930dbd3ca624385631e51420637a8d690de2340c21e8e3b0a62103283fc05f0f1d3a9e24981af028d33e67538cf914bd3c76272859099f301041f482bd057e33e413380950de21b4402b86f90e720aec78e825c86db072c058430f81320c3c1b6507d86860edc6734cf999f241e6272804120f133e667c85570b2541ee062819100a20b5c0814ed189423b4283cc3fb0ef61bec771507780823b8a67cc2bb057a01041358cf91dc53aae062815c9b4b36947555075882a108a839c397029e0e727c3c6251f0d391e2218e469447144c2e0868b144541260878138a06b0b5c1124e77831239da72dc1731cb51b7622286dc9e27059c7894d1584da3452742c26d1d0938c61348e308e3b05c438e4355888a40d21a5c35506950e8e2f783a29edf018c7b747eb8b7e1faa73ac03b1ce9076618581d89fd712348244429802610a27ddc26d1f751c2e01d870a9d8b0bcc7f54e5f87d23b12060c2bf0181335e1368cd68fb3010c72f42b985721f622d0c52d0b4110e61d284389faf11047eb50378a6240da3eac5310fa9390672083faa0e31b1c6c7451b8ada146a6aac6271aa941be15d82bd0ac6098a4a4c94712561ad44a44cf999f2098a836c10f03b53a9e0208ea719f23b8a822c3d10569410e2df85a8a0271ef42c24fbd88b233727b0c56704fe164a66ec047025e33723a9c7530b613c9e02890449def010477b8fb89d4f0aec15e82891f7935e61f48d789ceb0afc15c80d982460362735c5c90b01393e0bc8f4a9bc30a0c1324d73890e3f7a68cc063088235cc68c4d7d9b7e3f546eb4d71834e22d26b3cd771cc934c6072803499df11647fb4bf180b23c2259cc2790e1921a61f88de090cf093c23e8d2a90cb06a4058465782c2195a422c6070c6921061bc86e4907b00e47118e29205520e61f58487087a1b7a416c4c50d3d06fe24e81be904f3a6c2c848238096026a40fc28919de410223ecf610ef5112e225847c8faf121c794437d86fa1dba0ecc7d703b23d1240cc3330ac63a9a40ac0c502ad01c61f780711cd520462d7843a901b2ce45f848078c2a03d479345a1846616843d547f3862a18aa3f7c6071a611f5e2fa82ca8d931b241928d0c8edb03bc09c419d81de0672347c5f520251906301863488731aac1c8c6410d1d0dde1cc83b706850b6e1db85b48053022c5b8808f182200a40b88cb28053022c5b88cb304d6022c5b8808f182212340148c4d20be405437b84591b9e0b6a014c08f1822022c5b88021003200a4659848d103e20240fb880706ee116406b810117b50dde80a8fdf04de2f6c0cb8c7485b7023c608808d174a022c5b88021003200a40d68db303c63d8c5ed414981a23394130825d085a003c0a4402185b60d14045808f00422d04046837716450b6e16d8391011600845aa838d10290e46404808b00421f5c597808f070b41c45a042db8116008416d826d16dd0b6e3b682670872165433d8ed70042022c5b9876d0fae2cbc133808f1682)) (q (ReplayFast.packedGroup 6 0xa042c947318b861cc272ac513051639528a4c5b10ea6387a7f0c5591fc1428e2e690a2a27b17942ea846c9eab337c4228e62942f171c4a04a15888e3d52509c27322790fde275855907d21efc3b9875107ee4522502c66522f9280e1748296940328045018a050d6e285a501c6a90d62280a500ca1314021aac50a51cf88be060c7ee8e64a39b0abc46c51cb91fa24042bb88f8a36704bc0cb81fc99e7060c6798e649ca7413472991b2a393170c2898a10a36716ec2898559087e16a286dcd410c2217942344a29a1b6089a512d0890531283e4cc835104a125264a48a0f144a28a48d94a0f8d5a1ac43548a0e94531ae435786b51451471e65a8c8d08be2f728b3c04122ce02628e2c0471ced3dde1448f772081041e0838efe89bf16b412184dea3871bec7c651c189ca40327e5c1851f95448613c82892241386e145826b23520f4470d51bf8e860ad28dec35303b146ee0c98dfea3730db40e59067217f01b485f80b4a29715642df8e1ca26f181c31d50e389ca398a869c67b1f41431613c905f0df21bdc3e28ac11d1210b489b505184da0a2474490af0cdd401626b85750c861e12730c039013113860c99050882308fc2708524822739842c240858226104409e84530a4a020c042823f0069267635a90d2859f0c2406b82ce9337187426a90e280cf11ac06290c5011e26641a88d330092019c4cd80f5025a0c0c1288205045200d43088868933711ac0628d331de242b4234844d200926662e8914a86a317a42ec846886970d441a5899d13320d244cd499d86b60d3c4ce51b780a20b5c11551b5821e04440584b3b96ae2cac0b68b3aa3671a9c49444e38ad2138a844cce7077a02c2599cb3321122d3a599cb3316ea05d45ef4b3382f205f459951b1897a10ea8d7c50b00aa089a8d6c171012546ae47388df054e236a8d4c26b20bd3836390873b1c19469e16182c7037606240ab51a58bb217a416082c708d2040a8d1c0051a1d33f61358cfca067066481951a183160ce28cfc2f305ce096416282c10a1608a2398cd0f05161cc4159519d84fe0e5a7bbcf770561466e0a881a2a33301648204a4784d609a4523518f80aa09fc8c75197808a37828cac3c91051464e486891706a624a28c8cf771c213dce7b986f0a31f0b14160850b0455419e24e9066a31b0b9c17a813ca31704f407d5189817a3c4a8c3c0fd063a040a758c26f1d6145be0b18aeca2a31bc47e94e5b99ca09c48b78e5a8a4701bc1b644df89be148a861c17916b927ce8a889f30002430c3de5185818a068a3c1c163180116962d28782a307072c05a5167a2ce1bd28c0c03900f638a47bc4335865e0572198c1af0fb50b96198833505c945fe24e81cb02b1432606290c89ec712340b38f62a2fb19b463b4ebb9e52453a3e6c559087e16a43e587cd1a361e0475d8f4e894b158c37c86f10e72340c12f800b0f1d0fde25283f6a2cf1dd41fe4bfd82d22ff28a9c17d22cd38660dd91528f23175c3c84ba9975205bc0c38bae951f097c1fd81ff1c312a365468a8f060543e687c8bb88b4b1f442d2517b821e075a8bcc15d02b2063419f51778baa15c2131c3230271051e64e845f179d050e0a18147001e10b41314ef980b23be21c6c38d020131ee22f8cb0984f309c0bd818718a5309e613817d18f545d617e82eb027109067d78241060545ce26b85650f0945c606a83f8a2df0ccc2124107862601646b080a7045e041a212c425084e38328b6c041030e425489fc6691ed533f62b1913e820f041c1d48cfca2d71114749516982be0e0a8b3c163182d4596629817117ed40c60d690309f9f111c24981b71f9d12e634584b88c733b5c31c86050451458e1da85b4a2c333841304eeb80823baa3d6c2c70f59457e0c88e50a27f010489f515d85820b1411151599f0e45626f3c05121a200940358de6a2b7132c6615159a24e08a28abc4cb193d4556084807aa24f0b04893451d80da147286ec5d10bb6188c86e5153831a07f28a8c55909d616ec7204eb19e52061c75850e98cce43a28a7c7971ed535de7328d770fb1453679487bc9d1b3a3475b514b8bbe11a28a4c5590b7615fa749c0591d2500be1698302803b00bc00e8102a28f0b041618394a28b03447a750e98b7a43a28a1c181013145061398cf0a27f111c89ec2910fbf1f7c04a513b9da2057272ec4451cb9448604a86f90de21ce4675912101513a9e2728ea6a273129436f4149866605bc0a48eb08a0b141427b85eaa26f05f47b1c66509553b2676481af1ec542b616b90ac81bb006c06e50ed89ca43b281cc197207140de81b84390b4d44d621a84571bd544ce0be8f6aa2630ccc0a449f38ab216ec4f94495891a12527fec0411ff93f2e22f84871f9543d606190f4a25f10f4841512d849e1c7a822c3f3040e00d23d6c2c1020119be2e5904485cb19bc3d682e4a257090c2934ec982c63b22894c7fb0d1915862af8560a24f0c64181512589ca1f72891cfa904863f5288dd11b1b3d44860058f4e9e571564795511f818e11a23e0c32f0cbe0e622c3c5bf0ab23adc3e08e1c87bb0f742c3511d9d6e1e7488b511b802e3f0288cc0b1004603ec18c81fca22f123422f816d0951445616a80fea08f09f4823510784ee123488351138166070c16083191b494446169832ca21f1d443e5510d8cda05cc255429d8d82) (ReplayFast.packedGroup 6 0x1e0e48a834712391db60b18c188d9b286c49f465d84da277a309c0411a0a0ff22fcc49d21910b7e16f8b5c88270f9c5a490c31659058638b841316862cc40b08b4c8bbf2cf45ae816d1659168e2ef846c88af157482844138826357c594441382f2059c59343e787ce2f340ba8c2e87cf05f40c18bb4870b454c8b240e1807e0382041c083063a0e121ebc3b11f5d0e160fd90aa85bf1e0c617425b9aae30340b38171169d084622f8c0883eb117c5d6419d833a05c40b68b36833b2dec0b48be281e70e1459740e183063ee477a80e081070c7404182f7167503be41b881d054a204a041c1f50a560c7c0fa83d7010502160428a571355021604289790a5e25ea042c5370a7a269a041c1f50eda03bc0ce8c17063a020c309821105bd020e60b876d01de06740fa80f3027a14ac18e808305be1754292841b0275020e12d81f50a561db453e8bfd05f62ea47288a49100e0c740fd8083010903ce4238830810b0b74079831d0582115c822803307ce021432e43d78a56021c69e421181e614ac1088219027a351c1f780210826358a1d5c5a3075507d60fa825b83f61b2c1f141f584b61db4077819d182e2ff45d48e51149207ec1f186a50d9a22dc403839f043e17e43fd89af134a26a44d58d9b07ae07d23fdc8c5073e087c2fc88cb1b3620043f48fb1118d17e64d089bb132e26b44db89b90c92168c34688010fd23ec212dcc170eda03bc0ce825b0bf209a460b876d01de067445a46a784da31ca314c8c911961a9c46345f989ca22d4136859918e5096e3b680ef033a305c5d48a490bf2096c10c86290ff6260a12dc99f132a096c4c5462984da31cc281826b16b117e63b680ef033a305c5248a1d0432292460b876d01de06745d485f90c52260414f898e8c5318a43fdc975054a2632314c357053e25da2fcc991132e0d5c4c143d78be617e44dc41f58ff618a20cec1f5033903be07781fb07c503be3b682c117fa0bec1eb80ef1a6e314a89ac8c1118e14f44594c53863a0b045fe82fb07ae04e2077c0ef034126ce1348c728edb0c744d981f50ed926ce5248bfd07660c7440a89b2982f2ff41d98a49063a057c0fd8c17102a04e260bc1fb101a2ff40af83391be1277e2df828b13bd2fde60b8c7302fe05cc5fb4c1798e6314c0b28c169e23081c2f5445785ba039407982c10472411421884331e22115a57ec00b1d012bbe5778ad902de2bf25fec31d16752ea618e83b1167707ec1ef4acd81620a5a0a4c26f02912a4e1d981d694fb0c740728a7c94270ccc63b49b59f0e2b324d9c1fb027126c6102822692ff2a4c4bf8ba903062ff24bfca93167525f622385591425197689a85b4827b04f432e897b0a6625f232ec53f136104f64bf89b50a6a26ca041c0830279115e22b865d0bd5394631183b5224d358e072904504720fbc2924a1b8a6e24ea49ec5351279104e26d8a1b0826149209ec1fb027927461b08422939b13944e889cc95272a4c6b18b2702e62cc26b1c16b1ac52a4e0c08ba894fb0b7c2eb80cc908f216c29e884694af26cc298897e943b26b44cf83571315286e11f8a5693a314f429c886e939b21c444e853b112927264e489d1143a273450d4a57848a08e2524c31d075e39441ef4a4594fa291452b817f149129f653e8a9302f62a2253ec17d030e29f2728c1ef03ea47b41d7919f1ca235128cfc431233d47c61d7833ea3df01b405851ed863a0ebc16f85d3067d34c618a8722847303cc6984235847208d269fcd3f0829041e01e8445096e397c04986f51ad21bc46758039020d471609791c48b5f10d426485af077e132c34e51eb8ade10ea8e1d1c30f413cce0bc8f32a3d319947b551e78e0e2fc28b5c1b522d533b66768f08a103420477d459d8b3a1032777c03d1dde36ea082c063088204128f2c63519be180c2c84df39f1e05f46f951e3836a285211ac235006947862f885390c55477e329869aa3bb0fa479451db8082061c7924d27882e2c0200ac2bd057e005242fc08d1a4d120e3f180b100d6120a267c85f17e6133c5c444dd89ba143c2e985709ca70a4472951d987de0fb421151d788ce403250cc5e50bc2128a089cdcb0f7e044a4e7c6cd09a5273629a89cc9393272450c89cb0a5e273a50cc53d0a6e28624e4c53f0a6614e44e449d38b36274a8eac0750279208e0cd8822a33f351419f80c509420cda433c03d10cd39562b18e549f2338343e34e558b8639527b3ce0d0f41073624e8f911e3607342708f669c7f00e471f8fd6a25f159c76d50d78b6a16c412185249dcb3b9467189849f4b117c6b94e15852a02da411c283104535b68d681712021354e149849693f30b0418d8302860f0c1c6a98fa493ef27dc639866518d927de3338e1486cf0d9c1ab89f686b717d46b68f4486930d241b1835b13f12f1e0be8175178d3cee02a919e8a3b094c28e4f1987d644ba3f5c1eb21ad1d3e22387ea837313ec0dc4453818a3cea167c601059d045e08b84528c3318643a74e7b89de39ea19bc08f1e310aee15d83369e7f00ec79f4e8784da3a1a73ccd690eea39e41fd51d38ca610ea8e8c45d1d9d3f9e05e816d1fcd207e0628f3b00cd04162da85b1050e1444082451f8166070c6d244e3899631ba1d4c001000a207a117c3fb0f3a12aa0dcc2070a3e138a08fc3a9062608bc08f81b89eb715647ad8d00a2fb)))) (q (q (ReplayFast.packedGroup 6 0x33c437a8d6900822a8400f80311efa402c5d8811d071905ae1338a6319e21bd43ba816b08b240ba0b5caf902c6078c56a816b07da067c8e3885483c7007c0188aa1071a298c1338cf115f22e6437b8dcf02c60474013886503c52e661f78ca7174e099c5318b7b9d8233c257cc16b07de310c1338a6319e21bd43ba8b7b18be3ff462e8aa11ad2010400f80311fee11642108af900be01ec08e838d1786397c62b4b7b84fe2a825b0c4f50b212d7e01c8d9890e314cc29a8870954305ac1f18c77232a2a82598c23b0a51167e41a859f10852b665b98ad595aa05ac00f8265013a418c4144ad595aa415463b470b88be1c2a56ac3c9154121ae449886b0a7e225255fc62505f60bfc3118db0954305ac6274a5d87de329a52cc24f13bd18b676b810088d311c476b81f18a9a08a20b5c62d162213342348a6302d607741f6801f006229740f681f101fa296252eccb5004e02c42188031157e2b0c65e8ba716e6041c0af817102b2304a234c16b032a29720b5c46915422dca06fc16b01bd11a622c862d07da0fc41f78c8d194e2c4402f846b08d22b640af819715a92b6602083f90ef61bbc00f80311ba23bc256acc7700820fe43bd86fb04de0262550c3ed032a11aa316c62d07da007c5b98c8d196a06546cf8bdd223a304a06fc04301bd28b600f802720c918b61f68c8d0c5a0fb4516819708d62962516c62d07e6007c01383ef03ee02242108d6f145a330c3ee88370a5a20d2531c3ed191918b6405862d17ba060c65a4a5d87da29668e3882a8c5b0fb400f83f1006204bc82541d3801e002c6728ceb03a50c5e046849b23d50876106821d006904a60848317025218b252ac2ed1b09029e21e8063036a029c7868dc2938f03fc88f80fa937f140c5b6446f84fe3c9a0e9c1ad03a5086e4df846f0cf6014410d804d09a205dc0d389ae937f1b2c237476b80b23a92313c24f096d17a624390288b1305a43b5446f89ca182c2c785890a06142c23786270c4a0144026801f003210ec326903f093e03cc2f4476b97562f322f4c01f0032163c2c4843b090a00dc3b589c718a617a23b5c4e51df626fa313c049003e006400b850b0a06162421d862720e91d360c1817d14c505de3b5874d02f605fc0bb8b30949740146a385b0948f121c0c18e9e94873f243ec4a37893640fa517c289173128b613a8c7686ab093c1aa4a2ba39a23f2477c8fd11b20a94477446f809228ac2378a2e94570144024804d08de28ac5168ef7146d17a6024804d0a16140c5b08b5f0bd22b524e3c049009a140c5bd8ad90bd22dd24dfc0490a16140c6468aff190e17a62e6824f0436239a237c0750bd20b9c179809f04b245740288aa114b2290c525824f137e291c33d846f14aa297422f85cd138d26fe5258a430bd211bc52a845f137d2a86179807505ce09645a18aa104d6093c46c4b4384d63bba313c6270c9e2d0a34cc6990b69395e22284871d0d33b66768da6978f10fc72b4bb3864e3bd25a6c3b303d60f7a5a3c30b23c12ca61e182af23551dae5d9874d165206145a6474d8e9a2f1c7f28b568e9b2ecc5a3435d8a8a3a62170c44d08d10b36069835d05c20b323a5c3b3076202d2370c2cb0e963362170c74d0e921b843b582e1024d38e62c78e3893430dec4d0431986320e041ef5057849e2782079c0f31c3b05a470e4e359c6a02da828c1231889409618c838107c1403e31282430605362e6c590a6a00b16c412185b49fff142c2c94fe582f205fc5954fb1882214941f980348f531ea425d4fa38ace16c27cdc27905124484670c55d000a000412f8ce120813c466eb82371af91a9e13886a69deb08dc38a4de983fe37a274ac2d7003a357a73cc6750cfa13fc28584651e22357a728c2d704fe0e722d2c68b0886144c2d2907e9c933924715416982d2060c6044e1d97a605c45d64dc785da0ba40ed438d871a03f227cc4f9225d364624f903e9ac70c6419082289abf09fc8db435b86160d6a6abc60d08d11a1e2438665094d037e05e848d08be3adc3b8877719ca1a1c56080de9a0b0bdc174825898a716542c9865f09ca08ba60bc55d04da390a5fec4c720492ed62b391e492ef372c3a88f9b09550f7633283dd23d116a673e87050fa21c0401c80590ac60a4422389771cf216a25d4c6f323512d667c68c6c969f12ec14386890b692d2624c843a9687114481f4b3d8bee401250ec04114392cee2e1824f20ad2c9e84481d694af01644334a498512376a3e6c51305161f323e9c7d31a1d28761bc8fe494371834226846c93bf01647f886fd1a2d26ee2ae8e1c9083017c420807c937309ac8d18ee2936f19b474f49af9166231415788ba935b1af47cf49ab8d963a6a0f7c1ef209126a61da8e1e934f43bc4ac49a5877a3a5238ac3bd218d0b3e16787151f4526860a7886081073ffc041474b8f5e1d2a4cfc4592381265e07e810105ae068a4cac123115926462b1843f0f19263e2ac84470f19262e0b088c493070b0c163849d201d26060b181ad1161179e17982e70bcd25de01e8e7d0dfe1c043b98d6912ee0fea3f0c7e11b7525ee14c80b492f300e4896491d8072247404a49778a623fc2171cdbb05c6340248ece291c75245602891a491cb33fc6c89040916f19b46e348478dce1bcc77145e784b2179a418c8e911ca14bc471480784b243423fdc1991cfd) (q (ReplayFast.packedGroup 6 0x10477640278c8e0e8419d401f805a05ac013801f105220dc07786b91076180c43482e720d103be016816b004e20a44508836805b00b40778027053900b600f86bf108607c4016851101de007c35f86a5074a056c11d8649106e20842cf85330b4107c600f86c7107500b600f86c7107620dc016883503e203bc00f86bf0d4a009c2a7815b110e08ec42188210b360e843da429d8a9e084c0ad41f1803e1afc07786250c1e0fcc1f882c10bd619440f8863f0d4a0fbc14e87e50ffa210c1d5868d13a6207214ec01f0c4a183c1f983f1058217ac07783110d4a0fb431585f31a6620aa016c01f0d7e14ac01688348477007c412883706fa0a9a0f8c3a5074222120adc817055a20da085c277189503be013882880630bbc17d83de804f007c1f683f11aae009c415402d87e60fbc0168520804f20dc00f80ef19b6203c260882f02160ed40188f9f0962192c311802704920fcc1f8815b0bd6182c30185df1a6220ea0adc01f05ce0aac1f08389102d03be018816b003e210c41b86ad0d9220ea018c6cb003d009e00f8813004e0a7442188370d96007c0b586ad15aa20ea013c8130866009c016854b0b61009e56c8321003e10cc1f9802707de1b047cf83e51f0635ac11d401f82b6204c41f803102b6153c219883701de0aac1d8881706320e0410f859106ae007c639882506b22be200fc01f1a8a367c142403182b6204c0f8883b062a20fc2f78821006214ac1b586a50fe61f9c3a482cb02b6204c41b82ab102e153c07783b1104220fc2198027068a0da41a988250ff226840588acd200a0a6a185c1fb1a150b660208f24806717d4185403182b600c40f8815b08660fcc1f7854f107e0dac16c80330a4a1484362900485b314dc0ad854f003e009c8ec80890646134416c83df076203ba16cc38705b114de35281f1107620841b481d885b310cc2ca82d886d320fc4108369101500ce29b886d113214fc44d40318066007c114402d8866007c016802700620fbc8028fb10b61153e4098837055e20a20f8c15b0066007c1148605004e07c48ec8d2d011107c60ad8033003e07c2218c0df181d0e7631086230d9d056e41f836b0a9e08dc1f6802707de1344435815b0846154c3678623077e0e748c68bb315990e7641b883f0a9e08dc3f4886b07da0fbc0ad84230a5615442a9839d0afa084c43a85f706d61a942188889111a21ec66c8de3168d10c62fb895f0862226c441835f0dc110c62fb836b0d4a18ac4ce87ed10fe1ebc66c439d8af2084c438857710e90d5e4198577106d056e043842110d6153c11b87e9107e0dac268843307e60fb400f802700620d5c7f987530b621a4456686c302b6415421885950af608646a0839d20e6265c0cf457b87e600cc00f83f10456426c38444318426085c13f886e86af35f414d415b884221ac2a782370fd220fc1b584330d9e056c10982170b2221ba0adc54f046e009c1df8acd052e37bc3fc8623010e20fc1b584d1086610c400f803104ca16542bd815b06ae203442c457b84aa0fb400f81a3034e071c6a98a0f0f590d5e218803106ae056c639880d0af62122437c86f10e32264445889d112621dc440486f90de2f3443a486f90de14b4299889490d720fc1b5854f046e1fa421983b10d8a16c414c47e987e60fbc43e47b58c9216868948f448a9f10cc43885b5110e20fc421881d106e20d43548d9b10021ed43f485a11066153c41d85331e8a0864410454f8a9e21aa438c83f06d61b14438488787e60fbc598423b8b6608ec43ec54b0a4921e682a81a08d1f0bb417e825886170c2c4f4868e8bf701d421145ef8bf617bc44148778a5e267243ac897110e22544ce887c8afb223c352883f106a20ec4198829102e17bc188857d09aa4334315486b88660fcc1f68605042e165428745798af221e443a88768af321ac2bd8579112d2f362bb8cbe81a305cc06841d382c6074a5a4c03d201529f61f88b4893230fac4c84367883e349a1b1c36306cd147602083fa83df0c8c0f7410d821a29f2149c2930a3911462288bfc853b0ed414e436b8cbe0daa5e1c1631d9118661268618975704c488c4b9999ca37f25bdc5591cf52bd62e28e1a81a3034472d4aa180da379a06cc03b01b121ce31090dc819710d4065485182fe427a1b5c16b1542223c2388af486af0d5c424835910e50d5e1b5835710a1223e447882895f307e440547b18f621f52516c37b0ff120b61e0882c911f05ac1e1888f0066007c76b8a2d0a9a2be2516ca2d23b12be62a9822895eb00cc00f83250c712b6621989cd8762458a43ac57710e9227e306810290d7224c2be889e8bbf273443542d987e60fb4019801f0a1e0b6411145898b12177a517c28b145d2b561948d0c91230f2c1e88c1e90e320a441b82a7854e2072437c89b0a72224229bc8710a6e2272434c6230c9621a229bc53710dd223e447889f113a1ad44454aa1954220da450c6b11085223e450888f0d662232450c6b90d6e2282550c83b0d6620fa531d09509552976127886584d6247242ac1b51e0905ae56c816b04d6205a1c6c26b16f50dd62208f9a83c70ccc0a1416b95aa2dcc550816b03c611641ba83ed238d0dd6218801f006243240c883750205078e1338ff714c505ae0b58a631542099c7fb845903c62bd42108c1b167209fc60e41e382d6297457c826714c6) (ReplayFast.packedGroup 6 0x1982333c2770ccd14de0b3853695f3123457c487d812221f24cbc5c321510b360f082cc8f9b09b43e648498a063d822cbd18f0b2d13ee27d884888c7187c23146a78ae61a9a30cc051132d17c630f8d08861317c430c42cd86120b323e6c5bf0f992d4e1f48e8c968b18745bd41cd811e073251bc2a5120920ce4198187146d2cfe4638539118128de0b98b3e9417061c74f45d58baa178434049cd85de0bfc12c498d877e02d2419cb5317f205c463440eb90b203ac4194945931a21644a2498d90b23fba077c0ef04d62d4a4a2c15712fd23be16883968c13273430446b5a1f230b224cc6b509321adc35c89448933249c35989288557126451b419d833a0aaa46dc1bb02b10aae5a2816917610a861dc90b8853f23bc15088e7053e2422150c2ab0542236a4a0c0e713191fa649287e91281263600d90bc92eb25d44c4c98d055e26223c1c78314161ae43588946941724fc3578942941325241a68c768d6b250449f86b5124927fe14e826293f73b4480149e588f642e216dc7f905b6351200fc021003d24e61e0836a921701048474889839238523c1c925124e1ab4495453f91120da61b4853f0a7624e2304d005052e16d21afca0b0a5e28221a6d1930f060d341af890a88f70f041de85b484430084110436388f640fa1a7c60910ad0d261a489e506c627ec1a789fe86930f0c1a489e4903f0314028881f0205307636586c514963fe260dc28900b211147f886fd0151052e134814a97fb196c19f4be182462f225e6c7f905b60cfa3b2c17306661d9204dc04b031e026a428c3c11f3d0f3602c833c86df19a442883cd03520cd41b74a2d945a05725c3c48d1b6d2d1e0c2913e966301641884b27964e02c257cc167035a111485d87f18e4e1c9438d8ceb0fe12bbe83188c495b306b438c4ad585d60f7a29ec7d90f3a14f2566c27522d9290e22f8a42944b05c48088fb488570ccc215412b80a20b5c0cb812b1fd910ae1348173085644c43ae4a1b830e05c45c341bd891a05c480e4067809204bc66e81891cee06f40334a0f8916266a29bc44100c614da3b2d13f0eca10aa4f4c2c705820bd4173918a93c700fc8a146618cc212aa4e9c4e51d6526e67608ee2934b06ec1f846478fee191a4cec49f094213d24bbc0d5205d257e8d68f8d17e514de0d68536905720ac820493d890e12ea471ce291cc1228613f82d71c5d2276164837080d30bf41758069019a168234bc6970d22134a44dc0c7018a128a44cc08f018a00d244bc6bf1f3d225629a8fd691270a04440488f811e3cdc21d488d854e3222366c6cd0a7e24f2405c20700a202345509045045208e407380eb1015222e0288101230a202a444c8e711c614e447448878a1613fc50d8590910b2da45ad845f165d11f601e847d07f5220e17b8d470ea522062858d1e90ff159c13f8ffe90fb2bb40b88aee90f705c45764877848238d243ac2d7032e3fba07ac0f5045121c60be817517a5199e3338e0e90df05f40ba8be08b2f13fc23384651dd2142c2cb486d944a339a435c6f320ed21a634b810490bf123488648598036278a42acfdb0efd20062b58800909315a4879484384561a3c4fc45ab8ac616aa420c23f1f611a36245868c907f099c4bb483b89ca147241bc6f120bd16761f586df1a06167241ac6f31a3626e2419c61508d920be0c3913e90571c1414491be9053048c01d916a904b1b945a4414384d2050a410cb990f2d20766f081a0902f3d643b8425d80c60972409ceb71d5a1dc228bc5170dfd050e0d6833302ca050a408c18b1dcd203e3b88eb6901744547b44801893610ea219c17308651ff613f90348fef126c2b7843a8fe709fc80c47ed813e32fa3dbc123165d145e38d8d1b028508ce11987870f6e145a3f4c6ab12851f9e7ac87968f6b15c421d47498cda3702204c61d0c3e1022229c18f066f031422983368e13048c8b546e18fee0a3c8c846d1a01a475c73346c185163d4a346c5650ea119460918bd28c9b0f24710464b9e1a2142323cff31a4610ea2cbc27f1cf2165a10ec5df0945007e00f821c862f007c18b463f803e3b4a08ac01f022918ae00f89a48483007c1204083803e020a1ebc01f07ad073600f81cc846b007c11a4239803e08e2305c01f10bd181600f8f008bef007c8d84221803e08822fac01f213917ce00f88108bdf007c6d545df803e19322d0c01f1f5d0cde00f83368b3f007c689420b803e082a21dc01f087503b600f80ec842b007c10a4035803e00d22bec17117e515ee5df8e5f18a115e6134828b0ac63af22a7c80d1c65150e11f852484bb361c761414b85120ccc24981b71de61bfc38d8d1b04ba052a29ec45f09510976007825c8a6f3a4473444c18cb60d02214c429218110ce2b1848d066638344c843b5876a1b047cf43f384da312a1f8c18910290fbe21e83eb057f158c145910f1c8d0af615e82bf0da10cf60db844502e23c120edc48d1b65046600f80c500963c6c0ac845303b6371c08781191de20cf407d424580c6110478980031e0d08fe00f823f048a00d21f6c01f077e09021d5c5431a8d0dae00f8e1f23a61a7a1b4c9370a7a24fa1acc03f02d202621abc5c90da50cee01c8d951cc10c5601c8840862305f442a42a798f62f6214ec2ed1bed08ee58681f19896048c5ec416b90021a320adc48d1d0d03be13a8b62805b))) (q (q (ReplayFast.packedGroup 6 0x1e445e6821d1b3e062c8d0801b076a055c0fe847b05f1182631d8bb4876b0ed4304434f86fa35447b640f59a7a03d2170c60d05c10be64318f6c85b7159c2a3854d1f461d4c4d6859083fb3e7c42882f905d204ec0fe41a58ace3ce452588831e1a0dac7d0821f042e023c0d282db12fe217442b884f10b621341a786b3237918ee33b85670d7a18ec7b6900514051d764228cdf2019199e1998fa70eba199a260d0fd098210ea7d3c28922613e5633285e895fb15741448afc90eb09b443a4f8388820fac36f855706f137261998dc89eff06a40f14f718aba09cc6d743dd8b8e0f7243ac2891ee10ee601e805900fa1b9c3798ede825704bc028819702560b5c43a91a501fe271c01189990c1a0ee41284e8b889a3a2a1d4c059049e0a242e483f305661cfc39e87411a3633ac6b483a900f93dce01c8da3049e38a47f84f7185661cfc39e87411a3633ac6b483a91fe13da60478f010c7d15fe33285c70afd23562e688d49ecf1474690c2671a413d8e78286f0919f0f244674f539e8a068a14bc29705f201ca6bac567097e131421d8d751ed93d162b38d1f0726164279cc5671e1a3cde13f8fa09e5f013c20f8567011610ec7f98f25201a105c76284f89e4b113466c421d843a10ea786ca4b11063e7a34fca4b0d3e3bc417b8d4699b3406c66c846c9e0b1114675878b015612ec14386891ed93bce32f8cf2919f0a244674df98b9237e2406c1a3101a22ea776c289036a111424380ab1d0a1bfa6e4c2891ee2335a57ec44509262bf436e48d39dda02aa44ec89d0449233646a88cd055e234a6aec3d10b9624921d9c3b30545345e136882a87570eac36748698f862b047b1481d8bbe14323d1c3330a6d1d3e2b7856d1f2610122c1c56f10d11466336866509c50e4605c86188367357404b4159a27a3ce208ccce920bd026e022881d0671012e04d818f10460ce422980c5031e012c08c8dcd1be241b40ac40618b7e15641478447079209dc3708e1120c21cfc39e81b503661efc67587a30b0643a46808d171de61d3c27480610722372428c44539046114a5fec29b12b905660c780c502b22ff48524ce1851e300613587e0975f02440be82de92fb111c148897d04e63382108cc0104222eba780c49f094240fc7ca44e389c631da77acf7b0dfe3dfa4c9c1991325362614785590b7e1d3c2c1830d056a3e9c6c484389de71564821450d80aa143208cc18f023134be095903883c705bc0f146379a5e18da778c4352291265e21f8996928b127c80f480b82be25121b7c17f06dd17762ae91728233023c08c45798bba202a227c43f0af103ae22780ea9cef177c33f4d8b908a337c1b044f589ea164a283c50708ce398a56acd7f1ced18de31b884501fd0ec61d88ad4919f0d140ee81ad119e362c4824eed9eba1bfa52cc03d14b13b9e4a4834918ed2e3e20d8b62815331145c78b69173a013482a809f1b3e10845838c6d1962302402c8559088e0a44138833322c202a25c7cc45171e2da46578b9d160e3b5e6ea8b3a971f32bc5b483390332106c64e843f0a26170c68c8579171d3b4e04f8b689d93140c3f94ec1813e2d2a40fc191103d3af614d90d491cb0a244728cfe9d5b0ccc7064e9d88b2438a74cc49d0875277e12789de9d23121c15f4e8d9d1a2f6a4ecc33313b1277e01d89de975702c400b8baa9cb709a42b18e5a9d1b048c62646fd8dfa466273dcb2f08be2da273cccb31cbe2f6a733c55d1eb2404a212c33304e2109272dc4931f8d0fb631183ec8e9315743a44e4782e23012719c051113138be1f1864d12c1388626090fd2005386e6c38c2c9c2b0edc5d8474982ce123413887489bfb3d0c0378bbb011a0a6417582431bf9383e6828dee9bfb10546aa82409a9b1ef46a6465b8de61c6c8678f8c8cb3196432d4df78a0e37da5d8c33f0cb22ec26fbcee9111d379e0918bce9bc331d42148c1099eb09ec67a47499bc21d22229c49d08a5378e631842917fd37861998f66885309c4214465b8cb610ea40fc2d7103d1d162df914b051e1f1c3a28e108dc316fc370406985fe01a26efcf590de241aa128c04904a20222309c48d02e23f747da43d584f2184a086c10d10b10ee61ea8399077246ca6e6cef105c203f241fc83f0dfd371e81387d89b8313ac5214db3971210a45c64db187b20f541814dab89d60b626becc8b0fbf0a3c223856304d620d43ef86ff1af9366e0d491c49b333adc74e904c815b1c1c0564d959ee6025a6c3c1231795361617a82f300e617ba472c8e50f7a002c86c4d7d8002345a152c91d054a00b26b5cfcb0f3a3ada66ec3e919ba39f26abc6ff01552cc62228b3080e301bc7ea9123221601c2598c0391661262e0cf898a8b4717442d144839e5e120a6a2c937127e14bc49d47c18f820982698c123006534b624390168e570f243954d2380724082689c4451f35342e1248a289a1317246d64cdd8e0e263a286c6851a8614342024cdb879209dc4dd87c70e8a377a66cc5070b2131ee145826b106a37320f1c26f03c5317e04c91dd0de1315e8ee9150983f0104810469ba3be1a6c32a843a97f313948be4b29890e28de1f482bf8b8a110c15f43ef8b8a0fba505c63d129124263348a0a854746ac1518b29146d0a8e49282a312112ec65fe8d45011e10ea5bdc28f12111a6614a869885b743f416d46618916) (ReplayFast.packedGroup 6 0x1dc47b38dba83630aac8be40a781aa029c02c81b1099a397c72c8c4483630354266811f014e035430280590ace0e2c045843b090a08cc0d88419091e43e47528c48891f3cc475f8c08836306c464e42338466123c82840d5814e00f402c811f0ace03542578bd517a60cf45d6808f0876127c25084f5179e10645eb824f183513d653585671fe60c5450e824f04ce13d45eb461384fe3c02257c0d5095d13be59e8f6a81ab029c08f84ef01aa397c65640d59dca397c02c85671fe62a9c604808f0876184c64e84191e0232bc133824f1d4a460406a84b68c27159c1bc82330de21dc44bb8d8289df029c08f84ef08d6027c01e8b6b16d239ec243848f0c262d8a35ec41916d9184e2b384d1083224b45b991e520521acc49744ef814e016408f85670c26022c21d84850d7a43e4622876b09de312235ec6bd1d7e32b235ec03d0e11184e3ec8b4a8467159c40740a784661334053811f046618142578bad15ce01045dc8f0708362f3a119c0a7023e159c11984af01222b9c20d842109a22f3c8f281a51a3e099c50e45e9943a0de413387711076347a257c11f013e2cba119c0a7023e08cc5dc8bd517a610b60da84871ec63f4a119c0a7023e159c7f98ae714d62cbc045809b046610ea053c0a7099a029c21684af1cbe2c1a257c091023e159c20d842109a247940d28d1f04ce359c50e8c9c885b029c021811f013e159c56b8b6b1cf62da420d842109a247942f481a51d65029e08f80a70c0a10b425790f9188a184c5f944af8c0a369c37b8ac1095e2c1c88b8aec895f12bc72f841b193912be6d386f10ace0de2216c11f014e18141c5809b15ee2c1c56c8aec871718145b48b4115b22d2a053c11f014e10b435e838b21f2311c6b98c4487171af404885671b4e05d437886f7158212bc656845f07163bda216c56715ee2c2458381b502f2121c782842c8d7b027c5c740a7823e029c35e8c471f4a311235ec0630ace33b46d38cad0de23bdc67584e519ee164414384d30d7e3db2053c063014e2bdc58486bd160d029e76080630ace1f640459197067210ec0af84851f8632b40538c6c8fb32dac73d8f3316d112be6758567036a3dd47828287090a3db421d808f1aca3632216c45f0ee21e5c3ec838b93a612ba119c2811e01047e08f8c89023e2f2c11984cd085a08cc08f8075185a04dc6c38c8302f20e2a412cc871027093c2e48874871730b42658c8d0cca0f442e58961129e25cc1c58e2e8ddf016412790588467047c216823319090f1e2688c8c8467016472b8c82823f047c5ec8233099a047c2168c4b1e7a32c2119c11f17b208cc08f842d007a32fc1278ff10dce1dcc75b8cb08467047c5ec811f083232e46588ca3090e123a08fc3c7099a047c1e38bb909962f4c22b8bdc83fb07f41fc411f878e133408f842d04663cf42e74233823e10b46578d2b0ef61bbc77c8c44823f0f1c266852b078e12c42168233023e10640d8cf3d186d047e01e859b03623adc5408a850ee21dec6758f830dde123408f4233885a08cc1e347538832327208fc73319ee3bfc08f8ff0846714ac258859b0832311464e81b1888200f40918ef91d261b9c37281b10ee633ac68183fb07f233dc4c3840d09d208ca1e3c3c717aa0f1c2168bd300b2395a1e3c3c7195a117c409846b09a21d4c4964813885a0f1c656845f00ea11ac62381371329203e1bc88248b9f295c62443c7888a10b41f483c7090e204a277c419186e123e7c1880e878f016424784d1196a2a9455485cb078d123e01e870918890f1e22283e904da2bf468a8e8710562394248848f07960f1c27784e90b9d204e40b8eb68f3b10645e747538b9632f2306c41916c514f6277899a885b10b429e8afe8aff1ef42bf453d885a2c3429e842d160e18342668af68c1b115c280453d885a1834580853d085a2b9a29ec063085a010c5838b0908be3ccc57b84d11f2a2c42216c42d1912183421687530c1a10b429e8c7d16b630b46418441008a411c8d08de28a7b14f43a9c37518f914f663e8bcb16b6110403183390842321c2e48c8323122ffc0c98cdb18c5146622281b5090e2d3c7ba442d885a18341c68ca308422ce4650442d885a2f642108a4917ad10b6306842d1962204c651442d8c1a1d4c68882670672057c21085190f3a14f4268842d189114f619c815f0a7a30dc6538ca123421994602848d1b8114f60218441182e011462491a1208e30342148c70885b010c2758e43085a14f228cc79d1c9e3f4482a85188f3b10845248cae8ea72dbc2108a4916d91af622f8f328c1b183420d8aff161a450437c87c508f73cb423d463ba2821be43e28f9b1e5a111465b460d883613e45868ad7011601342ea8af71b3e415457684d115f61a0c71088b68bab3bb422b8b090a03132c58844f988362c1a23dc419161507f63ce8f4682af01cc2c84111882e159c7f984031b0a13e2039c5670a020ed200dc4d1099a159c76d8ef1082e1074786801b1e8a175486b852505ee3e7a00dc567099a134476d8417083a3c3468f81111de2104420f85df00e6006a088c9a9071211ea039cf251d3638dc200889b071e226411f80fb022201ca00dc4d1099a105c2b3841d1e1a347c1a7841f1cc610140fe801b1eda401486b8a191a92055a23dc5d521ad0ed6525888306d50be681984d1099a065404585670bbe)) (q (ReplayFast.packedGroup 6 0x32dc6068af918e1102601e8caf06aa32b21f8cb0915da2bec57c8b0683a7312c5868cb903a632fa1b7cb4b15ae2dac5b681d3807a0d520dfc1bf099a0dba0dfc165000606fc1b78419008240ac3788ceb0df21ce43e28279013611ec1448f2d19ae3d442e780a5065e074c0d48eab18190dbe0df8003083218ea0dfc00301360dbc0ca841b037d0dbe0b2836f0f920e2c1f884090a2f173c57b440984da0a242ae81ad0812295c0528caf0dfe12340b38f5c8813175458343f195da295c606438b8832000a1b7c165000606fe56b8a570d79059620d8002829711148f380d48157171c7ac86651a99000e0b280ab029606fc63e8bff099a320c0018c84837f0dbc0b280ab029606fc6518c05099a327464f81710e110dbe0b283e90156052c0df8c0504e62bf42668c9e837f0e340b2c09b029606540b28b6f0ace2d8c031844101562d045b484cd091a2dac08281b71d861a243d441658136052c0ca80ab16822d6c5b1806307d2157436e84cd16d502ae04d814b06de05940df8c9f088a31f40208ee3051209ac37887e119d62c046cd80aa82cb026c0a5816506de03140c4808f071632242b3843b137200dc01c8dcd025e2bfa1c5c38d06df026c0a5819502ca2dbc2b38b63020a159c047843b094206fc268882d1aa20fc20b2c09b029606fc0b2836f1a26327a1b7c14b06de11040b2809b07d606fc6428c83090e09cc7ac86f11b76019c57f436f871a059604d814b032a2da45b18063037e395c5b5414b829610240b2851906de31f461b8c05099606b40b190010716329a1b7c36f0a2e312a1b7c36f00823c1c2f48c0e8a3305940a5837518fa30dc60290010df21bc439c81d304e63d421b7cc83048a2ffa0b2c409029618140b28c89071a328a0b2c14b02ca0dd461b41658136102424e80c50296059463e8c9d1fa61be437b87390ec6373c28c8c6704f60dbc29e45198bf20cbc66b41658296026c204849d071a0594631827b18c6052c04d8c8308121274062905f0df21bdc3b18dcf06de10b62658c8c82cb457c0d4827302c910260a58409085a312c61b85178bd230b2216c4090296145c63e8ca3193e10b464e45178a3201042f485168a333224642857d1905145e031844119720c446584409829610246898c468813052c1ba8c7d193e0a3464e41659b2a1ccc0be86ff1dd6320a0adc2731eb220da0a5c15b0296146404587f702ca312c5418a870ace069653e842482cb052c28c840902b6026c6e98165193a301463381ad02ce06920b2c08b0fee11043168567087629f424281650a2e06b40b385370fe242cc19984b109c5145e0518567157e29dc2124165981231b40d6877d02ca0ccc13485168c5b303c65887a318e51466204814b16962d8c5a084cb035a1df45b987031b9e2da40b390b28813056c0a5809b0c0a07345b7415b8136052c20481cd0a3230dc6228bf30882018c0ad45198296102404d81cd0a32327422b853d8996329a28cc09b0882018c6e984cb0c9a14642e58d168a3331dc65a8429182513d62658b7288132d8c031844116b60fa45a58b6909ea10245a044f58296127404d80c516c62da45a58b5b0ae613d45aa817f0a322b5c2658583007a2dcc34181fd00a2116429e81a91d561fe419f91f11be218b44a4453d8c961cca28ccb6916aa19b42b9842116da132c5b98683142d13d65b48b6308822d6c1f48a4d0136166c8af81a90e661bfc7ab868d0912207c56b84f5007a360429e89e0829714643d2809b01461f646258c470096208c5f9814b18451f6604d8dd320b61f646338c9f193a2be460247d98146133c04d8dd30e661bfc38d8d1b0fb231bc0a18c0a8fb3026c6e9809f18e61eae3cc8c0e8a331e945b58b4b0a322d8a3d2c7a5193e30dc7768c9c8f4b018c3d5809b0fb21e9472b8c448fb3018c2208cad1ede3a1c1978485091a3c6c60547a580c6110478486ff0f921e947768c088f93416c04d47078e0e03523d5cb6b16963bb45b447a589263a12322c24b168914665b7856700c606d42228f09020a1c0c34487a5127a2da2204c55d1de90a361f4851884bb384c63b400382e2018c19e800304b900b659c8063088201041f4827920563fdc3ee802d0de217f4274828d1a060af420489871fae11243d58b450f6636bc36f86450f911c262b38d831df61bdc2728ac10b22197c7b545e98ace17a22bfcf6719e115f60be806308820fac0da84871e1220fc6ca45198a3245421dcc24f077114663c58ceb1cba155c28c44f58882018c68342df81220b7c5d7857c895f05f42be448f8b921bba212d03f22f906c61278f76834b0a2413483330e6e145c055411f884a10a206ac3e91cdd029e72e857e8137047c053809b01aa18145e58bff099a3cc461640d58136029c5e58c85088a03546418fb90de233ac8cc40d5814e047c04f8b5a81370354266811f01aa18140538bff17962bfc616809b007e3c1c247409b814e2bfc08f80d50c0a026c5ad40d5814e047c2b38aff179632140d88b5b01aa106c21084d123ca06946418d1f0b22121c1338ef281ab029c0d88b5b190a2f2c08f8c2d036a0354641448f883631f20d8c09f023d03562438f631f71029e06a84cd0362029c08f80d50c0a2eb45dc8717099606b48008bdd07171bdc6e790b28363029c08f80d514d6159c7f98b2f011606c421d42338de2) (ReplayFast.packedGroup 6 0x444077835d082e30b42d4841b15ed0d760778c4c822303bc0888379189a03bc0888c3706ba10e40538501189510e61bc811101de10e4228847b883a3122228c003186910e6220835d051211ea1bcc44719c20d76077811115ee107c001811101de30dc6268d1908423122188ccbf1e6a328a0eaccb3062232ea088c11102ea1f7c1ae411182ea029c1bc800302ea03bc048841d0872107c06781d5033e000c0518f0b0996262c4048123176a044459f8b0a83ab067c05184cf03aa22c221cc0030ace033c1f8c08f110e10ea1bcceb519450d7675a8ca4862b1a844a183c310a63ecc24c40ef862a0d7420e80ef197e029c4be8cc086bb0fc40778003191225f4645431587e203bc21c84d1099a0d7420b83151962328c65c81831f7238fc24386f10a263e0c6624315814e0c540c18cb3193a32d465685590b76169218ac0a70a5612dc6c5831486bb00fc6468c89190632143328a46862b0da41ae86cc81df033c22880ef000639e464540ef88a2105c20e80ef087106062b3831481df0de401f80910a6e329443f824f18ce03bc7f8818111c514de01f84410dfa3812280c567049e0c521bccca11982159c1bc86f110fe2204638826703023982228c43908a210744ef8f811f7232ba23dc03f1ac22d7c37f86f30ee645c46c14451887233f41358f811cca320a21cc3f108a210e4210841b083e31f468c8c86887311440db83f10871114e75a836688a30fc457f803f13720d9a21cc41f191510960538b0e881321543c743f199fa0fd40528cb3099a3e9465d438d87ea029420d838d19490f360c389b6877316fc15a84391c890ea61bd9067033d0e2e4a589ff13450dd614585bf0f8a1d0c39c8d010566343c2728de886df023443b4005849e0dbc002873086df0a2c2e1824f05661cc43a0800b1b25071603781c51f521f8c50c84511a7d0cf62df914b215e439a146c26b0072110c2438ee11dc6004c75c423387a20f2433841a5883a000a0b2c57313ee34a20b1c445036a1ea45f84143882e3b12053c0a7028606dc001841d099a05947b9816282cb344c58440ab890e02aa0a1c003014e10740db8233014e09cc0a18dbb00b21be4378874319d63c24144866f034a132c0b28cb4834b000c20b81a4846731247b98af6836f107c00141a586ea327a0b1cd13196d050e58385d515ed029e2b9800300aa058c0a180a70116411c6cf881d0982000c20f8195099a0a240d280591cae31bc45b8c0a834b2c245738fe715d9029e0a181630aba000c20e8b6d099a105c20f84d116d62d8c5b98445090e0fac33280a71f12139422c89d08287058c001841d0ae6107c0a18c4907522bda0a1c0030286107c20e816588ae1404409915a8287000c20f841d02ca312457b8143188d0596001841d00063bb41368cb7161217243778441082e327a0b1c16316d2000c02a90471b3e027413284d11812057c63682670cce32d20b1c003083a058c2658cb5188a32bc2e3826d05120f447f484171939058e001841d0146107c0b18b0700b2059482d8dd3099e30246e48c6c82cb2dac0a18b6c82c7000c02a841f083a2c1c0b1826504ce32b46578445091d058e5a58b6b10522cba0a1c44504da123a083c55d1f31026e2b38ff3111d000e0a184cd014a026c0a1819516b6000c20d8aff007201640838a97190a320c19e816517fd050e08380a5185a050c3028bff035a06940b184cb191a320c32d87272165069605281070286159c54d8a9716b6022c3fb81a4828702946168003190a050c5ad8c831662106c57f4143814a321461681070136028c025882317fe318c57c8c82820f0294644800308362bfc1c58824814b029426680030836041c20c81b7028601040df823316122bb45128b06837f2c2c65b8c0d079a32ba0a1c107036e01040df81430467093c7f886e703a71bcc3b9857e8287026c00180a5020e062420d8a33028506fe04d8003014a041c20c81891562050a0dbc09b0006029420c841b032a2b5c5b58b6d037e2d040db8408837f026c05281950006041c52781658312050e0478f0f093e128406285671fe601440dc903f1da21644307889e820f000c0df809b014a106c0ca8b6f161a10641dc8cbe814b000c0528091020e05940a185670c0a132c425841923ca08cc57b81d3189108ce2b391e50c0a212c0488d751df613947a98981118e231429c8c0c83a73bec25b84e504923d4c89a4143814a059402081bf0006312c6588f8d0dea35a420c8041161a32fc1278ff0820f029402081bf000605940a1856719f23fcc0e98a8515062bdc6238c4500b20cf45f9808f1e1e041c0c38f0104fe308a0e9c1bf014a05940a181d3000610641198cb7195a05f4313423397e233ac11941d396120a34583414398962c3465c8b31196102960df809b0716074c0b2836f01161fdc0a1856708a6208c7f98a7d014a2a0c21240a58ace0fc423d803d049e3fc437686e50e8633ac28c81ad0512029228ccbfb051209a47ec447b946610921f8cab10849073639b8f768287026c0e981bf07160dbc0b28c4b161a32fc01e824f1fe21b9c6e981cd0e36346c6398143181d0dbe5b78b4b16da18142658b4116e635d40d688d483a70e2c0df809b014605941b781d30ace012c41184cf07e22bdc6238c49081300f4222905687e30fc402c840908f6093c5fc847c88f7))))) (q (q (q (ReplayFast.packedGroup 6 0xb605680a300c600b40508c4b189210740018c2d189a0fa422382810a0645f414d8d110aae0a3c57b8e7d0dfe3dec5f9804b09c243e42358c2304d22772050c0ef083a02b401681630142303c05ec04d1b3d028601680a102c632241f480ad032a22345ec846b088e166c051848d02da02f41488819132631ca077c0ad005a018c3f640a1815a00b403180a3014232fc66081b5000502860d280ad005a027c662402d80c6029c050802d198202b482a841d0ae602b40ca8355014e31d4336843908d6117c49884d10d0500b6056905501de00b4093806315f610846384127851e156422380a7014639f437f87510536206a016c0ef015a02842468487005a39f437f87050f7e1d0c3e88dd51b1100b606f91a1005a2c22077d14b0f862b043368447015a02840268bf51b3e057c7b5842901bf133460540a1814230b42b9842500c63124056842115ee39f466e86ff091a1efc5f9914b09c2308a050c47b00c7049c2b980a100c6394c21240638882018c72980ad014e10e402787fb1b3e3782031c0ad032a018c22080a70ae603bc1aa814b067246840cc8c1101be31d20a5c0a714ae2c3a077c0ef0f1d028609380a7015a052c0d8819505f232945e78c7d0ab216ec2758dc71d0619b413380a118cd0be6056819508360be452b8ed7087102860cc80a085f3029c0568b0f15fe2b9c2ac85bb09d6375474141b1829630dc61681270a56106c28b414b824e0ed4056804f014e367c8238417194a301463384470851049e0a581b1024e328c2288cc4824f06c40a5852b024e0be41dac417186d0be605680a3036e06d620b81b4836f105c65241278362052c0018439194a313420d8127161d06c6056809f036106d60ca808b05f2159c79784d1076a16420d8c14b015a1094662800309a21fec69a841f198e31cc1338b0d00c611041e581b0829702b40a5806302c6312c0ca8bd90812322402787fb1b3e31cc60780bd1c61052e0a58163813e02b20a5cca308362c3420b8a591911049e29580ad0ed6117c093410587d20fac61540ad805206dc5a583f116d606d4243810502c62dc45b78559015a2d8c20b841b16b6052c56b43f1805204145b781b71696132c22b8b72871b2e3c56b41b7805204145b78163099a13440148b6b16e22dcc34585bd0629058e01480a716dd0416014838d0006159c082841716c6132c2c1887f09fe142c4134105871a06dc014838d16d6121c2b3800315ae0fc45a58163082e1a240828b6287e30e34001841d00522b5c5b68445000613445b985cd0a16347c13386ee871b00a405183f116d60e3414d802916f6171427a43f18052129c243838d04fe0fc45b689bf083a40645ad8a3716e50fc601484a707e20e3428084cf16b5140601483f514b22b5c20d812b16c6366459744cf883e105c56b8e5516c5129e01484a716e613441f844b78a26113a253c3f1090e0e34014868b0b8a2d5433486bb100a200c6e58ceb0f1639f47e78ad716822d1c2538fbd165d0fde2e28a0c87e30e341f8802916962d6c8f1841d082e1c145b68b630fa2265a1f8c44700522d2c8f185630e0d0e360148b7086f319b413889bb020e1ef40099144805f03f407f80c3005d0a962b18ef4801b0de40068447054a0de62468559088e3bd44c780090e4240c219bcce3142907560ea800d054b004478942459bca0de20eac1ad1ef6355a0c0c12308be25720a1c28919ee1c043c08063088209a41e48f77112a3fa2093c059032a2f9c433809f17d504463c38713024d03be1fb877e805b062c7e6881080531f7c088802900060cdc0a184cb083a029c01680ef198d00b6088833703aa050c0148003083a181420b802d049e31246508c0d048a32ba016c029066e050c3028181005a3272088c3370221075619b84cd028503be65f85cd205900b601484b70302391a014c029194a00b420c8cc0805b0e3412782a5096e05f4659402980520e34077802d191503be1c68029083a20f46604029805210e466284ff01de2f6c0148439198a141c55e8ab9071a00e415284651dd20752014c2a5071a00e47838337028611041f58ab7005232cc6088fd302fa3a6437d8efb1af238fc25b85570f1a116c22e8a0e871b0cdc58742a5866e050c2668c4c805b00b413c82a483ab32cc03184410052075412283f0815b0a440568990866f133c1c68336899f33f419b44538d22435a21cc0031915109662580a718990fc674c8c10866f107c19b435597b6029c5ec4337800635f20dfc435066d050e3ef8111028632ec22282891801050e01c8143037e302c65691ad091a1bc400184171f06327a0dfc143000600e420e81bf082e0d544c28d6d0e0232746b48e0486ab301401c89b8852f435c32a8e3709fd050e001829706aa159c047843b01460fc40a1809b003616420a1c05302850fc61aa856707e2000a1aac003083a029c65c8cbf049e00e460d4297814e00e414b8c4b197206941aa8cbe852f000c05185671fe61074212808f0876127c250841709a63cec02a84ff0a1633647c98591018a13ec82286bf047e0a5c2da44258072000c20e81bf1096189a088c425161a2c3c001887f160e000c57d818708a503be088843901de1f7c58740ef80b2044472c80ee82230444228c417000510e620d811086f3177c2b8435d811e27ea077c0ef06ba312420c811086bb) (q (ReplayFast.packedGroup 6 0x419c8dd8e150169016602c800b178d074634e81d11319123e82f8ce91ed508d604683031c6a287c11a85b70d2643d2245c24f1d8e34841f8447d9ff2182a23dc1231be5115e41e828e88a30a340c043e186660be21c0c0251ac60f8412c8e03070227b2227c075026d111e2b38c1c888b3d0c0578b2710da053411e803488830efc1b544399f3a2634351442590da01ac0eb897a867b00a458a41d58a4a3bc20d2cd051ab103460ea833d09c206940c081cd0536034402587111ba6094219ec41d035a1f3412ec417051d0756068804b067a078a068c289017a41540f1804b22961ef4068829a8363392469541a5883e344413380750ab200a421281a5039a09442df8e82834b109403a80290836108482a81d503621f340d241d589d609742c381d4884b01d401483390836066c0c781cd051e078c14d83e9087e441a204c05f007a0f246fa807c87e3017c23e43cb8bbe0d921d8c16d14850dd61448ea101050d568e1908686830ec47a0433784d60012188c26d06e90be62ae89bb091a3e4204bc279012e1be439c8f4f03fe1f1467f86d909ca342a001c0031b650a960018a1a8537000c5c4429180062b8a147c00317350a260018b8a8503000c569427d80062c8a12ec003170909460018b8283eb000c5d241e380062e320eac003172107360018b94836b000c56f41b180062e4a0d6c003174106ae0018ae0834b000c5cb419980062b920c0c00315b9058e0018a608297000c52f4143829239b40f140e58886396a071c5d710b20b7406640ad84d61b62054c515091617c2053c023002e03ea051c45b08ba1b8a050c71d03560aea045c43d1eb1004601d80108107000c5cf406980062e8a030c003174d016613587d3132d00a658380590b7e00a40258065011a01242b9859b1bae108484482871e223d0c14c808908360bfc175823d083e1684030823901c608a404e84e500d21f7464787cd18fd01a65ae80639bb62dd2030c08d00ca42246eb82ff05d61684788808902723efc03485e30bca11543da4059960e0164014806100c6020c6eb8287083e324466580590b36106c654912b0a2623ec289844f094a31cc678827d16ed020e031806500b2166c6eb8f1121123d0c14c8dd7047a0bcc17f8065211236fc0468049013e094401a88fd04fe022c21d858b0452043404180e51f7e05340bb89ae811709440a98455021a03341558e1721e9018e02c859b1d7901862108b0680b3170c2108cae8097000c5ce40298006099c58380291a2209ac592402984d6099c2cd8d110842375c5ba841b16ca44ac289893a8007012c001802900b2029c659806318da01845838e7d0e0235a46e98ef917a50186001806300c231b2031c02900b2029c0018cb3051e16fc22386e11c22327439e8ceb1ac213e2014c059014e000c01480a3015232ca030c04b04fa344202cc04b013e000c658404b800600a45b4402d9cee177c8bb40118246036a006c57303ba1a0c1f1864d1c4a0972001c02d015a012c00680111ba60184001805917fe2bb45fd8a591cfa05fc1e48745181a1bfc3828c0f0a061d7c3a182812046146432f82690492227202cc02d00060a3c223856303a9000e05680111ba60034001804b005a022c0518c1118ea2be465d8059050220041a0829b04d20a244ec4059801a000c01680ad009630440088dd318ea06b40308b0f00b237246624061815a00446e9800d0006012c01680a30536018460888cf18e9018605680111ba6027c006833902be3444133841b009600b422385630522018424681ad11a501865ff8bfb180a303c4f980608023012c01681dd015a004443c8338802300342358003009600b40ee80a3026e018c0088bff175a2bb40fa8123051e2ff2008c063005a06b40088009066e40c2008c02d00c6111c78980110549018e0068003009600b421c8bdb161e1c2c608400d809602b401680a1013e00342cd80a706aa303c798841f16190036056802d0096028404f841d082e107c0318143001a30347298c04828700b45ed8b0f1e623042093c49b0ca610ea052c5e50ae229f2050c0ad013e00b402580ad1ba6107c052812702fe029c20e83c90e8a2c3c66080a11821049e053802d18ea00345fd40a5805a0774056841f1ba610740258c73197e303c5fb8b0d0792028612781ad00b20a2413481cc80c72f6466283111619012e01680ad09c2018c02581dd014602840018c6308720a6c51783c90e8a241464489ff050222a46888d8715fd028603180ad09c2107401681dd01460a2405280a704da107c14d8417026e0284454844101de123c7298b0e81df2f5c0918b0a814b107405687ed014a105c0778c751a32319a077c02d04d2050c6528b3b06cd0296144802d03ba02b42cd8893083e0d546398b0d047600ec1e4826900b2093c37480788143029c0168c670e8a3292031d05b0159012e1fa80a5015a138401681dd01460a6c82d846b00c60a040258d11088e2f6c09b8b0f05120602031c0a307ea029414d802d08d60a24483888d08be2f6c19e8bc48097028c1fa80ad09c200b40ee804b07ea11ac05682811a22028c052829b0512018c57d8ae704d2117c4ee4063851200b40ee80ad0502344409b83f508d6028c052829b00b206045e2826900c62f6c59d8bd680c702b4140802d0a06408c14483c904d23ddc4ed82491f09) (ReplayFast.packedGroup 6 0x2c441f5843d01562c1a140ca1908a638da13dc26711dd071613d8ad7099602b42668af71622431458341998e4226420abc659068502b60098b0c813715ac2d74013815a004c26583148027055c57b80ad01360cf41b3827f04ce16a458791a90df21ce43a186f11a1e004c7948b1718de170c87340ad8b5213e4145815715ee026c19e826b235220d437c873f0e72343c0ff815715ee05f404d836704f6066457f8e5f052e02b4573824908dd066604d8367235e092414b82b2831b170c2b180598516144c02c415781360cf413d8ad7099a055c57f818d1612010404d83e9161e3ac457d418d831a026c0cc815705222bfa0ccc4d1033202345908a41147e0cf4140827f02ae0d9c2c7863f1ed20714211458f89a209fc0ab8aff088609ec56d848707d20a2c135856323ba3a0437881ff1cca46dc575428184fe0a042cc451d84d6317a148c33d16522c3a140c50309ca09fc0ab85951f4215ac19e851d05220a0228ecf17080602c483e81ed03e60e6a148c15715fe0a448ee87710a3913e604d8b0e87ef2e64378431584f62b5c04d8315067a133457b836702fa2c441e883f709b72bbc49243f78b8a173458e43159622026c587858f15ee0f4404d85c5062a023434d84db07ee2c2218ac4f90629163e04d836702ae0604046869b1e2e108c3f18fc103e6071421d8fd505d6163450544db84fe0f8a08cc17d023212aa0d5c5df0da9026e0c083670ace06ac2c881b5013506ae1b3827b0136133430281ab03023d4c0dac08d099a159c6ba85f70fc6292a0d5c09b099a2bdc30285a922de132c1b381b5035606642e688c4836b06d433a867d06ce026c2668af70c0a16a48b784cb176a159c7f9808d0c161a6453e8f610b1e16ec1f282e7064217ac26d813d161516ee2b38ff3228e0aaa0dac09b099a2bdc30285a922de132c3268dd881370d9c04d815709a22ed40c0808d0386108c1b587e303e61e0c588409b95ee06042d4809b15fe159c0208b07036a3f4c32f86f50b221dd476e41b59fa61bdc560817d1ed6307c0da84850b5f023421d436784f60d9c56b45a984f62b5a1b3c181083a2bfc04685af15ee0d9c40084cb146628d45838b110b5209ac57a8aed212e2c3c32f856709490d9e2d78af70302107457f836716122c3c62b833c86cf107457f80410b5e2bdc3058485160e05f474f83671df516be0c0827b15ae13440ab8aff099a28cc51a8b09160e2c445948fa504d62c3c573916d0166182c0e1851f1de20b6c6bf8afb07b2152c88845a98c0a46e22d2cbb103920edc05a4149808202640a486f90de20a1c39c8ce51efe02d201fcb07161a00fc57d453d86661e2213dc27b013e2c321b3c65f09ca11f213dcb07007e415457d403f8b5e2b5c2d2818704f619b40c08a351466157401f8ae706ce14f404c8da90df21bc437b85cb0b7e172439c8ce515822c445878b0b023e1a54149805115da132c5848e3d15ee06ec56a43678b5e2b5c2d281870cda0604046843b090a0d9c22c84ad0f3e1f142d490f086cf16bc56b85a50302023421d8485007e2b9c029818704f619b4202841d06ce139458583eb1cce172421e83e116123a64576403f8aba16bc56b818704f619b401f8e651b521bdc2e58ac11622132c5848e3d0b63134457b45af8cda06042d7879f0f2e1f1413b90f1173216a45768aff2236416c57b8fd115cd16be0c0885f0b5e2bb40bf911b15ed16be0c0866d10be12ac576848709362c222d4c5c9083a2c2a2d2c5570b4a14f420e8d09161516960c3866d04ee155c04c8da90dee172c5608b1109963dac58445939cbe2b9a237c26b1a1e439c0ff846f15f502b614b80ad15ad162e20d809f099a2bdc2c58d25050e164c1358eaf1899164e2668b4a8b1706a42668bf30b1612bc5a5458b849e13345c38b4a8b07106c147457f813e09f419b81f4822305c414d40bf8a32093405f81108afb38a47024571807a3f241fc453d808200e457f453787d21bd43ba86f1007210fc89c83f8820f19940834519807a42142078e3b1c0a0fe41fd823123a1145e19089f906911456301867e8a03210c11341eb83d62a4a27cc199036a1a2c1484373875e0dcc5d844f59a3a313a267cd831c5238aa21bc04d00e302340384403886a3f040dd8023016a05741db917886fb023421a85af024e132214bcb0b0b862c3a04dc4170136182c20e8a190ace0a5a09fc13f1c6d07566968b068137182c2b3808d02ae107420b84d30d2a07540588153013611f444b85b100aa210204dc09b080617ba0eac15703aa28cc04d41d5802e182c242809f1a3e1014133845915ae2bdc80b8b0682af055c0c6c4cd1611055e0c081571f8206ec01180b503aa236c0ae818d1c2907560ab8fc1002e28d424f81d5080a28cc6fb41d5886a06ec05a8f2507fe26942c9837d0b21055e258818102ae105c268843703aa0cf457d8b1116022c3c41783eb1e521e5a0abc1570c1510de43f8437067a060404681d51db6155c27f845906ce20e43cb8f8b15d910de21b887f0962134434d8417083a28642908b0b16222c3c5118b0083ab027c56b41579432075200dc56709a2105c00d815683ab1344059841d082e07521bbc4d105a70f640cb8d7f05a6386407f80a71a66339c1b28376894f09b42ae88691d110bf617e806b10d9129653e8b608503027c140449b8396))) (q (q (ReplayFast.packedGroup 6 0x416c14d8799094e00fa00dc41d0399006600c8289003601a41398003039a023c0338421004e0a946d581ac811f006c0e68041099a020c0a5806904e6001c6d186f10dea340c3ba8d2b035a106414783f9087a0fec48e840d1072116c32240278256000a00dc019051201a420f84cd010609e400180071b761be437b87c5158213440308e8f1d3a1a1a00cc01900d2073420e81ad083e105c22b8006803301040be826b0132006437c87c500d23cb40d6401982fa010404c86f50eea35a437c8763012200641428421000e106403481e3051e19b41e483711c760fec164903c803305f4020809908421bd43ba8d690082000c0038419051e38ec5a483fb07f2092408e84e508b24382001c04b011e094401380070836000c20f846b028a006c20f80190962073422f8eb700861ddc5609117053600fc14781fd00d218142cf81f50ad2170428985211421051600d81ac804f006c0d68145004e000a0a2c075000613341288123026e22bc2e3806900ea000c266813702f2048c35280a10036027c3028bb504fa067c4a886b908f500660af817d0031006e210801a811f0514001401b8006133409b8251083a11ac0e6828908be26540034019867209f2001c0190096000c0e6825101060a3c1f4804308be121c21e8e5f04fa027c034881707f10066025808304a2000c0e68019003601a404f8e5f04f9006e128801b039900ee20d80068037117c02184d11f2a018200cc04b0106094400181cd05120dd40bc8fa50f2e1e8413e8ce50e5e106c32b80070536413c00c40038006020a00cc4e103c5000e12e801908b210f41f5804b04a2121c00d82891fbe09f404f804f0ff6367c69a806904ce000a00dc04b090e09440bc8d7304fa027c03487e70951003e025841f001d006620f80a104a2062400c827d013e403469a8e7f083a1344272826702be06b4030804b07ba01a200cc189083e001c01d843d07d6023c20280190035023e0478189083e001c01d843d07d6006e02584870306006c6ef8068811f107c003803b087a0fac04781690096121c6ef850b00d1062620f80070076017c0258289026e048c20e81ad083e001c03d88af0dce1bcc7c7827d013e17240344181883206b20a2c4cd0511034601c83cc815b259c299896a815325246cb836a8143003c025403f8106009e2658060801f02a40fa85bf007e09f413c8559000e368c37c87c50b021ce43e88027001e136436040278c36187414585a6801f07d401f827d015216fc63d800f015207d42df803f04fa09e42ac80071b461be43e285810e7200e46d7866b1b5a02843ab87a709120a2c7d58eaf004e13cc0b8845b2029028605681f5015215642df803f04fa001c6d182790df21f142c087d10e8600e46d787ff0f660a2c050400f83ea00fc13e8007015209e42ac85bf1b5a368c37c873920de1d0c01c8daf0cca198c33586e30ece1da43ac800e814316fc2ac83b9056a0acc21f9036801f0a2c7d58d0f18f60c341d08027001e080405083d2815b07d401f845104f902a6003803f04fa07d4146808300d20344056803f04fa07d42668289000e10fc02f80391f1a1bc437a86fb0296340c6b48775083a07345a4840d07f226448048121015103460568419051d02b6003857f035900fe0fa80d1013e01a2009c0391f1a05f484040078302004c0568007032200fa02cd0890b42339a009c0ad000e031402c8145230e040c1608012828b01440564013800e01640568013028a07240e380c5011a125c0368ce700a216820a2c0c5016202d440a801700d60b0c1db918706dd04c614b91a7037606245d5851e802716a4583826b038a004c51e8bbb1476157451888390f7a1bc474491a90b622902003c5a9160e09ac0e2801310f6001c51e8bbb1476157451888391ce5001e01f8b07038a42342d4887b015a01640ea81970526014416b810301fe008c05c82c7026242240588ce70a3e37bc69781a91bfa13940a28b0f0b522c1c43d844303320fa40038afe83332c1c0e2908d0b5209ac7ad414580262bcc58f8b0503320512149c1c515e228e405681d5032e2c1c84685a910f6016402882d7020603fc01180b9026242240588ce70a3e06a46fe8b19028a066458141d583aa2bdc57685a9160e02b402c805105ae46a437886f719ca373c5e142918526014405581c30a3e0a146bf825705aa4402056c5a904d60c5457480ad0df23de2056c5a9062a02b42ae829115fe09ac02c87c5083a0d846fc8b12862b2b9c2d4826b1cca1be43e280ad05222bfc02c81c50aba0c5420e83611bf22c5a18ac0ad0aba16a41358e650de20a4457f88391a4d0a4658385930b5102ae28f81c301660dda003c27900b207141b084e51a021ef43e386fb0132001c584403f802600fa02cc5a908b2016457f831501590166055801300b20a442b18b1e852301640558559161d01660558b0f052210742d48013067a2c6c2e18058867b16fc2d4841d05220164585429196020a4420b8afe862b09e47fb4007800e37b214bc9a51f8206ec85f41d5838a2c22055c1c5161202ac57b85a908b209ac0ea42918b5209ac67740ab89a206040e180b3002602ac20e899906a211ac28f8377007d02ae0c081c3016616a41358459002602ac4cc835108d6147c1bb8aff1e2e242c7e0887c815716a40e28013082e2c345848b0b1602) (ReplayFast.packedGroup 6 0x105c65084cd07de32da12eccaf190e09741358003099a32dc2688cc3008209cc63884871566473c5eb8131032e18dc6068171212e026432f86f104ea477466042758006133430581c31c3e18a212ec003190e0fa4657827318e2133465b848715662ac465f827904ba330405591cf17ad097613c84cd196e121c22190b50cca0972139c0031566061c1398bd70262303413a804b190d09d60018ab304e62f5c0988c0d04ea107c00383f71b7509ce13a84cd196e278c37b8ac1105e09762688cc282db32bc246819517ae05b482a8c7104ee09cc12e8c8684e7000c13b88211f9506ce6578c0d02be31240d781b316da1d246388dd317ae3a5c38c8ce5190e1c9420f8cfb000d06ce0d7848d02be024413c90150366067c38e8459023a0e42138ca190b5d09be13883e084bb19b42ae83331c1a1f1c3d08585133e12b2128c2ed1e2908c62438378840300e41aa41c78d2215bc2da40c98006071c06441fd890e022a0facc9122ce2dda068cc471696121c06841e383ea078c4ab853b12cd07d64b689590a6225a20f1c52d0a6a25520eac0032236134a0e9c00300d6071c058409b8006128404d41cd97ae32dc7278c86838b14b429c896e835b20e46404199830e00e45314125824a06045974125833204945eb4199800613345dc8199000e3f8c20f8bad1796400437c87c5035a3cb45ec41ad800613345dc8199000e3f8c5d6841f1796400437c87d10032106c5ed8997179d0666001852b099a024401c824f03322f642658bdd0b9a06b45e7871f17b6023c0da8f530e2e23120d6c003099a29b453484170fc6148c5e581a9175a1c5c6bc8efb09ce13b424a8db68333000c13c883d0b92270485b8bce824b000c0d6806d039e1084003841d179600f4266813708322f3c5358a6f14da29a45dc81990aa6151c2a68bd3038a166c047818102c22cbc0b188a3012623046bc88b31186049409086f70bfa116c118899b0faa2b043dc86610eaa2f741cf8e0a83331084003841d179600f4266813708322f3c2958bb909620714047818102c22cbc0b188a3118e024c77d8d79024a048437886f51a0635a40cc8e3a838b2f4c2668bdb087e04445d6818102c21234597898b0126167437841ad80060db45d680b103521084003841d179600f4266813708322f3c2958a6d177212c45e98181091a059c5978163012636dc4518efb1af2196c3788313024217f422d877f19ca39a40cc88c70a8e230c26a8231057506662fe805f0c5e1c8c3f2840f210a1ec20c4ce8d0b7e07c20c0cbf50006133424d887882c713340b1416994a6293c1814163833e052e0478110829322bc45582af1149051624d80028257010426690f907f21dec37d90768233000c24e85af039613241be84cb0776424208bc0031fc613340038b5b16962da475f8b2e822346e400140a58d4e26ca047c0030232023c05282951fc6132c302849d039613342d7837d022e45fc0ae83731762457c0c9837b026e044445388ab055a22ba088c007024608ec27a81110f6d0296007800302320a547f180070996181424e81cb099a04ac2d785f306fa045c8bf815d014a0dcc5d8915f06f60fcc09b841d039e12042eb8635129213d4453412b8006046414a849d0396051408b815d025636f419f85e3039e1202095c0030232072c24e812b028a045c0ae917f01223f8c6dc8983099a069c1bd8423039e0db47918017004a41720a2c00f0006046424e81cb028904ae001800f023212740e5812b028b17cc264412b8006133408b917f0256064c5a5412b800604640e5849d02ba0a545d84119a306000a088d0c517a502961bf876e81430db4001408f8a46000a046c4cd007212bc04c86f50eea312c6958d6901223adc777890b1772139422c808d186e006e48e8b490036092408e82d7050a3b2c4a08618811b133420c8c48810709ac5a54069801e178c052406198923eec625404b800609bc0a4403f995a009e2668c448043157482a8bf5184a057c29e401b923a44145a44019800613346ba8dbe801f0234001c0030842003a001c0070032003c001852b007e027c13e85730142166c2b3801b02c6009c281851b0dce1dfc1358b491c763fdc777811d0492092c22c85fd1d9e279c20682dd004210f43238082804f006404f81d304f9006e00d800f80d2012c2668083090e003c00c809f04fa01041fa808f09a20184484802703c5023e00783f5007e101c2114069807e003c00c809f04fa01a40258083051241dc243843d02fa1bec60f80d51df6197c2ab8f1c80d300fc00781ad0032027c13e804b051241dc0be8efb09ca09ac79081f50ace18142c8829b0cbe123408c400f835a003c0e68019013e09f420f8007007e22041338ec6801f003c0e6403f851e060403481f504ba0734025803f0032159c2668ff3013e09f40b1828f010606e420d8007011e1424095835d0221023e04780190372058c04f827d0082159c7f98d1f04ce09fc1278cf103c61bc437a8acd19ca35a4030807d0cee00241ae8feb053504ae00c809f070609f2047c0190ace027c13e85910b2a13941338eee807f006404f827d0096159c295828f051205f420d80071f1e1be437b8efb0e862b042728d1f0b22099c32f860906d23dac851803e80d3160c2cd80a080cf09e417140198096000c00c827d032a01a41448dd303c6)) (q (ReplayFast.packedGroup 6 0x1b3c34b8f930e9e06742d7819102a20a147d680b081d3000c0078137083a02a473180f908ce013c0cb81f9038613445d8836b1eaa03a473b82851dcd04de00780030152013c20f8007026e07e481d81c309a207b420e80b306d602c400b8025080a211407485a301e22524280826704b904de20e8136838b19440918d2d17a906d66f38c36826f02a40d38f45083e04dc00381b506c2105c3f7913d1ade08ec00c41b58152069c7a281a7083e04dc00380551452105c208801903c607c412781b38b92239a0a9c52504e502a61b080a909a2013c20f800708b2054c0d9805313d210743a786250c4227344e481b48367107400180a909a2107c09b81530ace15b40278007082e02cc29281b30fde0714599823b815a07c42e48d44838b03ac00c41b389a204dc00381b304e6273c4d741b38d4a05dc59983451392078c4e7831f0d8607c42e4824f138627144e589a713ae17fc069830682a7000c2d7844d01521a547f984d1009e107c20e80b3082e100414081d30942054c23389e9018a17ac2bc8d3d13f23fba0aac5790005054e001828103a602cc2268ff308b21a940038137227a336480d846d21ae14942ec85ed0c2a181c36285b31e460cb4124815300ae3eb40578267050a0d140aa8b33015a07c42e481b3140e0b344fe41b386be078449f852f137a0e8c51040ad815a25b44b8852f12d102b60e280ac82ab04dc0038155047606cc4a6894f0a7225420aac33b02aa09c63db8b4a82ab25344a7857712a5054e001800f0162054c0aa821507360d240bb80a51ff631ca054c0a906c10676001856d04e103d62f0856f21ad02a6001804f015217842b785af1de21954802841d082e1492054c04f09a6003c00180f501d203c4027841f038610740598417227a168c200884506d6435c201826f001e000c0e181570166147c17680a9050a0b446d883988153003c00182ed02ae140401280b103e602a41cd819d18ee029428b897481eb000c007804f083e014c232846709a6107431a841701660894251843b0ada149413a8deb058e0b0416280f501f509d64e6827393920062112c00302623fd476640f1801e0f2a074c00f0006013c3058567089a3fd42c88f2509a604c410e404f883a000c047836109960c5c266841f108a03a404f8181009e34d473f8d390166073c1b2846520c603e4078856d044a09be1738806844b475c36889cd04e903c60078e7f0302374c26084cd099634d483184b10bee25241a684e281d3000c00784cb011e0d844228317099a107c003808500a611942338417016609cc0af81a301e203e40748f5306ca08941248d05139a0964173832102ae09ec6f585eb0bee41144a4805704dd08968688003099a023c0d181cf0166132c112827580060cb413a8deb0d320c0a13ac6250c4627244a48ace844b0e1c11242738996211426689e904e614fc00c42738006073c0598d05139a34f44fc8deb014e16bc25f80b0810b132c1b08055082e021204cc09912be1db212ec25d003109be19d8b7f04bb329c7638b72810b21142668181227a03cc0cf8019010a35bc075c8c3118e14bc4604085801e02140758542839b2cdc5f7828d17c506d652d8ac7151608044da41b398b6332c5be8d2d19a9060e295816d80060064127807504d20f241a281dd16d205fc0028b710c16159c0b68423001e13fc2858f250306164428385df13561a0449186c70a72249a0b6c0030fc627948cd88b31ab222ea030c0030032001c04f8bf502be05b46258c4500c2308c2e4855d137630b413787bd082e2fcc61b849b1072311a0b6c0030032001c127809f1a7605b46368c730b923eec0068c630d4a105c63387cd18ea02cc473868f1b42084c6ce88af122234c449f416d800e0064127809f1a760f240b683e30d06237c682821317620d320b6c3c9000e006412784cb0306172465c8799181e416c09b81f102d9060e47381a5124905b64528d051ab222aa00cc00f15662ac4657816d189203bc5b68019196e060c65f82791a5a417c22c86f103662f5c1988fa5181a321c27e843b082e155c41c8ca0836705b462480ef16da32bc0c18cbf04f2417c37b8dcf0de2339400c8cb71a5a11642438cf518e241ec02882d7178630320c1c1b318e203bc5b68019196e05b46248caf02fa060c247865f1a5a116413f84ff1f42321c62b8cc08367000c0b68c4901de2db4657818320be1bdc6e786f119ca006465b817d091e197c5598ab121f6370c60681a9013636fc003828d1982182c6c8847c830703bc1358b6c8033000c0b68c49195e03bc5b6817d030632fc2658cc307a206cc6608019036a18143058bb5000e347c7a98485118e348c35984da836705b462484cb198632bc0778af516d9060e0b68c49195e03bc5b690c522b503be0b68c49195e027c65f80ef028a06046068dd30e9231c2077c09f197e05b46248caf196e060c82d81b3083e39fc07781930e5631c20d9ccb70306416c0b68c49039a32ba0c1c16d189232bc04f8cbf181a06cc0d78e7f1a6e321c38c8bd682db000c2668cb703062db488d8c0d02da1fb20c1ccaf099a32dc243827318e2097420f800704ea32fc13c8da30df21bdc26887c51582330c8f486871d1e060c22c84e51cc62f5a13ac0031566133455884d1198609d4660860b176a070c28f8e1f07b21e0a13ac4d11986) (ReplayFast.packedGroup 6 0x6dc25f81da8703072c0db806f0b5a130c20a437f80a2070c11482d70509074609381d086fb007c0804219897a131410580b4809705bc02540139f1e1bdc56086f1002613bc41c40f1886a3b5477440d78bfa017c21e840d08161b7c26a849108c502a61688376810b069409f8377057637bc17f82eb046e039c120406786fa194c2508158809f0214027850b06fe02a45b785c9083e001c1278067083a105c5b1826d07fe239c27280070b92093c08c8b710166077410c868f042e36843e7825911e223d407888ff0642035c78180328153107403381dd083e02a2061c02301860c5a1bfc04f0a16107400c837f00ce107c0038417007232c4651857d1f190dfe20f8007009e13946d186f90f8a02142e48cfe826304945ea40038262000a148c29100050b4e1698002801f000c007844486fb10e4001437b801e19621bcc5a5000507460e88002846b08d4001437790da000a1bac58b00050dce1bb8002815702ac001436fa0fa000a1b6c00f094906ae00781aa86d710dc0014369801e2002093c00f024d00b6007802c848b003c12243658906000a0a1c14300050d861b7800286bf0ea4001435d801e130210ec00f04390d36007869a867b448c001407180e2000a19cc88900050cc646d800285430a84001431f8a3e000a18bcb2700050c5600786468627003c1f6423f801e08fa186c00f0c7d0c1e007884086031d2c0014115801e045217ec00f0c550906007824085f7003c1eb42e39f82000a11cc00f04710b463058002859b354c00142c5a36a000a15dd0890005073e0e78002854b36f4001429b9c32000a14bcaa100050a5678f80028527003c822428f9e46000a144d11300050a065dd800284f736940014273892e000a137c5f50005097678b8002842b3494001420b801e17ca0edc00f2005072e7d48002839340ec00141c1801e17ba0ddc00f0bbd06de3f18002816702cc00141b58d2a000a0d9cdff0005062e0e4800282cb003c10540b7816e000a036c06d000501ae035800282b3003c21d40ed801e03b20abc295000502be057800282a7003c10a406580ca000a01ac00f006902d605a8002816302c4001413f99ce000a07ac1cb000502b60dd800280e70704001406f80de000a033c41d015a13440568019099a013c20f80671a6a085c73f87fb013e001c3ae80e900e503ae0b289f7198d01ce34181f91292331c2e48165049e2752033c41d0032003c027841f000e019c20e80eb01ea02b4266841709ca04fc268807316e617345b1811916e104fe20f800700ce03ac5b740f5800e142c86f40eb883a107c00380f501d504662a0907e81d7105c20e841f000e019c00c8b63000602b420f800700ce13345b584170906013c1ff841d0366055410b8d3d01e203ac13688f481e309b445340eb8432085c0758475059e09b447840eb84da23da056c41d083e001c03380a91695019e0338085883a0062033ca5d083a006403381b7076a000c007852b0072013c27284cd09a202cc20b80e9194e351c03985cd194609e404a86f913821f141438e6b0aae16e2033c04f09ca019c20b850b194501866228b4b189a0a3462340559826313c65a81db16e5013e20e8019009e105c13b805506c2056420f89c902aa096419089cd1a0a09bc0038061015a133408c84cb010a03ac5a58b7116e6170c71340eb801e27241908361109603ac0d1859701e2055c24c827b04b902b6030841f0032013c20b827700aa0d840ac89c90d1e001c09f8da1015a054c1388e8d12f206d20a9c00f0006107c00c804f082e09dc02a836102b227243478da102aa096419089cd1a0a054c23384d303161b3c2ef8f9309f61094856850c83171a8c329818a82b30c7c5138236827f018400c8361083e0154027841704ee13441408d8b13920554001800f0d1e273468289f91a7a1a6c003824f1c1e21b405a802300ae3eb40dd81ed04ce3fbc09f843b02b2163413f894912fe0cec139406186c2107c82a8061099a000c04f804f032a446c0ac813f0b5d0a0600184d103e61d2c05891ef070109f61f1864d101909de001912b0a4e01b46734275849e20c2139cb811caa2d9a0e1c1c3000509be0018d7b039e112a11dc32b0e290166001800f00b108de001822913da081443641c39362380c43641a585fa000a0c5c0030b5e43cc7454183987e30e41f08c2082ab000c036823719cd054e179826e826f003c001823f1d52210207cc2eb05ee0f9207ac24f003103a600780031272110405a405386020bec0eb404f8006003c0278053013e34d473f841d04ce057c074818b0ff607e40e184d11b1620741b5894918ee00646638c13196a17241f040e9883e014c20e80a9a0aa0182029c003026e03a4731841d015203e40af841f000e014c68f860b1ea63d1413381510162015c4f6824901ea00645aa8183169503d619d800680a7000c027813701d2134c0598417083a02a420f80530d8a273c07a815503220f6c0ce825902a50556001874b0166398c20e841f034a0f7c01882e702aa3e4a029c003009e04dc07484d300a602cc7318417083a107c137823b0c421fbc36191370e9e0ba40aa90d68477000c007841f026e014c20e80b304de105c73184670152013c11d85df0d0a06440ce852504ea3e4a11dc003083e04dc029841d016609bc02780e909a602a473180f9073a)))) (q (q (q (ReplayFast.packedGroup 6 0xbac17782ed00a213946138c73009e0be41a48e0104463774149900708b235048b381f5076e30cc1008c98819301447d08225018a053c06483df10e60d24160822100d601b418140c985e203240da414f85861fe40a782f70542055c1d783ab0b6d007604d8fa118e6014484d815d0ff200740a782f702ae0ce41d780810b6e380c36785490111053e062833f0bb6071c0e98240803b014402782e905aa0cfc7d6822b1a66053c00e415d818a070c028909b1f42057417682ef05d60b5417c8e2c82bb01447d08225018a03240da820d07be0b741a440c980a208940628435037e0574064817f169a21cc1668273046a08fc123420d9fe644ec1668273047e16ca0e1c0510ada146c10390f3052608ac113823f00ca0b54044417f831605fc0da414f829e02c204dc2850ace3e5c0da82d11fea127c04d8225009e014481f821f05ea0b9c17983510382222c8ea806482ff10d484c416d967221ba0b3c323135d04ee14e810681f737bc00340e380a203fc07d89c70c22038a083c32323a903960278b5b01ba00f40008b6f1f7609b42ae801908322d8c0728b710b7e10fc1458e4109ca059c0b4855302760d1416b810713ea0ae44f7410781ba00045b7804f16b63eec00c825316e22da46f78f41077a0efc0838485091a457c5a0410780022dbc2df826d009e2d6c5b483e9216a041c32f86cf16e504ee5b8800116de09b45b48a5316aa04ec2198003168105a6028837f0386083411b416781ba00045b7804f16b63eec00c841916c603945b8843f0aba2da41f48b2f1d6e2d4c3b88b411e5204445b5411785d60ba414c40e581ba00045b7804f16b63eec00c841916c6017c2ae803d16d2293c52980e5050e055c08b80b10046005c0358361045a059c2668b6b10721dc41fd8eb709ca0a5c5974167802e00045b7855d04da013c5ad80dd007a2da45a58ebf165e0b54700816d050a1b9c6e88168822f03940ab8287016603740008b6f009e2d6c7dd801908322d8c0b38257022d059e0d48287016603740008b6f009e2d6c7dd801908322d8c1368b6907d2293c529831f059a0a545a58b4116d612340b3843d1e99045e06e805f00022dbc2ae826d009e2d6c01e8b69022e2d2c75f8b2f00a20b540b686e700f604740b48b551c5a19b4753416d9a361dcc547416982d20b5406e800116de013c5ad8fbb00322da4856832d168218cc2538b7282d300045b78b6906460f6c8568b73094e2d02072c0dd00022dbc0278b5b1f760064059841916c62da45278a53027e02d4011806b01ca0ecc0b4811716963afc151829f165e0c8c8938285070e3fba08bc00116de15745b4804f16b6293c26680ad16d62d0421e8b5308522cbc1b98b5481cb152c11683c10b6d03760008b6f076e00640278b5b01020a1c6ed408180ca04fa000c16d16e203940278a5304fe045c0328367009200ec09f82bb00322d8c14385c30a260ddc0d28def0ac6265c175823d000e3c9c5e387cb00b2047459788850002020406e4117822e039413f816d16e22da40278b5b149e294c268867b1d922d2c2cc859500323afc2848ee90b86093c59780c711ce046612e8164822f013c5ad803d01ca2da45b9811902fe133408b8b4b16820f440b38711091a3f1459784590ffa228412486ea82ff2dcc0b68b7116d2013c5ad8b2916d504660b68b710b8a013c5ad803d16d2293c52984e507420fec08c824f0ee22d8c3dd878b0a220e0c239821b16d6121c0bf421b86d20d8a0bfc443097105b60728b69009e2d6c5278a5305a2159c242827f10923c048698fa11a3e2d0432f864f04360b84272903f05560ea434f8455165e01bc01d8221020600f40af8c5281cb2d545b4804f01ca2cbc2358885030a05b45a581a70792268c1c5829d04c6048c032804905763564003416d96d2013c5ad84cd1e962daa072cb5504d22da452980e51696133400184d116d62d043b28b7281cb2d541178b7101ca00641a6816d071903961178b710516158c5aa8b6902fe09a40278b5b07d2140c12c8b6b088603943eb8ebb01aa2d04392865f0e7603146e185911f5606a421a833484b318345b88b5504d22da42198111168108be5b48b5502fe01440278b5b05a2121412c852b06ce1064281803d16c63e5c32f857108ba116c134804f16b62da45288a4d045e12ac2ee87970f4220e47568b6b011e2d0212cc2d116d22d540bf81dd009e293c529816d04ba00ec058813f23360e8c26980c3088e37345d989ae82772dc45b785bf16962d541e482850cba0d044f54117809e0a9408b407580ea04ea044c07504b1001e0448006826b04d4003412d825a001a099c133000d095612a8006810f021c00343b78842001a097c12f000d01160228006808f011c00340498092001a032c065000d004e0be8012812f057c04b43b584da3d921b9c2ef06e509f60ee827c85f30ba428b402f8f5a00ba09bc625026d05ce0b982f886bf0d7c0d341d5828a075208cc24f02310ec60be848e869b170c25b411f82e6047a061c0c5018507460e8834c8477188411d437986f20d721d4c48d076109be13785e6874713346ba43a1813e26fa123c06d048d0226032808886cf10841b3439f899a03d45f9439b809e2a5a1ccc04f15310e460278a9a85030a04551438380de1052190c32107c909c60f8827104f21c3470d43818702) (ReplayFast.packedGroup 6 0x1be43e286f107d213342ac8fe100ce37b429b8c9e80cf13341b285bf126636ec37c87d10df632b464e8991088612cc2d5404d982e0062012c00d01c9008602481350435005617382f107c9003607580df0042005426981d50302374c1bc800d07c6193448b8d5d1426306200ac04f002a320c00a80ef0832132c01080eb009e321463e855d20aa42c46314015804203bc01283b7099603ac0268ebf0d4a166c20c8bf520aa005427181310e92063c60540159d7e2fd482a815f002a319c5e78749031e301200ac43d00be00f47a4845b08ba121c1f4855d1eae3d6406a86e70efe1dc43cb801500fa10341fd8f6b0cc6266a026c3b7083232b464e8bf520aa057c63683c90f32302482d865103ce2d22010c0ef0832037c075802109962fd482a815f188a30dc62390f70aba20e48a7402181be03ac5fa905503aa313c2e58bf302be00842468146804b013482a80df01de0edc04e8069019a039c09f8023016a09940d280eb001a132c012818f04a2075c0f591d507820a8c08282130376350c0804025801a02d40d4813f00da00940af81a50832013c0df81a100ce05440c58159048a04141e183191ab245640f284e50e4e1cb43948113062235a43368c6518d63a345a441059ce20a8a073c0ef076e0334034809d034a106406f80eb037e4154082818f016a013c073824905460f8c26581ea820b03ac06f80ef076e03342278651115e16fc65940cda0aa03ac06f80ef013a057c03480b50352013c20c8105019a043c08d8379037e0ccc08f8c550b7e0a2c4f8411f866619b40b98dfb0851046e6128c29091a10fc1da410f819a037c02780ef0832041403480b501d60e7c5f9905b1846013c0878c2f186230d421e84872211043e622810f18b2161c5de410f887a121c6b591091781033606f804f01de10640828069016a02740af80eb037e30e462085bf20aa060c610839f2296453461d4069a0aa037c077806900da0a641df8f41004a0a1c04e815f01d606fc06684d3021e31342df8c23188a311c7048230821f069406f80ef076e045c8ea806900da0a641df8f41015e008c1438265013a1064075804f021e154c363854d029223340ef8925124615dc494410f82be06fc367865f0376350c6f28685048a38e4294860f02b2155408084850492043c25580e6821f1e7c3cd87431ad20acc0c4807e81cf32cc6418c9d18da16fc20440cda0aa132c34184691292313c0068cb480d3045c04e8265034a03bc06f80b105760ddc0e089a1001e1fac6f782ff047a05140348059019a066c04280e70a0a13dc0d58127099618e450440ef81be03ac02781bf023e04ec07783810bf503be69d8bf5009a013c12e85fb016204fc077818f01860c5c01a801f0236043c1c190070b5a34cc71b81da81df013c2fd825d027e02c45fa8d3b20aa01340d0844f03a605440a68159006a054c2ab84df0ade083c1c1847f0bae1a1407785c9049e078c72689d51b0e43da09dc11f009e04ec1b585fa8277047c027804d04de2fd40c0825d0bf602c4042833d0419047e5fa804d01be019404080b10576047c00783771bde087c0c0411f9a76013403280b1022a0aec01d8bf501be047c26581d720b6053401a8153060e083c003904906562724077411f9a76013403280b1022a0204027826f20aa2fd41f1868303aa0684099828f0c7a188c4a4813a81bf02f426680eb009e037c08f8bf520aa057c64184d1035a121c2468c02835b157450281470956172c3cb81ad1979051e5028dc521e1037e06f811f83922fd206fc11f099a32b40ca80df223a04c206fc0bd01bd047e075855d037e047c21e8147041220e43cb8687032a02f411084d1182508862ae842916a641545e24209887a02f41048c08828f10f40ca80bd009e051c108820989260fa45fa905502be10bc6364147832a157422f88390f7a3a242688bdc823f06540a380eb037e047a0facdef03d2001a08fd05517ea1574027819508d602f426684d101d21a0c0fa83b7007a0fe40fc87790ee2280439c8ce51956301c08f8c7683eb07d4726801883eb2fd403281ed016103ae65880eb032a2f6482a80eb017a31cc0278431191103ae625820901d64154027822120b607d2110cc730f5632e2075d05518e61334265868307c6312c1e480eb1251083602785fb0706131c26e81588413415463980650102011405882bb013a09940e08115041205140c08133041a0ddc6f7821f847a03b4003420d850e132c106828e826704cc10dc255000d08365648ad1085629ea104c065016201141328115013a08240ca818f062d082603280b1008a099482a809d03da0edc040828700ca02c402781bf034205440a6815902a600d42ab84df000e07fc107825f20920cac39a89c90eea332c64d8eb717c907d60ee888d08d6113c0f888ac837f099c69d81be838f010471d903d07f5070e032813300b106fe13580e4836b0e5c0bfcfad02ef0dec1b7415d865647520abc4190031053e2ee825e82770274059804f00ca02041db813a822b043c08a8209000d04ee14381c103da00640158ac5191a00d417e8ddb029a09441d18cc6819332146ed8cb8814b069c0bb88b48137074c0598302803b007404d8fa1044a03940528c73011e013c062805101920ba416a814f0ff20cfc2e985e11a66143c08083b70276381a0a7c2d505d2)) (q (ReplayFast.packedGroup 6 0xafc6594069805e00840348bd9001a397c072406983ba013c04f806905c601bc03280270a5617ea034c09f01ca00bc0798069036e106401d81a90032093c72f8b87175901a626684d1007e027c072802f03ba01a40138e791cbe25e45e7406989a2019405881a900d22f7438c8c1280d3019405881a9013e03941f4806902623a445ed4069899a1c647d28c0a80cf159c0ce90d680c7027c072402f8042133401786250c462ad45558aaf050213442438ac507de3e8c55e402f80a206542668003005e134401f81a500c60b5c0cb8d5f04fe3eb415d8e4a80c71334268803f00e2069407281dd04d6018c15d813f06ee045c6f78243047a016431c810d000e09d4013406381ca077402b8065004e3b1c1278c9d10660cea01fc5671a3e3e5c13f8791043900be001819501ca010401084cd002a013c65c8cb1181e05c4025851d18e602ac6624021807e15cc00680e5004200641db8da30de200bc2668015009e10640318281193e000c1468c0500d2012c0558c6680c700fc2b9800d01ca008400c83b71b461bd43ba827900820054027891d07f20fec124845909ca05a47c38290807f15cc00680e5004200641db8da30de200bc1f48419007e04c40fe8bce807f15cc00680e504f2359c01740218ae600bc275803f004215cc0334021801a039400a81bf1dde35dc0108a6f063d00fe2758573001a03940178015007e06fc777806500420b8c18f82d902e229e201fc05109d615cc00680e5037e3bbc0328081025e0aec07d402f8ae600940178da30de213341f48aab007e01b405982e3195a32cc7958c08807f00bc13c8ff708b21f74272803f1b461bd46b486f1099a00546568063057602c4171827b035230243ed8bd304ae01d2031caa5099a32b42728d03007a0fa4037802300ae3b6464e807d087a3edc125840d08922d1484186df1812121425984b5015a0cc451688d6807f00bc6d186f50eea34ac00c402f80ca0b8c1db8063008206fc2ae802f1c863052017c57300ca0b8c0318029010202c41db803b011e32cc0df890b002a01cc817877b0df60d64046855d025e011c0ee803f01661dc415d816f005e3c6403b8c6880c70edc04082870ae60034031408f876e019405881a901020a1c17181dd009e023c0ca8063076e01941718041017e305c60a40d3805232ca05fc04f03ba019417180b103520edc047812f008e001c0aa8459057606fc017c0410aba012c7218c79158e065c017408f8ae6084401f800d037e221402087db182e2f7a046c029196629c4010828e80ef0054027899908d60dcc13d40759afe4392013c0e519f2134400d8027003210641b280771976332455d8cb3159a09ac03a8c7504fe23da03bc01b01ca13440748027003210641b2808d19f200542b38f6d05b63e8c7f982870a22152c2a2831f1a3e3e5c1a7826719e21bd46b486f11a061be439c8eef1fee17f4182808f126a251c476861f089218bc05f87e500ee04246a5847708f1023e1338cf10dea35a437c87390e863bbc7fb80d3055e023c49081f903e607ec14483d9101622fa069ce3b05621ac4653408f8892186c2fe82af017e023c1d683a7122e07cc46840bf807a01ec005814e811f0424167830912260a24493408d99f200f44a189330c3601d416d8fa3127e152c2a288e71a3e3e5c49b8267069e33c448d86f5074e0c246b4805b22a901d6659803d04d63b8c7fb8eef0de217f42248cbb194a177441c4027804e13442e28cbd051a32d2013c4d101d233e42b9803d003210641b289431266186c1358ee30ac60a2c7fb8eef0df217f4224873904c2097c32482030f09006e07284cd20ee1bdc560826b002a009c5438075011e2fcc046909306d2159c32f836d003501d626684cb20ee009c62786f7158209ac0e7803d189a17140e8811117e6445c0de9093024a11646278a8720ee1be43a1826b1dde250c27286ab124a0adc180810701f2449c881403784920474876401b899a00dc00d826b1fee01d452e857a80eb30e422f8bb68037133483b86f51ad201d400d8b391c4630fa00dc26b1dde13947fb845920ee1bd46b4801b187901d606784cd04d63fdc5f990770dea1dd46b486f11a063394258857300ea096c6288c3d091a017c5a480bf1c7501d61358eef09ca3fdc22c8bf320ee1bd46b486f119ca00f41278e231c5601f461c811d001212bc4508ea30666308201bc4cd04d63bbc2728ff708b200540958c451096006404684cf06ea3d4c08e856701fe06e416e8314802b01d40af804f06a2034c01b839b154e00f46bc83f901ca1ddc560801509522a44246819314ed005616189190582243c1a38353123e24c40fc86cb002900de069807500ca070401b8045008e058c06a80e5154e2a0c1aa8aac81ab019405881ed00e9034e07380d300ca011c0e040d3809e039c03a835105ce0bd416082c700a204040fb91d480eb013c48a804f06a20b9c17a82c101ce22f406a807501a629aa073d08b0735035603281c101aa0b8c02280f281ab0b9c17a82c70582013c1a880d50272039c53580d30d6a422c0bc8a9c81a7243c06988ac81cf0b9c17a82c705820d4406a8139117a22e48458a6681bf16340ac40d581fe040c8ea8046819b05540444067801a019c0728b390031019e26681bf08320edc0128dbb0de2019c6598069997643fc65240679b76) (ReplayFast.packedGroup 6 0x13c616826b003a3bbc272804b005a09ac67886f50eea005c00c8c4f1a561fcc625404b84d63fdc77785fd19e21bc4048801b0a561064622845b150a2a0461b804b188e20e42b08c4c809709ac67886f10122006c1f48c47090e022c036401d802e0f0c00e804b00b300b4046836704d6019405880810076029402282771ace0344023805918c231740c68c4280b319ec26581a5022e0e74061805881a3013c5e090f908d62efc8e48bb6814b0e8c269867b20f23e5a025c08d003a0edc020804d189501160148c54803b005c072804520a5005e0258017011a00bc0524017809e30b4025803d1846031c265802f01ca41dc13586f90de21ce46728c45030e311c06884870332473c80a865f1772116400e81a317e6005c0a140c7805a313a052c01b00c101b683b86f11a06166c2958419186e01b443240739b560062025c3c31846031c06b804b030e024403282bb016202040858285014a0ddc6f7823d1ae2019402380730472226407688610695029661180c701ae0244142804b030e019405881a905760054027810b014a037c6198a7f023e2fcc06e809a81bf308c06380d701220a14052804b030e0204143810b1b061be439c854f008e02cc03282bb03a6226406e81ff1e9e2a32052cc23018e035c02581870122042c6b8404b9846031c06b809100ca0aec00a804f021600a45448c2f18aa0a140258bf30136029406ec0470265035e00680dc818f308c05f809f01b902fe62280bd811a00b413580651ace476c272801506ce02c415d8c4f17722a1c2658047018600d409982050606045403340ad85c2040a055c0ab016d022617b82e9011102ae14381bf0561029e1f48d0300723df406b83f880db10f4865840c80273e3c37a8775040200e422d801307f500be04f800c804f00bc013832300e5019e68f806706ed00b60df802d015607e45fa804f014e11ac055802d00060e440568885117a000c0278b2d16ba00542c4818505c6074c5a8806d1b6102b6027802d0006320c027802d099a000c05380ad190a2f2c2438cf30cd21994631827f1911029e05580ad0d4a0c04812802d060207e40f9830b014e02c2055c0ab005a133435280e9129200b426686a501d202ac23880bd0fd223ac1578928817b1a9426680e90fd21adc354892a816b003414240ab805a000c26680ad002a013c35280ab0c42180c6c78d0d0c820ca405a80bd05b6045c15140bd85d20bac34182d307260a6c2c489ae816b039c0dd8680815700b435284cd016a1e0a016c0ad0d4a02fc01680e701c602f405581bb0d02180c3c140ab81c61a9405e89490fd211c407c82af0d6e23aa016c0bf015a1a9401684d30296068c05580ef00ca020402380b101d6031c06f80650576020400a8285053237bc1b482ff000e40fc08640eb80ca02c407580df87460a12055c04f0d4a203413e801b112100b605f80ad0156038c01680df01e603ec07e80bf1c4d03f6027801b185903ee02785cb01f20f4400d8c3281f31a9449486a9017a24aa079c27f0159037e055804f0d4a0e4c1c780df1b1e343407f80a705d634cc17080a90a29037e35280e3017a1e0a016c6a5017a1a9406a8065016202040e78015005a25241d1804701e604cc147402d8d4a0354016894881ab011c1db80d4805b019405886a5097e037c016815881e717442ed867e81d701940238035047a0dda055c0eb0d4a03cc05580e881e703ac35280e901df06cc0b080ee816b1d8442880b481df013c23588bb117a0f4435a40eb809e11ac35280eb07260e3c26984b1036604c40b088b91176232c83886af118d03ae35284d3015606cc0b088cb11761aac46440bf817e038a073c2830019038e35284d2817f1a9405680bf005e0c941f1838920c606cc31480e303020582071c6a5015a418c013802f064606cc180902514aa013c07140d58c7a0cac1948006815b0354056890281ab1a9405fc0e9017b08640e840ad91fa1aa435686b1120223fc36488f2815713341af407d80fa01fc02f8be0813b18043ad408f84f20d5a035c40b0ab6118a011c4f51692329a00bc023002e01ac8c391d501f902360278c2c8107013c6424077883230da03ac23d113245d2039c047000d01a6091813080cf01b40328fad1c060c6c0444043827e02c4022809d04ca003c08a82d102a20c5a01fc5c90b8614ac001804f04ba2a145408c4b189a3114058813f07460b440d48287188e121404f80e50106359c5dc80c300a200d40ff80410b86173483b8ff70df21bc437a845b08ba1d0c39c878b0eea097c1fd842709ae159429d84bb0ece0ac41d2816a805f0c041f2402786020c82010c0291999000e010800301c9008601f800c8007008401f80270006303c01784e502e23bea001cab5017a000c0728e5f17b100fe031803f09a21334074802f00ca0d9c01d82e300ce010c072804900ca1334171836709a203a401d806701020aec6f7912b0162337c00c8007025e07a470e813c8087019405882bb010201140fa809c804f00842668cb109a203a4013804306ce00ec03380d2808700846588ed3007f00bc2728b42804f0084658802f09ca077405e82e300de019464e8027049e0fc2017c02103ba00bc0348cb117a6027c02180e5007e0b8c0378065193a009c896848b1cf100fe01080691962134465a84cd195a0fa4604803f0926))) (q (q (ReplayFast.packedGroup 6 0x35a026c051076e132c0be806501620aec0df804f03ba030c18b917b022a040422c890b1a5a23f464b85c9193100a603280b1009e266483d84cb00a500860048081050e019415d800500a204cc1db83c3007a004400b8029009a01940588081037e005467886f90e7200843868cb080430a1c5638085004207fc05982fc809b005402781dd153e32446478c930136172416f8097118900261e18005007a0044027804d0012320a008c04f1d9209740084009802e3e3c37c8739009a00e400282d700a2013c1e1807b039610641438c8900321724004407b802e01347c786f1007a013c644804f18fa157441c84cb1909013601c8017000a0b5c01e807b037e33c437886f719ca373c01b804d02fa01fc03e915680ff06fc20c81b700e600640d4824f00fd013600282d700f606fc01b8039193a10640268cb0806f33c437a87751ad200e45a4891d07f200dc7774085837e3d3c665401185ae19ec7288191002101fe6588d7908b241ec5c38c0e80fb0b5c028835508b241ec5e18c0480f700f433d8005078609fc7289169203100f601e805b805a2b1201ec05b002e193401e800505ae0f0c03d919d06f601fa03dc07d00b600f400280170c9a00540ee807b010a0aac269408584fe0b5c02880151f5a3a5468f808480f709fc00282d700a200541e182d100f60c347d6808480fb00b402d80170c9a00f413f800505ae014402783c31a6601fc170807c80ff467413f81b502ee0d0c28180650112380203ec30d005608aa03dc27f05ae39441ca830d02fd016e00280170c9a077415284d2807b00b400280170c9a374c027803d054a41ec65e81bf08b203946968ff7192900f600280170c9a0b5c6e9803d01ca0106045802d196a00b40208f8d02fa1bd46638ca71ad21dd477e800b076e006201ec03b005a005c002864d1ba6013c20c81bf0032093c01e86e700fe2dcc6468cc703c201ca01ec02d0de62dcc01681dd00720262008c1772339002e01c886507f62d2401b83f8801309e42ae8f71012e1f02002c00b0996005c050804f08d6002401e8005005e0394008805b054e09e404a86f51ad201a45a4875300f309e401e80950dea35a40348b4908be1e72034c1230ca201a45368a6900261e7202dc01703ba016c0f882790389016e00b81dd089e258c02d801719622f4c13c83d50aee05d41e4895b12ca252c1c98c6c80b700f400b8fd302fa0d5437a81311ad21c3c06d82af1ebd004600480050016005c00883c900b63b245e2405b9f4a3b246374011800a005c00583c91d9231b2004c04f002e00240058005079232247648c628013001420c80a1002209e400b8039012a1bd46b48079009e07740178413079e0f241e2870f00fa01ec12580bb0012017c02d8c7f17922a546a78f3f01b21d1c23082ca80f302840278d87002d0046017804f16b5001601780e5000a004402ec04f1905004605080390032093c00b8005078a0f241e7804f03ba00bc2098f8d0dea35a438780bb0732361c5e580790012017406c809d002102ee73a8a64800b006401780170142002c1e480bb0f6e037401e8e2b0dce1dcc0028ebf07f62cac27287f2800b1dcc01e8b570cf6037c5bc800504ce16642728e7b07f9037e13f90d281bb1edc0d88b771d7e2cd205dc0a1005e005c02781dd017605b413884ce8177005c05083c9007a002c05d81e1108e38aa05dc4cf1df6139409187f31789028600b81dd00ca028405d80430019034633c86168177013c235801703ba028405d81d3009202040df80d701ba03440f080df115a24b409c82af064e238206fc8711109037600581d3076e019405882bb0102005400b81dd0786069c0a8814d000e23f415788d902ca095447c900f11f614b400c40078166012403280b1010200541c98153000e08ec10586ce81a3034445a40d780ca0aec1bb8def00ea001a068c02d009e11ac45e80a100ca02c415d8015002e07741e189af042e084c0a982551182355404d90490bfa22fc31088a3117204a446340bb80920194058819f02c20c5c08a81bf11690286265800b803a00b400b800b197a024405d8065016202840d48131005a077402a40bb8116005c00580a31fa61bd43878d6902fa01041e283c9079e04c422f8123017600441548f5e817700b47e986f50e1e35a40be80411cea117c6bb81230022038400480bb0bfe01e4165824b0e8e2b0c6a740a3805a32d2005c02d0116005c00580a319a200b413c8be31ef21be43e28f2d199e10641db8f7d1955028e0168fa51fa62fb437c86f104f21f1405186db10722fa420c8bd0814700b42ae8bec801700b40458041002e19342b98cf900163e947e9848706aa29d437886f7183e1174560865f1e6e035c5f786430abe028c3fa8232801700b406880170c9a00545f18acb1b4e1bc467286571832184c016808b002e2f8c6d386f51ad21be439c8175008219341e182d119a609ac0148d0f0246002c13f898900f1034601680910116005c0ee815f033e360c37886f71582034403280b102a20b440ac855701ae00a466940d7805a0fa475087d717dd034604580170c9a09fc016815f1b061bdc56080d117c6048c2678ccf1efa106465540d1805a02447509133039a197c7d0408b805a022a052c0031919022e0278c8c802f005c025c02d0006013c1e34017802e007601780e4802f) (ReplayFast.packedGroup 6 0x3400b40258046004c01280910116000c051803500aa3e9407a8084804b022c00180c7001e0014023813301aa022c0018027019e024402d8053002209f416b803300a1008e0d4801280370a1c007401580160aea009c00b0161003e002808080170194002c015001e017c6d186f50026000c0058d69000a008a009c0050115002e007805f04f2001400985730016281434180b51201002e00282d70016022c00a800f00be09e40028003006e006a005c00500be0b5c00a800f0ae60102002c005001e15cc00680e5004a01ac265800f1b461bd43ba8d6900ae00e45a4806905ae002a01cc057002a003c6d186f71b9e1bc467280390026327c100807d00f1015e0078573016a004c0be8015001e368c37b8ac10de209e43ee8057076238f42ba883918cd015e00a800f1b461bd43ba8d690df21d8c13c8013193e31bc0e3866d0592015a035c02500d6132c041406b802a00f41f5800f0ae600340728013087a121c0ad4025802a003c2b9800d01ca368c3788013004a01ac01e90ff010501ae00a800f1b461bc400983e90006311c0fe8c36804b133407e4015883200160078573000a0092009c01301ca0054002c00f000a006202fc01301c9005620c8c9d014600542658cac802b003c2b9800d00ba000c622805d001e10f402f8aa501ca368c13c8f7d1fee1bc437a87dd0bfa340c3ba84e900d6029a009c00f0ae60032007c00f0026018a008c015002100b600a8612800b00140474023805a008a027c04f0191015601680548127005409b4089802a08ea042c02d197901fe00a8312806700b4019407b802a1c5203bc015048101c602783e680df0014850406d802a19ca033c04f08d5018600281e480af00141b84053800a249a028c0051219013600288f2807f00542f5403d809e31f201ac02d17b900ae0278bfe8043001415a401f800a0ac200dc02d1885005e0168b728027013c0078013002e320c64e806f0832000c6228edf0dea1dd46b486f119ca1be439c803900320fec8178e2b09ca116408e8651114201446368143066e302465980c506fa347a00bc02d000a004c01c8091001e012c00b90770dea35a43ba801b189e329c015806f0832006475f83fb205e38ac5ee84e508b204744508e3318ee0f8c0d18c1306ba43aa00dc0170026012c135801b049e006403b8005002e003c00990770dea1dd4135801b049e006412486f71b9e1be43b180391d7e0fec81784e508b210645e78ec918ce007c4f3811d1be5007e002817d05020b2416e8371061e197c19783330b22079460281a90195006e00290770dea007c37c874305620a1c37b8dcf1ad2006c0d480b700ae36d200dc0050096006c61b401f82ae001483b86f90e860ac414382b70dee373c01f8005042a06a400dc17d03c9005e02780050026012c6168c7d02fa3e3c37c86f70e86373c20c8019049e09ac1588287042a06a40f24013805a013c00984d10149004e02f83eb00720244007801700363e3c37886f51a060af46b487751c46007c7be8b490a320fec1fc811d0242187c22485fd08b2004c09887870f2a1e4c3d784f109b21b5c05c80c10282186200fc005009e00547c786f51ad2388c00c86f71582373c378817d0722007c6428839226607942ab865f035e05642c8899d17fd007e016804f0859006e0278a5d185a09ac048801b1dde3fdc62380190bfa01b40304017988a013c002802d0072003c6418aa9154a32d47be8bd31dbe1be437a87631ad21dd47118e3b16920fe41fd80190492092c126811d0242116427285fd1d92279c636826b059205ec18782e506e1003e658802d004a003c004805f00060fa401c90770de21bd468182bd1ad21dd428c861f1896331c00984cb1971003e6518157004a0024001800f184e0e140df8ff708b241ec153400f800a0094004824f00de00e404986f90dee1d0c6e780ab035206fc36981e5007d00260278c88800b005c1e4800f00ca02c400280470102002401e804f002e07741e1801f013e132c0618035047a02a48cd8dcd025a070c0438a45135d007e007800918e60edc13680b511fa172400c400f801200f400280170792003c00f815503ba013c01080cd011234ec177831b064e222c02684cb00ce030c08c404d9a6631cc0df8d4321b6472a010c2490832008400681bf01ca2474633402182aa092404f80e50aa200e468f837700ae36d437386f316b1007e0078249002e077401e8009079200141338213016a007c04f84cb01ca030c02981531fde015c0af833a801f005c0ee803d0012001403d8a2b001e007e02780b5013e132c061825d0bf6014400f80b100e200d41688567041e466c0568590801f005c0ee803d00f628ac1e182a3000a14ac03f814903be233426580af0186003c00f804c801f00b400b803d00120f2403d8a2b0a560014067835b004218c4363800f016901fe016801703ba0f2400280cf058a47540ae831d00420d6c026400f883200f4265836507860e7400b82a3000a00540ee863305b615340d2859123aa03c40a481e103be26bc46680f7001d01ee15482ad11cd00260028dd300120392029c02d0a56005c0ee82c502ba475412b802103b2013646e82af1221008647482af127d004603282bb00a500261e18005007a004416b8051002a005c0ee800900ca020409982bb004200a402680538136)) (q (ReplayFast.packedGroup 4 0x540df800b04360954191800101ae01c40b381a702a20534003804c8017003c001800500960042000c00b0026000c0078005009606fc0248015001201d4044807b03de0c7406b8019009a001400b8003005e0004006804b040e0024033801500760d944a2820f050a0344036803f0d2e1b3a00cc00f0016004c002804b00060074024801500ea01ec18e8087037e44941144015803a005413c800115690056002804b003a000400483b707222aac3a68d6700e629ca004c0150012000c00780050002012c0068049018a04cc03b807f0ba2176c31080290d0a00c4367400983a6000e00283b70002007400d8019000632c4607800902e2360c77d86f90e8606fc010853b003d000e0df801d0046000c275884b05b1008e002801d0046006c000805d005605c4246803b007a0fac7a6843d009e005e265800c8003002c00680050996134402180010046005c012802702fa41dc6ad8060804f0014069800d0046009400b84d105a221ac7fa872700c201bc425802d18d9009602e8023002e05f40308ba90e4d005e00684d1011a00140068367007613440318017008a0b44223800500b202fc6114017800a0054007800b001a018c1b3803b09a2132c13580bd1ace2ee45438c23008e030c02c83db01261b1417d8fa3034900360128063004a) (ReplayFast.packedGroup 0 0xf005e000c009804b001a001400e80490012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26961 : (runProg 6 (evenMask 217) (s26961,get4 s26961 0) p26961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h82 h85 h102 h103 h104 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s26961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z5721 u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u100 Z1753 100),(R Z7356 u110 110),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R Z4456 u120 120),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1140 82),(R (R Z6321 u44 44) u108 108),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z2220 u108 108),Z7740,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3207 u110 110)⟩,⟨⟨Z509,(R (R Z4811 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1392 91),(R (R Z6849 u44 44) u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2579,Z3385⟩,⟨⟨Z688,Z5086,Z688,Z688⟩,⟨Z1537,Z7036,Z1537,Z1537⟩,(R Z2776 u38 38),Z3645⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4000 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z929 82),(R Z5864 u120 120),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z7435,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4724,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1205 24),Z6554,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u101 Z2322 101),(R (R Z7778 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3262⟩,⟨⟨Z570,(R (R Z4851 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1425 91),Z6883,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2641,Z3449⟩,⟨⟨(R Z720 u110 110),Z5136,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u27 Z1554 27),(R (R Z7154 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2813,Z3749⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4046 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z979 91),Z6028,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1971 37),Z7459,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z429,(R (R Z4762 u8 8) u72 72),Z429,Z429⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6650 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u112 Z2414 112),(R (R Z7828 u44 44) u108 108),(R u112 Z2414 112),(R u112 Z2414 112)⟩,Z3294⟩,⟨⟨Z618,(R (R (R Z4899 u8 8) u72 72) u120 120),Z618,Z618⟩,⟨(R Z1498 u85 85),(R (R Z6925 u44 44) u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2670 u36 36),Z3547⟩,⟨⟨Z755,(R Z5336 u120 120),Z755,Z755⟩,⟨(R u91 Z1598 91),Z7200,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2864,Z3813⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4198,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6142 u44 44) u108 108),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2136,Z7488,Z2136,Z2136⟩,Z3161⟩,⟨⟨Z485,(R (R Z4790 u8 8) u72 72),Z485,Z485⟩,⟨(R u27 Z1365 27),Z6744,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u121 Z2529 121),Z3337⟩,⟨⟨Z672,(R Z5008 u120 120),Z672,Z672⟩,⟨Z1514,Z7000,Z1514,Z1514⟩,(R u37 Z2714 37),Z3602⟩,⟨⟨Z789,Z5431,Z789,Z789⟩,⟨(R Z1654 u88 88),(R Z7280 u110 110),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u121 Z2939 121),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3978 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z910 82),(R Z5743 u120 120),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1786 u36 36),(R (R (R Z7377 u44 44) u108 108) u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z188 u72 72),Z4536,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z6328 u110 110),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u37 Z2281 37),(R (R Z7751 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3211⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),(R (R Z6864 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u82 Z2585 82),Z3403⟩,⟨⟨Z698,Z5091,Z698,Z698⟩,⟨Z1541,(R (R Z7061 u44 44) u108 108),Z1541,Z1541⟩,Z2784,Z3666⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4008 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z933 82),(R Z5871 u120 120),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u37 Z1882 37),Z7442,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z3073 u44 44)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4737 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1212 24),(R (R (R Z6631 u44 44) u108 108) u110 110),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z7784 u110 110),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3266⟩,⟨⟨(R Z589 u44 44),(R (R Z4857 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1429 91),Z6902,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2646,Z3471⟩,⟨⟨Z724,(R Z5179 u120 120),Z724,Z724⟩,⟨(R u27 Z1570 27),Z7177,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2829,Z3757⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4132,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z989,Z6060,Z989,Z989⟩,⟨(R u57 Z2067 57),(R (R Z7470 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4766 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,(R Z6664 u110 110),Z1307,Z1307⟩,⟨(R Z2434 u103 103),(R (R Z7832 u44 44) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3303⟩,⟨⟨(R Z643 u5 5),(R (R Z4903 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1502,Z6936,Z1502,Z1502⟩,Z2682,Z3564⟩,⟨⟨Z764,Z5403,Z764,Z764⟩,⟨(R u24 Z1620 24),Z7248,(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u24 Z2872 24),Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4242,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R (R Z6205 u44 44) u108 108),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R (R Z2164 u108 108) u110 110),(R Z7699 u110 110),(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,Z3174⟩,⟨⟨Z492,(R (R Z4796 u8 8) u72 72),Z492,Z492⟩,⟨(R u91 Z1379 91),(R Z6758 u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2547,Z3353⟩,⟨⟨Z676,(R Z5043 u120 120),Z676,Z676⟩,⟨Z1519,(R (R (R Z7016 u44 44) u108 108) u110 110),Z1519,Z1519⟩,(R u101 Z2732 101),Z3614⟩,⟨⟨Z804,Z5452,Z804,Z804⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7289,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2944 121),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3986 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z918 82),(R Z5807 u120 120),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u100 Z1799 100),(R (R Z7381 u44 44) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2980 121)⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨(R u21 Z1164 21),(R (R Z6506 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2290 37),(R Z7756 u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3239⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),(R (R Z6868 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2594,Z3417⟩,⟨⟨Z703,Z5103,Z703,Z703⟩,⟨Z1545,Z7124,Z1545,Z1545⟩,(R (R Z2800 u102 102) u120 120),Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4026 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z5996,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z7448,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3089⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4751 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z6638 u44 44) u108 108),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2382,(R (R (R Z7820 u44 44) u108 108) u110 110),Z2382,Z2382⟩,Z3273⟩,⟨⟨Z603,(R (R Z4874 u8 8) u72 72),Z603,Z603⟩,⟨(R u21 Z1449 21),(R Z6911 u110 110),(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2651,Z3517⟩,⟨⟨Z729,(R Z5183 u120 120),Z729,Z729⟩,⟨(R u91 Z1584 91),Z7187,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2853 u103 103) u120 120),Z3784⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4144,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1018 82),(R (R Z6075 u44 44) u108 108),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u121 Z2102 121),(R Z7475 u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3138 121)⟩,⟨⟨Z463,(R (R Z4772 u8 8) u72 72),Z463,Z463⟩,⟨(R u82 Z1344 82),Z6708,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u112 (R u104 Z2481 104) 112),(R Z7841 u110 110),(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,Z3317⟩,⟨⟨Z648,Z4918,Z648,Z648⟩,⟨Z1506,Z6982,Z1506,Z1506⟩,(R u100 Z2689 100),Z3574⟩,⟨⟨Z770,Z5409,Z770,Z770⟩,⟨(R u24 Z1626 24),Z7264,(R u24 Z1626 24),(R u24 Z1626 24)⟩,(R u121 Z2930 121),Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4304,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1104 21),(R Z6212 u110 110),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z2169 u108 108) u110 110),(R (R Z7714 u44 44) u108 108),(R (R Z2169 u108 108) u110 110),(R (R Z2169 u108 108) u110 110)⟩,Z3180⟩,⟨⟨Z498,(R (R Z4800 u8 8) u72 72),Z498,Z498⟩,⟨(R u91 Z1383 91),Z6774,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2563 u18 18),Z3372⟩,⟨⟨Z680,(R Z5051 u120 120),Z680,Z680⟩,⟨Z1526,(R (R Z7020 u44 44) u108 108),Z1526,Z1526⟩,(R Z2748 u85 85),Z3632⟩,⟨⟨(R u112 Z810 112),(R Z5528 u120 120),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7296,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2948 57),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3994 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z924 82),(R Z5853 u120 120),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z7387 u110 110),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z4696 u120 120),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z6543 u44 44) u108 108),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2313 101),Z7760,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3257⟩,⟨⟨(R u91 Z555 91),(R (R Z4840 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),Z6876,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2618,Z3441⟩,⟨⟨Z711,Z5115,Z711,Z711⟩,⟨Z1549,Z7135,Z1549,Z1549⟩,(R (R Z2805 u102 102) u120 120),Z3743⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4038 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z970 91),Z6010,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1903 101),(R Z7455 u110 110),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R Z3101 u108 108)⟩,⟨⟨Z406,(R (R Z4755 u8 8) u72 72),Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6646 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2403 u48 48),(R (R Z7824 u44 44) u108 108),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3282⟩,⟨⟨(R Z614 u108 108),(R (R Z4891 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u21 Z1467 21),Z6917,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2658,Z3524⟩,⟨⟨Z747,Z5190,Z747,Z747⟩,⟨(R u91 Z1591 91),(R (R Z7195 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2858 u103 103),Z3792⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4176 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),Z6086,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2117,Z7481,Z2117,Z2117⟩,(R u121 Z3149 121)⟩,⟨⟨Z480,(R (R Z4784 u8 8) u72 72),Z480,Z480⟩,⟨(R u82 Z1351 82),(R Z6725 u110 110),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u57 Z2497 57),Z3322⟩,⟨⟨Z666,(R Z4948 u120 120),Z666,Z666⟩,⟨Z1510,Z6988,Z1510,Z1510⟩,(R u37 Z2703 37),Z3593⟩,⟨⟨Z774,Z5419,Z774,Z774⟩,⟨Z1644,(R (R Z7275 u44 44) u108 108),Z1644,Z1644⟩,(R u121 Z2934 121),Z3835⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4364,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1111 24),(R (R Z6268 u44 44) u108 108),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2194 u44 44),(R Z7719 u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3197⟩,⟨⟨Z504,(R (R Z4807 u8 8) u72 72),Z504,Z504⟩,⟨(R u91 Z1388 91),Z6792,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2573,Z3378⟩,⟨⟨Z684,Z5082,Z684,Z684⟩,⟨Z1533,(R Z7025 u110 110),Z1533,Z1533⟩,Z2766,Z3639⟩,⟨⟨(R u112 Z819 112),Z5596,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7344,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u57 Z2952 57),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3887,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5723,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u100 Z1754 100),Z7357,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u100 Z176 100),Z4460,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1141,(R (R Z6322 u44 44) u108 108),Z1141,Z1141⟩,⟨(R Z2221 u108 108),(R (R (R Z7748 u44 44) u108 108) u110 110),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z3208 u110 110)⟩,⟨⟨Z510,(R (R Z4812 u8 8) u72 72),Z510,Z510⟩,⟨(R u91 Z1393 91),Z6851,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u82 Z2580 82),Z3386⟩,⟨⟨Z689,Z5088,Z689,Z689⟩,⟨Z1538,(R (R Z7046 u44 44) u108 108),Z1538,Z1538⟩,(R Z2777 u38 38),Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4002 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z930 82),(R Z5865 u120 120),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z7437 u44 44) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z300,(R (R Z4733 u8 8) u72 72),Z300,Z300⟩,⟨(R u24 Z1206 24),(R (R Z6576 u44 44) u108 108),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2325 u110 110),(R (R Z7779 u44 44) u108 108),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3263⟩,⟨⟨Z576,(R (R Z4853 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1426 91),(R (R Z6894 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2642,Z3463⟩,⟨⟨(R Z721 u110 110),Z5139,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1559 27),(R (R Z7155 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2815,Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4048 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z980 91),Z6034,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),Z7460,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4763 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6651 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 Z2415 112),(R (R Z7829 u44 44) u108 108),(R u112 Z2415 112),(R u112 Z2415 112)⟩,(R u112 Z3296 112)⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4900 u8 8) u72 72) u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1499 u85 85),(R Z6926 u110 110),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2675,Z3550⟩,⟨⟨Z758,(R Z5348 u120 120),Z758,Z758⟩,⟨Z1606,Z7201,Z1606,Z1606⟩,(R u24 Z2866 24),Z3814⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4206,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6176,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2140 u44 44),(R (R Z7690 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3166⟩,⟨⟨Z486,(R (R Z4793 u8 8) u72 72),Z486,Z486⟩,⟨(R u27 Z1372 27),Z6746,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2537,Z3341⟩,⟨⟨Z673,(R Z5025 u120 120),Z673,Z673⟩,⟨Z1515,(R (R Z7002 u44 44) u108 108),Z1515,Z1515⟩,(R u37 (R u21 Z2716 21) 37),Z3603⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z5432,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R Z1656 u88 88),(R Z7282 u110 110),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u121 Z2940 121),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3980 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z913 82),(R Z5747 u120 120),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1787 u36 36),(R (R Z7378 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4540 u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z6336,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u37 Z2284 37),(R (R Z7752 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3219⟩,⟨⟨(R u27 Z531 27),(R (R Z4826 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),(R (R Z6865 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u82 Z2586 82),Z3412⟩,⟨⟨Z699,Z5096,Z699,Z699⟩,⟨Z1542,(R (R Z7075 u44 44) u108 108),Z1542,Z1542⟩,Z2786,Z3668⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4016 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z934 82),Z5954,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u37 Z1883 37),Z7444,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3074⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4740 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 Z1214 24),(R (R (R Z6632 u44 44) u108 108) u110 110),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R Z2353 u38 38) u48 48),(R Z7786 u110 110),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3268⟩,⟨⟨Z592,(R (R Z4858 u8 8) u72 72),Z592,Z592⟩,⟨(R u91 Z1430 91),Z6906,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2647,Z3472⟩,⟨⟨Z725,Z5180,Z725,Z725⟩,⟨(R u27 Z1571 27),Z7178,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2830,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4134,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z995 24),Z6062,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u121 Z2093 121),(R (R Z7471 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4767 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1329 u18 18),(R Z6672 u110 110),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u112 (R u104 Z2469 104) 112),(R Z7837 u110 110),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,(R u112 Z3306 112)⟩,⟨⟨(R Z644 u5 5),Z4912,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1503,(R (R Z6939 u44 44) u108 108),Z1503,Z1503⟩,(R u100 Z2683 100),Z3568⟩,⟨⟨Z765,(R Z5404 u120 120),Z765,Z765⟩,⟨(R u24 Z1621 24),(R (R Z7250 u44 44) u108 108),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u24 Z2874 24),Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4292,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R (R Z6206 u44 44) u108 108),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R (R Z2165 u108 108) u110 110),Z7703,(R (R Z2165 u108 108) u110 110),(R (R Z2165 u108 108) u110 110)⟩,Z3175⟩,⟨⟨Z495,(R (R Z4797 u8 8) u72 72),Z495,Z495⟩,⟨(R u91 Z1380 91),Z6763,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2553,Z3355⟩,⟨⟨Z677,Z5044,Z677,Z677⟩,⟨Z1520,(R (R Z7017 u44 44) u108 108),Z1520,Z1520⟩,(R u101 Z2734 101),Z3615⟩,⟨⟨Z806,(R Z5460 u120 120),Z806,Z806⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7290,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2945 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3988 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z920 82),(R Z5812 u120 120),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u100 Z1801 100),(R (R Z7382 u44 44) u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4680 u120 120),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1193,(R Z6512 u110 110),Z1193,Z1193⟩,⟨(R u37 Z2291 37),(R Z7757 u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3245⟩,⟨⟨(R u91 Z548 91),(R (R Z4835 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),(R Z6870 u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2600,Z3432⟩,⟨⟨Z705,Z5106,Z705,Z705⟩,⟨Z1546,Z7128,Z1546,Z1546⟩,(R (R Z2802 u102 102) u120 120),Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4028 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),(R (R Z6002 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),Z7450,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3096⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4752 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z6640 u44 44) u108 108),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2394,(R (R (R Z7821 u44 44) u108 108) u110 110),Z2394,Z2394⟩,Z3275⟩,⟨⟨Z605,(R (R (R Z4879 u8 8) u72 72) u120 120),Z605,Z605⟩,⟨(R u21 Z1455 21),Z6913,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2652,Z3519⟩,⟨⟨Z732,Z5184,Z732,Z732⟩,⟨(R u91 Z1585 91),Z7191,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2855 u103 103) u120 120),Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1019 82),(R (R Z6076 u44 44) u108 108),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u121 Z2106 121),(R Z7476 u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z471,(R (R Z4773 u8 8) u72 72),Z471,Z471⟩,⟨Z1345,Z6713,Z1345,Z1345⟩,⟨(R u112 (R (R Z2484 u108 108) u110 110) 112),(R Z7842 u110 110),(R u112 (R (R Z2484 u108 108) u110 110) 112),(R u112 (R (R Z2484 u108 108) u110 110) 112)⟩,Z3318⟩,⟨⟨Z657,Z4919,Z657,Z657⟩,⟨Z1507,Z6983,Z1507,Z1507⟩,(R u100 Z2693 100),Z3575⟩,⟨⟨Z771,(R Z5412 u120 120),Z771,Z771⟩,⟨Z1629,(R (R (R Z7272 u44 44) u108 108) u110 110),Z1629,Z1629⟩,(R u121 Z2931 121),Z3825⟩⟩,⟨⟨⟨Z139,Z4324,Z139,Z139⟩,⟨(R u21 Z1105 21),Z6224,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2170,(R (R Z7715 u44 44) u108 108),Z2170,Z2170⟩,Z3188⟩,⟨⟨Z499,(R (R Z4802 u8 8) u72 72),Z499,Z499⟩,⟨(R u91 Z1384 91),Z6776,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2565 u18 18),Z3373⟩,⟨⟨Z681,(R Z5052 u120 120),Z681,Z681⟩,⟨Z1529,(R (R Z7021 u44 44) u108 108),Z1529,Z1529⟩,Z2753,Z3633⟩,⟨⟨(R u112 Z813 112),(R Z5573 u120 120),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7300 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2949 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3995 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z925 82),Z5854,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z7394,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z294 u72 72),Z4700,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z6544 u44 44) u108 108),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2316 101),Z7763,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3258⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z6878,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2621,Z3443⟩,⟨⟨Z714,Z5116,Z714,Z714⟩,⟨Z1550,(R (R Z7138 u44 44) u108 108),Z1550,Z1550⟩,Z2806,Z3745⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4040 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z971 91),Z6012,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z7456,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u1 Z408 1),(R (R Z4757 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6647 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2406 u48 48),(R (R Z7825 u44 44) u108 108),(R Z2406 u48 48),(R Z2406 u48 48)⟩,(R Z3288 u48 48)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1470,Z6921,Z1470,Z1470⟩,Z2660,Z3525⟩,⟨⟨Z752,Z5192,Z752,Z752⟩,⟨(R u91 Z1592 91),(R Z7196 u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2860,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4178,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1044 21),Z6088,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2122,Z7483,Z2122,Z2122⟩,(R u121 Z3150 121)⟩,⟨⟨Z481,(R (R Z4785 u8 8) u72 72),Z481,Z481⟩,⟨Z1352,Z6730,Z1352,Z1352⟩,(R u121 Z2516 121),Z3324⟩,⟨⟨Z669,Z4957,Z669,Z669⟩,⟨Z1511,(R (R Z6994 u44 44) u108 108),Z1511,Z1511⟩,(R u37 Z2708 37),Z3596⟩,⟨⟨Z775,Z5420,Z775,Z775⟩,⟨Z1645,(R (R Z7276 u44 44) u108 108),Z1645,Z1645⟩,(R u121 Z2935 121),Z3837⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4428,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1115,Z6284,Z1115,Z1115⟩,⟨Z2207,(R Z7720 u110 110),Z2207,Z2207⟩,Z3199⟩,⟨⟨Z506,(R (R Z4808 u8 8) u72 72),Z506,Z506⟩,⟨(R u91 Z1389 91),(R (R Z6832 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u82 Z2574 82),Z3380⟩,⟨⟨Z685,Z5083,Z685,Z685⟩,⟨Z1534,(R Z7026 u110 110),Z1534,Z1534⟩,Z2768,Z3641⟩,⟨⟨(R u112 Z822 112),Z5606,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7346 u44 44) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u57 Z2953 57),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3888,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z5724,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1763 u102 102),(R (R Z7363 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u100 Z182 100),Z4512,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z6323 u44 44) u108 108),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2276,(R (R Z7749 u44 44) u108 108),Z2276,Z2276⟩,(R Z3209 u110 110)⟩,⟨⟨Z511,(R (R Z4815 u8 8) u72 72),Z511,Z511⟩,⟨Z1394,Z6853,Z1394,Z1394⟩,(R u82 Z2582 82),Z3388⟩,⟨⟨Z690,Z5089,Z690,Z690⟩,⟨Z1539,Z7049,Z1539,Z1539⟩,(R Z2778 u38 38),Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4004 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z931 82),(R Z5869 u120 120),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 Z1879 37),(R Z7438 u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4735 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1208 24),(R (R (R Z6629 u44 44) u108 108) u110 110),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2335,(R (R Z7780 u44 44) u108 108),Z2335,Z2335⟩,Z3264⟩,⟨⟨Z582,(R (R (R Z4855 u8 8) u72 72) u120 120),Z582,Z582⟩,⟨(R u91 Z1427 91),(R Z6895 u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2644,Z3469⟩,⟨⟨(R Z722 u110 110),Z5159,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u27 Z1560 27),(R (R Z7156 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2827,Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4122,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),Z6044,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),(R (R (R Z7468 u44 44) u108 108) u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6652 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 Z2418 112),(R (R Z7830 u44 44) u108 108),(R u112 Z2418 112),(R u112 Z2418 112)⟩,(R u112 Z3300 112)⟩,⟨⟨(R Z640 u5 5),(R (R Z4901 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1500,Z6931,Z1500,Z1500⟩,(R u100 Z2676 100),Z3551⟩,⟨⟨Z759,(R Z5369 u120 120),Z759,Z759⟩,⟨(R u24 Z1614 24),(R (R Z7241 u44 44) u108 108),(R u24 Z1614 24),(R u24 Z1614 24)⟩,(R u24 Z2868 24),Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6193,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2152,Z7695,Z2152,Z2152⟩,Z3172⟩,⟨⟨Z488,(R (R Z4794 u8 8) u72 72),Z488,Z488⟩,⟨(R u27 Z1377 27),Z6747,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2541,Z3351⟩,⟨⟨Z674,Z5027,Z674,Z674⟩,⟨Z1517,(R Z7003 u110 110),Z1517,Z1517⟩,(R u37 (R u21 Z2720 21) 37),Z3604⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z5441,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R Z1657 u88 88),Z7287,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u121 Z2942 121),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3982 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z914 82),(R Z5749 u120 120),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1788 u36 36),(R (R Z7379 u44 44) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4544,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1154 24),Z6338,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z2285 37),(R (R Z7753 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3233⟩,⟨⟨(R u91 Z541 91),(R (R Z4827 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),(R (R Z6866 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u82 Z2587 82),Z3413⟩,⟨⟨Z700,(R Z5098 u120 120),Z700,Z700⟩,⟨Z1543,(R (R Z7121 u44 44) u108 108),Z1543,Z1543⟩,Z2788,Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4018 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z935 82),Z5962,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u37 Z1885 37),(R (R Z7446 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z326 u5 5),(R (R Z4742 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u24 Z1216 24),(R (R Z6634 u44 44) u108 108),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2354 u38 38),(R (R (R Z7818 u44 44) u108 108) u110 110),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3269⟩,⟨⟨Z593,(R (R (R Z4872 u8 8) u72 72) u120 120),Z593,Z593⟩,⟨Z1446,Z6907,Z1446,Z1446⟩,Z2648,Z3473⟩,⟨⟨Z726,Z5181,Z726,Z726⟩,⟨(R u27 Z1572 27),(R (R Z7181 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2845,Z3776⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4138,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1006 24),(R (R Z6073 u44 44) u108 108),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u121 Z2096 121),(R (R Z7472 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3136 121)⟩,⟨⟨Z455,(R (R Z4768 u8 8) u72 72),Z455,Z455⟩,⟨Z1330,Z6676,Z1330,Z1330⟩,⟨(R u112 (R u104 Z2470 104) 112),(R Z7838 u110 110),(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩,(R u112 Z3309 112)⟩,⟨⟨Z645,Z4915,Z645,Z645⟩,⟨Z1504,(R Z6940 u110 110),Z1504,Z1504⟩,(R u100 Z2687 100),Z3569⟩,⟨⟨Z766,Z5405,Z766,Z766⟩,⟨Z1622,(R Z7251 u110 110),Z1622,Z1622⟩,(R u24 Z2877 24),Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4296,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R (R Z6207 u44 44) u108 108),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R (R Z2166 u108 108) u110 110),(R (R (R Z7712 u44 44) u108 108) u110 110),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,Z3178⟩,⟨⟨Z496,(R (R Z4798 u8 8) u72 72),Z496,Z496⟩,⟨(R u91 Z1381 91),(R (R Z6772 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2555,Z3357⟩,⟨⟨Z678,(R Z5047 u120 120),Z678,Z678⟩,⟨Z1521,(R (R Z7018 u44 44) u108 108),Z1521,Z1521⟩,(R u101 Z2738 101),Z3616⟩,⟨⟨(R u112 Z807 112),Z5462,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7291,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2946,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3990 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z921 82),(R Z5813 u120 120),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1817 u103 103),(R Z7384 u110 110),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4684,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1194,Z6535,Z1194,Z1194⟩,⟨(R u37 Z2294 37),(R Z7758 u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3246⟩,⟨⟨(R u91 Z550 91),(R (R Z4836 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),(R Z6872 u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2606,Z3433⟩,⟨⟨Z708,Z5109,Z708,Z708⟩,⟨Z1547,(R (R Z7130 u44 44) u108 108),Z1547,Z1547⟩,(R (R Z2803 u102 102) u120 120),Z3721⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4032 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),(R (R Z6004 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),Z7451,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z3099 u108 108)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4753 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R (R Z6644 u44 44) u108 108),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2395,(R (R (R Z7822 u44 44) u108 108) u110 110),Z2395,Z2395⟩,Z3277⟩,⟨⟨Z608,(R (R Z4882 u8 8) u72 72),Z608,Z608⟩,⟨(R u21 Z1456 21),Z6914,(R u21 Z1456 21),(R u21 Z1456 21)⟩,Z2654,Z3521⟩,⟨⟨Z733,(R Z5187 u120 120),Z733,Z733⟩,⟨(R u91 Z1586 91),Z7192,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2856 u103 103) u120 120),Z3787⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4156,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1029 82),(R Z6078 u110 110),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u121 Z2109 121),(R Z7477 u110 110),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3143 121)⟩,⟨⟨Z472,(R (R (R Z4780 u8 8) u72 72) u120 120),Z472,Z472⟩,⟨(R u82 Z1347 82),Z6721,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u57 Z2490 57),Z7843,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3320⟩,⟨⟨Z660,Z4946,Z660,Z660⟩,⟨Z1508,(R (R Z6985 u44 44) u108 108),Z1508,Z1508⟩,(R Z2695 u120 120),Z3579⟩,⟨⟨Z772,(R Z5413 u120 120),Z772,Z772⟩,⟨Z1635,(R (R Z7273 u44 44) u108 108),Z1635,Z1635⟩,(R u121 Z2932 121),Z3830⟩⟩,⟨⟨⟨Z141,Z4348,Z141,Z141⟩,⟨(R u24 Z1109 24),Z6231,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2188,(R (R Z7716 u44 44) u108 108),Z2188,Z2188⟩,Z3193⟩,⟨⟨Z501,(R (R Z4804 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1385 91),Z6778,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2568,Z3375⟩,⟨⟨Z682,Z5073,Z682,Z682⟩,⟨Z1531,(R Z7023 u110 110),Z1531,Z1531⟩,Z2758,Z3635⟩,⟨⟨Z815,(R Z5581 u120 120),Z815,Z815⟩,⟨Z1712,(R Z7301 u110 110),Z1712,Z1712⟩,(R u57 Z2950 57),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3996 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z926 82),(R Z5857 u120 120),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z7396,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4712 u120 120),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z6546 u110 110),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2317 101),(R (R (R Z7776 u44 44) u108 108) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3259⟩,⟨⟨Z565,(R (R Z4847 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1423 91),Z6879,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2627,Z3446⟩,⟨⟨Z718,Z5127,Z718,Z718⟩,⟨Z1552,(R (R (R Z7152 u44 44) u108 108) u110 110),Z1552,Z1552⟩,Z2807,Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4042 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z973 91),Z6020,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1969 37),Z7457,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u1 Z411 1),(R (R Z4759 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6648 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u112 Z2411 112),(R (R Z7826 u44 44) u108 108),(R u112 Z2411 112),(R u112 Z2411 112)⟩,Z3291⟩,⟨⟨(R Z616 u108 108),(R (R Z4895 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1494 u85 85),Z6922,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2662,Z3545⟩,⟨⟨Z753,(R Z5303 u120 120),Z753,Z753⟩,⟨(R u91 Z1596 91),Z7197,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2861,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4182,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6098,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2134,Z7485,Z2134,Z2134⟩,Z3155⟩,⟨⟨Z483,(R (R Z4786 u8 8) u72 72),Z483,Z483⟩,⟨(R u82 Z1353 82),(R (R Z6741 u44 44) u108 108),(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R u121 Z2519 121),Z3326⟩,⟨⟨Z670,Z4970,Z670,Z670⟩,⟨Z1512,(R Z6995 u110 110),Z1512,Z1512⟩,(R u37 (R u21 Z2710 21) 37),Z3598⟩,⟨⟨Z777,Z5422,Z777,Z777⟩,⟨Z1651,(R (R Z7277 u44 44) u108 108),Z1651,Z1651⟩,(R u121 Z2936 121),Z3839⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4448,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z1138 82),Z6308,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z2217 u108 108),(R (R Z7734 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3202⟩,⟨⟨Z507,(R (R (R Z4809 u8 8) u72 72) u120 120),Z507,Z507⟩,⟨(R u91 Z1390 91),(R Z6833 u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u82 Z2577 82),Z3382⟩,⟨⟨Z686,(R Z5084 u120 120),Z686,Z686⟩,⟨Z1535,Z7031,Z1535,Z1535⟩,Z2771,Z3642⟩,⟨⟨(R Z824 u72 72),(R Z5639 u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1737 u38 38),(R Z7347 u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2954 57),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3974 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z5739 u120 120),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1765,Z7369,Z1765,Z1765⟩,(R u121 Z2975 121)⟩,⟨⟨(R u100 Z187 100),Z4532,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1148,(R (R Z6324 u44 44) u108 108),Z1148,Z1148⟩,⟨(R u37 Z2278 37),(R (R Z7750 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u27 Z518 27),(R (R Z4817 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1395 27),(R (R (R Z6863 u44 44) u108 108) u110 110),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2584,Z3390⟩,⟨⟨Z691,Z5090,Z691,Z691⟩,⟨Z1540,Z7057,Z1540,Z1540⟩,(R Z2779 u38 38),Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4006 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z932 82),(R Z5870 u120 120),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 Z1880 37),Z7441,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4736 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1210 24),(R (R (R Z6630 u44 44) u108 108) u110 110),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z7781 u44 44) u108 108),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3265⟩,⟨⟨(R Z588 u44 44),(R (R Z4856 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1428 91),Z6901,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2645,Z3470⟩,⟨⟨(R Z723 u110 110),Z5178,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u27 Z1566 27),(R (R Z7157 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2828,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4126,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z6058,Z985,Z985⟩,⟨(R u37 Z1974 37),(R (R Z7469 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z441 65),(R (R Z4765 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6660 u110 110),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2421,(R (R Z7831 u44 44) u108 108),Z2421,Z2421⟩,(R u112 Z3302 112)⟩,⟨⟨(R Z642 u5 5),(R (R Z4902 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1501,Z6935,Z1501,Z1501⟩,(R u100 Z2681 100),Z3563⟩,⟨⟨Z761,(R Z5386 u120 120),Z761,Z761⟩,⟨(R u24 Z1615 24),(R Z7242 u110 110),(R u24 Z1615 24),(R u24 Z1615 24)⟩,Z2870,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4238 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z6194,Z1095,Z1095⟩,⟨Z2163,(R (R Z7698 u44 44) u108 108),Z2163,Z2163⟩,Z3173⟩,⟨⟨Z491,(R (R (R Z4795 u8 8) u72 72) u120 120),Z491,Z491⟩,⟨(R u91 Z1378 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2544,Z3352⟩,⟨⟨Z675,Z5042,Z675,Z675⟩,⟨Z1518,Z7008,Z1518,Z1518⟩,(R u101 Z2729 101),Z3613⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z5443,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R Z1658 u88 88),Z7288,(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R u121 Z2943 121),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3984 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z916 82),Z5750,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1789 u36 36),(R (R Z7380 u44 44) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4548,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 Z1158 24),Z6340,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z2287 37),(R Z7755 u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3234⟩,⟨⟨(R u91 Z544 91),(R (R Z4829 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),(R (R Z6867 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2588,Z3415⟩,⟨⟨Z702,Z5100,Z702,Z702⟩,⟨Z1544,(R Z7122 u110 110),Z1544,Z1544⟩,Z2797,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4020 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z5990,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7447 u110 110),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z3076 u44 44)⟩,⟨⟨Z343,(R (R (R Z4747 u8 8) u72 72) u120 120),Z343,Z343⟩,⟨(R u24 Z1219 24),(R (R Z6636 u44 44) u108 108),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R (R Z7819 u44 44) u108 108) u110 110),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3271⟩,⟨⟨Z602,(R (R Z4873 u8 8) u72 72),Z602,Z602⟩,⟨Z1447,(R (R Z6910 u44 44) u108 108),Z1447,Z1447⟩,Z2649,Z3475⟩,⟨⟨Z728,Z5182,Z728,Z728⟩,⟨(R u91 Z1580 91),(R Z7182 u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2847,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1008 24),(R (R Z6074 u44 44) u108 108),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u121 Z2100 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3137 121)⟩,⟨⟨Z459,(R (R Z4770 u8 8) u72 72),Z459,Z459⟩,⟨(R Z1331 u18 18),Z6700,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u112 Z2471 112),(R Z7839 u110 110),(R u112 Z2471 112),(R u112 Z2471 112)⟩,(R Z3312 u120 120)⟩,⟨⟨Z647,(R Z4917 u120 120),Z647,Z647⟩,⟨Z1505,Z6942,Z1505,Z1505⟩,Z2688,Z3572⟩,⟨⟨Z768,(R Z5408 u120 120),Z768,Z768⟩,⟨(R u24 Z1623 24),(R (R Z7258 u44 44) u108 108),(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R u57 Z2929 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4300 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1103 21),(R (R Z6208 u44 44) u108 108),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2168 u110 110),(R (R Z7713 u44 44) u108 108),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3179⟩,⟨⟨Z497,(R (R Z4799 u8 8) u72 72),Z497,Z497⟩,⟨(R u91 Z1382 91),(R Z6773 u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2558,Z3359⟩,⟨⟨Z679,Z5048,Z679,Z679⟩,⟨Z1524,(R (R Z7019 u44 44) u108 108),Z1524,Z1524⟩,(R u101 Z2740 101),Z3620⟩,⟨⟨Z809,(R Z5517 u120 120),Z809,Z809⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7292,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2947 57),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3992 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z922 82),Z5816,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7385 u110 110),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2998⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4688,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z6542 u44 44) u108 108),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2296 37),Z7759,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3251⟩,⟨⟨(R u91 Z554 91),(R (R Z4838 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),Z6874,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2616,Z3437⟩,⟨⟨Z709,Z5113,Z709,Z709⟩,⟨Z1548,Z7133,Z1548,Z1548⟩,(R Z2804 u102 102),Z3742⟩⟩,⟨⟨⟨Z35,(R (R (R Z4036 u8 8) u72 72) u120 120),Z35,Z35⟩,⟨(R u91 Z967 91),(R Z6006 u110 110),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),(R (R Z7454 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3100⟩,⟨⟨(R Z352 u103 103),(R (R Z4754 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z6645 u44 44) u108 108),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2401,(R (R Z7823 u44 44) u108 108),Z2401,Z2401⟩,Z3279⟩,⟨⟨(R Z613 u108 108),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u21 Z1461 21),Z6916,(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2656,Z3522⟩,⟨⟨Z739,(R Z5188 u120 120),Z739,Z739⟩,⟨(R u91 Z1590 91),Z7193,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2857 u103 103) u120 120),Z3789⟩⟩,⟨⟨⟨Z88,(R Z4174 u120 120),Z88,Z88⟩,⟨(R u82 Z1030 82),(R Z6080 u110 110),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2112,(R Z7478 u110 110),Z2112,Z2112⟩,(R u121 Z3144 121)⟩,⟨⟨Z475,(R (R Z4783 u8 8) u72 72),Z475,Z475⟩,⟨(R u82 Z1350 82),(R (R Z6724 u44 44) u108 108),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u57 Z2493 57),Z3321⟩,⟨⟨Z665,Z4947,Z665,Z665⟩,⟨Z1509,(R Z6986 u110 110),Z1509,Z1509⟩,Z2700,Z3591⟩,⟨⟨Z773,(R Z5414 u120 120),Z773,Z773⟩,⟨Z1642,(R (R Z7274 u44 44) u108 108),Z1642,Z1642⟩,(R u121 Z2933 121),Z3833⟩⟩,⟨⟨⟨Z149,(R Z4356 u120 120),Z149,Z149⟩,⟨(R u24 Z1110 24),(R (R Z6266 u44 44) u108 108),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R Z2193 u44 44),(R (R Z7717 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3195⟩,⟨⟨Z503,(R (R Z4805 u8 8) u72 72),Z503,Z503⟩,⟨(R u91 Z1387 91),(R (R Z6786 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u82 Z2571 82),Z3376⟩,⟨⟨Z683,Z5076,Z683,Z683⟩,⟨Z1532,(R Z7024 u110 110),Z1532,Z1532⟩,Z2764,Z3637⟩,⟨⟨(R u112 Z816 112),Z5587,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7304,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u57 Z2951 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3998 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z927 82),(R Z5863 u120 120),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z7434,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4716 u120 120),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1202 24),(R Z6548 u110 110),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2320 101),(R (R Z7777 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3260⟩,⟨⟨Z567,(R (R Z4850 u8 8) u72 72),Z567,Z567⟩,⟨(R u91 Z1424 91),Z6881,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2632,Z3447⟩,⟨⟨(R Z719 u110 110),Z5132,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1553,(R (R Z7153 u44 44) u108 108),Z1553,Z1553⟩,Z2811,Z3747⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4044 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z977 91),Z6026,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),Z7458,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3105⟩,⟨⟨(R u1 Z417 1),(R (R Z4760 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6649 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u112 Z2412 112),(R (R Z7827 u44 44) u108 108),(R u112 Z2412 112),(R u112 Z2412 112)⟩,(R u112 Z3293 112)⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4898 u8 8) u72 72) u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1495 u85 85),Z6923,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2665,Z3546⟩,⟨⟨Z754,Z5318,Z754,Z754⟩,⟨(R u91 Z1597 91),Z7198,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u24 Z2863 24),Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4194,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6141 u44 44) u108 108),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2135,Z7487,Z2135,Z2135⟩,Z3158⟩,⟨⟨Z484,(R (R Z4788 u8 8) u72 72),Z484,Z484⟩,⟨Z1356,Z6743,Z1356,Z1356⟩,(R u121 Z2525 121),Z3327⟩,⟨⟨Z671,Z4988,Z671,Z671⟩,⟨Z1513,Z6997,Z1513,Z1513⟩,(R u37 Z2712 37),Z3599⟩,⟨⟨Z783,(R Z5427 u120 120),Z783,Z783⟩,⟨(R Z1653 u88 88),(R Z7279 u110 110),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u121 Z2937 121),Z3840⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4452,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z1139 82),Z6312,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z2219 u108 108),(R Z7735 u110 110),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3205 u110 110)⟩,⟨⟨Z508,(R (R Z4810 u8 8) u72 72),Z508,Z508⟩,⟨(R u91 Z1391 91),(R (R Z6841 u44 44) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2578,Z3384⟩,⟨⟨Z687,Z5085,Z687,Z687⟩,⟨Z1536,Z7033,Z1536,Z1536⟩,(R Z2774 u38 38),Z3644⟩,⟨⟨Z830,Z5661,Z830,Z830⟩,⟨(R u100 Z1752 100),(R (R Z7355 u44 44) u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z2955 57),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26961 ok26961)
