import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s36913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157563659344150720) (lf 57349) (lf 57349)) (node (lf 2885984291) (lf 1144037463741677664) (lf 2885984291) (lf 2885984291)) (node (lf 12953575583) (lf 9372081002112122585152) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418583777316) (lf 8191246159524894654478) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 122891) (lf 3424567) (lf 122891) (lf 122891)) (node (lf 97318121808009) (lf 14362706006) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 999897533097164814) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 8191345248612301635616) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3408249) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544936) (lf 864785696656195608) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553853078) (lf 1062958375723958342) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566549) (lf 129756331606096) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682645) (lf 878307491728326696) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 9150539910550412492830) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 8559955859918876213260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224653501))) (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 85772107743256) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241712) (lf 1117010363386036310) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13208400238713586106406) (lf 1044916484390076436) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 9961593105863866925062) (lf 3260743) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 10994736874783047434250) (lf 123157382692916) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906611405) (lf 990890335050367008) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930598572) (lf 11811553322) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 84122774184073) (lf 3539327) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593337380) (lf 954846691403137048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 696345) (lf 7305541231908302716936) (lf 696345) (lf 696345)) (node (lf 974951) (lf 8707854103567829532742) (lf 974951) (lf 974951))) (node (node (lf 10805829783) (lf 138551552737404) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026781) (lf 1135006073687605300) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338141) (lf 103363488743436) (lf 6510338141) (lf 6510338141)) (lf 14093889002893308837950))) (node (node (node (lf 10000375941) (lf 3211553) (lf 10000375941) (lf 10000375941)) (node (lf 3154452519) (lf 117658213859356) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 891811141637423112) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500754985) (lf 8117504222524730900500) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 29138736029715) (lf 3244381) (lf 29138736029715) (lf 29138736029715)) (node (lf 1062952877965025420) (lf 123159530176596) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712332) (lf 12013928496) (lf 1712332) (lf 1712332)) (node (lf 70926084186193) (lf 114361021104176) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14698127507) (lf 15033983072) (lf 14698127507) (lf 14698127507)) (node (lf 466983) (lf 1026915283510263836) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 96766150443016) (lf 16846151899) (lf 16846151899)) (lf 2056315)) (node (node (lf 8191210140627843072142) (lf 954870335869190202) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472891) (lf 117659287814230) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838161) (lf 9445624755439914237964) (lf 8657838161) (lf 8657838161)) (lf 70927023808577))) (node (node (node (lf 13355835527) (lf 3244331) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128485) (lf 11544100904) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023044231) (lf 990890333708189708) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425576) (lf 108862389141536) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117108525703317) (lf 3178861) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226767) (lf 136354743648356) (lf 12819226767) (lf 12819226767)) (node (lf 134155184283858) (lf 14765416540) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056439) (lf 7674737350748855124028) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 1035935126880305176) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023575) (lf 9298113862040845713436) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 8191246156226359771144) (lf 123709890928797) (lf 123709890928797)) (lf 70926889492573)) (node (node (lf 106113677910173) (lf 1026937276360065108) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697964) (lf 1144050656337707128) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1153045214564941984) (lf 7674566188674247294990) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 116061638501487749844697152)))) (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 1117018065000661092) (lf 15235080355) (lf 15235080355)) (node (lf 17114325179) (lf 8412724220483030745172) (lf 17114325179) (lf 17114325179)) (node (lf 134706081112293) (lf 8191291195521168441358) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 147335430619140) (lf 3522875) (lf 147335430619140) (lf 147335430619140)) (node (lf 128104447385737) (lf 16644407416) (lf 128104447385737) (lf 128104447385737)) (node (lf 876635) (lf 12013699092) (lf 876635) (lf 876635)) (node (lf 13429788193594314408036) (lf 96768029491236) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10671546503) (lf 3187075) (lf 10671546503) (lf 10671546503)) (node (lf 105564995944616) (lf 94568201453592) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120885333) (lf 1062963873282097232) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 129757136912476) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386137229) (lf 107213658914856) (lf 103914386137229) (lf 103914386137229)) (node (lf 9150449853405299277976) (lf 7822257249148155150376) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 7305631306099873546252) (lf 140202833862871) (lf 140202833862871)) (lf 139104664395965))) (node (node (node (lf 1597603) (lf 3211535) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 1117018059967430756) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108608413863) (lf 7305757411287486660628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11678113926) (lf 3244363) (lf 11678113926) (lf 11678113926)) (node (lf 97318390243469) (lf 116560715481146) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 16577232932) (lf 5436465223) (lf 5436465223)) (node (lf 1135037413527748780) (lf 13959299114) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 101715094446217) (lf 13087473688) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447573) (lf 9150548914451132366872) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967193) (lf 78074452492296) (lf 8120967193) (lf 8120967193)) (node (lf 2023639) (lf 8707854109065387671632) (lf 2023639) (lf 2023639))) (node (node (lf 88521357582479) (lf 954870335063883822) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 105564659908672) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338129) (lf 108861046964236) (lf 6510338129) (lf 6510338129)) (lf 141304358756543))) (node (node (node (lf 1006706695) (lf 3326241) (lf 1006706695) (lf 1006706695)) (node (lf 11745435815) (lf 10469900316) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 1044933528968298504) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121032805) (lf 8191345242015231868948) (lf 8121032805) (lf 8121032805))) (node (node (lf 46732801155093) (lf 3162463) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189349415) (lf 123159664394326) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698586323) (lf 12617932860) (lf 14698586323) (lf 14698586323)) (node (lf 70926084153393) (lf 129754184122416) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 119857371906194) (lf 917571) (lf 119857371906194) (lf 119857371906194)) (node (lf 1564857) (lf 7822203199355556839452) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 7305757404690416893960) (lf 1810525) (lf 1810525)) (lf 8255266875)) (node (node (lf 35736342749209) (lf 1135014320964337722) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021037) (lf 123156845953120) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212113) (lf 9445669791436188024844) (lf 123710025212113) (lf 123710025212113)) (lf 70926889590897))) (node (node (node (lf 1122313) (lf 3440943) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 123156577386536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1035945575395639430) (lf 806225706689396750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080077480) (lf 127554087092256) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 16912449648) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269653364884) (lf 15570108467) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056403) (lf 9445624781828193304636) (lf 2056403) (lf 2056403))) (node (node (lf 10805813397) (lf 1135014318682636312) (lf 10805813397) (lf 10805813397)) (node (lf 3825639465) (lf 9371954881531346681884) (lf 3825639465) (lf 3825639465)) (node (lf 8265136760400524181660) (lf 8191291192222633558024) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792889672658419772)) (node (node (lf 123708011454623) (lf 1144030866671910996) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 7896161328929044070458) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 103363622961166) (lf 6913040483) (lf 6913040483)) (lf 141304358969569)))) (node (node (node (node (lf 548883) (lf 3178761) (lf 548883) (lf 548883)) (node (lf 10773132748219717271556) (lf 1117019164512288870) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9371810785588751483038) (lf 1026937270790029396) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008067021611234) (lf 87970862596116) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 112160656171140) (lf 3350935) (lf 112160656171140) (lf 112160656171140)) (node (lf 128105521160329) (lf 102266258800686) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925325) (lf 806234503990509600) (lf 1925325) (lf 1925325)) (node (lf 1639378441600868452) (lf 120957285662756) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 8412580072309605793816) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 1153042462899437660) (lf 6510272537) (lf 6510272537)) (node (lf 16980549845) (lf 140752387571806) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414157133615890572) (lf 107214464712756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11585104751533025091634) (lf 1035920280788975656) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 122610245099679) (lf 7305649320498383061004) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345000124))) (node (node (node (lf 1409359877) (lf 3326223) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 10201464856) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557171377) (lf 1144050653250650224) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 114359142055956) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3440975) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577741) (lf 138550948364346) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 990890335318802468) (lf 5302181903) (lf 5302181903)) (node (lf 17047568614) (lf 15838576682) (lf 17047568614) (lf 17047568614))) (node (node (lf 828750302635278484) (lf 1597612) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 134702859460773) (lf 7822176177757792567324) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 7674512142180183867400) (lf 6376104027) (lf 6376104027)) (node (lf 141303956283625) (lf 9445732879214366670928) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122608365609119) (lf 878304193998700596) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810909) (lf 963886880033259604) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689952801) (lf 127552744914956) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099733975230))) (node (node (node (lf 4764852231) (lf 3260709) (lf 4764852231) (lf 4764852231)) (node (lf 15503515811) (lf 11544018974) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 806225706555179020) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 10737762336) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980840616371656237074) (lf 3342687) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 34637770743823) (lf 125359358771296) (lf 34637770743823) (lf 34637770743823)) (node (lf 8043744303020015894674) (lf 13288128563) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161131920359472) (lf 8560289146082511536176) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 7822284264148849655836) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 114358336749576) (lf 68725718556701) (lf 68725718556701)) (lf 16980598971)) (node (node (lf 53330676293657) (lf 1008913531800387648) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557073053) (lf 1035953270164340836) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025113761) (lf 9445723834631716569100) (lf 123710025113761) (lf 123710025113761)) (lf 70926889525313))) (node (node (node (lf 92919001325701) (lf 3309873) (lf 92919001325701) (lf 92919001325701)) (node (lf 89464347826477860678565896) (lf 136350717116456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 860231) (lf 9530433550) (lf 860231) (lf 860231)) (node (lf 7315742763) (lf 8117459193125526880288) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230220957683957892) (lf 3408241) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369155862660497448) (lf 139654889193596) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 52232641372183) (lf 15839158380) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 120959567364166) (lf 1728691) (lf 1728691))) (node (node (lf 10537312397) (lf 878307490923020316) (lf 10537312397) (lf 10537312397)) (node (lf 8120705081) (lf 8264898036627138740254) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976408625308) (lf 7305550241306580729868) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224768189)) (node (node (lf 123708011454617) (lf 117660831318102) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523358271) (lf 9150539925943575281722) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 114358739402766) (lf 15504007331) (lf 15504007331)) (lf 141304224751809)))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 139651063988336) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 1144030862041284692) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260004) (lf 8707583860102396117012) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1171471) (lf 3522881) (lf 1171471) (lf 1171471)) (node (lf 8560118005452542083208) (lf 136351119769646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128657491853506) (lf 10738393120) (lf 128657491853506) (lf 128657491853506)) (node (lf 139104127590573) (lf 140748495257636) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214797333) (lf 3383707) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 9371810764144247308312) (lf 1482805) (lf 1482805)) (node (lf 794709) (lf 1153049059969204328) (lf 794709) (lf 794709)) (node (lf 16443416757) (lf 8117504250012521594950) (lf 16443416757) (lf 16443416757))) (node (node (lf 34636831121423) (lf 125357413204068) (lf 34636831121423) (lf 34636831121423)) (node (lf 16845889723) (lf 864786797510000686) (lf 16845889723) (lf 16845889723)) (node (lf 1144037465621479582) (lf 891789696731267084) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 2089087))) (node (node (node (lf 2483200005) (lf 3227927) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 98966515908636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728433) (lf 806222407751811080) (lf 141300197728433) (lf 141300197728433)) (node (lf 57731273498665) (lf 129752305074196) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1237139) (lf 3342673) (lf 1237139) (lf 1237139)) (node (lf 130304812884109) (lf 136352327729216) (lf 130304812884109) (lf 130304812884109)) (node (lf 7584096337) (lf 122057803939882) (lf 7584096337) (lf 7584096337)) (node (lf 139653682086062) (lf 1062958370958917674) (lf 139653682086062) (lf 139653682086062))) (node (node (lf 10671595667) (lf 13087801408) (lf 10671595667) (lf 10671595667)) (node (lf 9002857885867424759972) (lf 837764099160358940) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 8707583853505326350344) (lf 14832853203) (lf 14832853203)) (lf 9445854497302812360888)) (node (node (lf 14966579343) (lf 1116999922052169780) (lf 14966579343) (lf 14966579343)) (node (lf 11658900736126696718364) (lf 1117009267364134996) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6510321697) (lf 8117459182130410602508) (lf 6510321697) (lf 6510321697)) (lf 70927023841377))) (node (node (node (lf 11208302727) (lf 3424553) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 125354929586206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 12013633548) (lf 1859779) (lf 1859779)) (node (lf 128108608659625) (lf 8560081971703559094304) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 99516071190675) (lf 3539301) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015240155279) (lf 138553498501216) (lf 105015240155279) (lf 105015240155279)) (node (lf 7852499029) (lf 13959299123) (lf 7852499029) (lf 7852499029)) (node (lf 2056437) (lf 122058407919676) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477261) (lf 878307490654584856) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564823) (lf 8265096193911231774748) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 129751499767816) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16846250171)) (node (node (lf 10625756967207516225564) (lf 1135014321366990912) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971885) (lf 136350985551984) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345474209) (lf 7305577264003856629774) (lf 141302345474209) (lf 141302345474209)) (lf 70926620958785))) (node (node (node (lf 756688309476966532) (lf 3473717) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121824393) (lf 12081004596) (lf 97318121824393) (lf 97318121824393)) (node (lf 663561) (lf 1112497969141694478) (lf 663561) (lf 663561)) (node (lf 15906726115) (lf 8117504229121800667168) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838725143) (lf 3424627) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783085) (lf 7895909108658213191704) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 17181892736) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 140750776959046) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345229) (lf 107212987826206) (lf 14832345229) (lf 14832345229)) (node (lf 12416622745) (lf 963864888861179934) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 81373255860236) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719085)) (node (node (lf 1008911880453079196) (lf 123152819290179) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341871) (lf 9371900858127027437632) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 129751902421006) (lf 59930430971941) (lf 59930430971941)) (lf 1157564759124410560))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 1035953271707844708) (lf 2886000675) (lf 2886000675)) (node (lf 17114341567) (lf 8265105231896812109908) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132963) (lf 8707754993589701623822) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 352267) (lf 3522871) (lf 352267) (lf 352267)) (node (lf 128104984289445) (lf 15033794656) (lf 128104984289445) (lf 128104984289445)) (node (lf 876623) (lf 1044933529370951694) (lf 876623) (lf 876623)) (node (lf 62129722712165) (lf 9445723845626832846880) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (node (lf 97318457409704) (lf 954857689203769368) (lf 97318457409704) (lf 97318457409704)) (node (lf 9076798001593970114710) (lf 1153030368271532102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 140751448047696) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914654638221) (lf 954870334661230632) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416524441) (lf 8412724190796216795166) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664121374) (lf 9445399575458545303564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224522429))) (node (node (node (lf 1597575) (lf 3293453) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 92369177608216) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 1135030259722092640) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257891) (lf 96766955749396) (lf 15638257891) (lf 15638257891))) (node (node (lf 9961593105864873598986) (lf 3375433) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 10994736881380318601226) (lf 12080513076) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14832738445) (lf 1112511164489383968) (lf 14832738445) (lf 14832738445)) (node (lf 1067481769849749676) (lf 12616957994) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88520954929289) (lf 3211649) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568025198314593337364) (lf 9150539907251877609496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120868889) (lf 7674476113383164837896) (lf 8120868889) (lf 8120868889)) (node (lf 2040055) (lf 8707863110767084290118) (lf 2040055) (lf 2040055))) (node (node (lf 10805829775) (lf 139651064365182) (lf 10805829775) (lf 10805829775)) (node (lf 68723839311931) (lf 864793394579767354) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 7305757406889440149516) (lf 53332690051153) (lf 53332690051153)) (lf 17249067259))) (node (node (node (lf 11074117765) (lf 3244321) (lf 11074117765) (lf 11074117765)) (node (lf 6912548903) (lf 123155772080156) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 1112497968739041288) (lf 141300197630113) (lf 141300197630113)) (node (lf 66528037642341) (lf 8191291198819703324692) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 29139004465171) (lf 3277149) (lf 29139004465171) (lf 29139004465171)) (node (lf 1062952877763625100) (lf 14227996756) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034097868) (lf 11812134960) (lf 15034097868) (lf 15034097868)) (node (lf 70926084186161) (lf 120958090969136) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14698373277) (lf 15302418532) (lf 14698373277) (lf 14698373277)) (node (lf 516135) (lf 94568469889052) (lf 516135) (lf 516135)) (node (lf 1827035) (lf 7674638242969750470664) (lf 1827035) (lf 1827035)) (lf 8523849851)) (node (node (lf 1318945) (lf 1008913531397734458) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 1117010366875762774) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510223393) (lf 8117504218126684389388) (lf 6510223393) (lf 6510223393)) (lf 70927023743073))) (node (node (node (lf 13355901063) (lf 3260715) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 95668786282536) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200121538) (lf 999897532962947084) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108541542568) (lf 114359947362336) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516071190661) (lf 3195245) (lf 99516071190661) (lf 99516071190661)) (node (lf 855780697969049742) (lf 138553766936676) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120960574963860) (lf 16577691740) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023651) (lf 8117459208518689669180) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569877) (lf 107212585173016) (lf 51131384569877) (lf 51131384569877)) (node (lf 9076653869361316282518) (lf 8412724189696705167388) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218653) (lf 8707754990291166740488) (lf 139103322218653) (lf 139103322218653)) (lf 70926889492541)) (node (node (lf 123705863954589) (lf 116561319690324) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697948) (lf 1144052855360962684) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9445746397716005126304) (lf 90169483231246) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304359002361)))) (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (node (lf 1017911383462019235) (lf 1135032463510175844) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819226783) (lf 1008922872280514644) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132901) (lf 8707800029585975410702) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 147336437276682) (lf 3195197) (lf 147336437276682) (lf 147336437276682)) (node (lf 101716705222793) (lf 16912842876) (lf 101716705222793) (lf 101716705222793)) (node (lf 12175328519692063621130) (lf 16577101844) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639371844329750628) (lf 103365099356196) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 14429708439) (lf 3219847) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 1116987275789402136) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 1112518864292118608) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 140752253354076) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572181645) (lf 1116999921246863400) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 8486529186987256873000) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 7674566187574735667212) (lf 123710025162911) (lf 123710025162911)) (lf 139104127525053))) (node (node (node (lf 873787397950718084) (lf 3244303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130181) (lf 116558433779736) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691323553) (lf 1135032458745348196) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007367) (lf 8117414150532183326740) (lf 15504007367) (lf 15504007367))) (node (node (lf 11678236815) (lf 3260747) (lf 11678236815) (lf 11678236815)) (node (lf 130304007577765) (lf 123157785346106) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 891811143516471332) (lf 6376005711) (lf 6376005711)) (node (lf 15772475567) (lf 14764703786) (lf 15772475567) (lf 15772475567))) (node (node (lf 101715631349897) (lf 13087506460) (lf 101715631349897) (lf 101715631349897)) (node (lf 101716973625493) (lf 9150593950447406153752) (lf 101716973625493) (lf 101716973625493)) (node (lf 991257) (lf 7305550239107557474312) (lf 991257) (lf 991257)) (node (lf 2039929) (lf 9445723872015111913552) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326807) (lf 1026927929101942830) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977629) (lf 1116998272247857216) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 114358605185036) (lf 8657838175) (lf 8657838175)) (lf 17114816735))) (node (node (node (lf 4764803079) (lf 3178789) (lf 4764803079) (lf 4764803079)) (node (lf 11342766215) (lf 136349911810076) (lf 11342766215) (lf 11342766215)) (node (lf 9445602264933595480224) (lf 1112516660436992008) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500738601) (lf 8560280123490093989908) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801187861) (lf 3211615) (lf 46732801187861) (lf 46732801187861)) (node (lf 34637904994347) (lf 14362214486) (lf 34637904994347) (lf 34637904994347)) (node (lf 14295916691) (lf 12617441340) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 140749300564016) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119859250970780) (lf 1597552) (lf 119859250970780) (lf 119859250970780)) (node (lf 1515687) (lf 7822230220953321111580) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 7674692286165279014920) (lf 68725987057749) (lf 68725987057749)) (lf 17114833147)) (node (node (lf 53330676293663) (lf 1144021520219095098) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 1117015864433901664) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490653) (lf 8191345237617185357836) (lf 141302345490653) (lf 141302345490653)) (lf 70926889590881))) (node (node (node (lf 2751668233) (lf 3178801) (lf 2751668233) (lf 2751668233)) (node (lf 89464347790445215167578120) (lf 125355600674856) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 663623) (lf 806234502782550030) (lf 663623) (lf 663623)) (node (lf 1925227) (lf 129753110380576) (lf 1925227) (lf 1925227))) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 17046683760) (lf 62126769446959) (lf 62126769446959)) (node (lf 134155184283796) (lf 15570722920) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056371) (lf 8191291220809935880252) (lf 2056371) (lf 2056371))) (node (node (lf 10805813389) (lf 94568469520412) (lf 10805813389) (lf 10805813389)) (node (lf 8120639541) (lf 1026906484464451612) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344028) (lf 8707800026287440527368) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 114852675792889672658288700)) (node (node (lf 106113677893785) (lf 1008923977362178134) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 8265096210403906191418) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 7305757407988951777294) (lf 15504023779) (lf 15504023779)) (lf 141304358969537)))) (node (node (node (node (lf 548899) (lf 3211529) (lf 548899) (lf 548899)) (node (lf 10773348921001831055364) (lf 1135033563021803622) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581121) (lf 9150611997831264501844) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229092) (lf 7305631310497920057364) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112161729912964) (lf 3375425) (lf 112161729912964) (lf 112161729912964)) (node (lf 6789194545579406164104) (lf 105564793733166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794243) (lf 98417028448288) (lf 1794243) (lf 1794243)) (node (lf 139104127639781) (lf 122056797306916) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 18143619768341) (lf 3441021) (lf 18143619768341) (lf 18143619768341)) (node (lf 1532083) (lf 864774698855563288) (lf 1532083) (lf 1532083)) (node (lf 991319) (lf 1044957171353976926) (lf 991319) (lf 991319)) (node (lf 16980549813) (lf 129757942218856) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 107214867365946) (lf 1302559) (lf 1302559)) (node (lf 12819341499) (lf 9150620980841263448104) (lf 12819341499) (lf 12819341499)) (node (lf 140202699579551) (lf 7674584201973245181964) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513899808129212))) (node (node (node (lf 2483101701) (lf 3195157) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 136349643374616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171361) (lf 1144052852273938544) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129454243941) (lf 120956211920916) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (node (lf 103915460010125) (lf 116561118134336) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989263) (lf 1466410) (lf 6375989263) (lf 6375989263)) (node (lf 15705358510) (lf 17180917802) (lf 15705358510) (lf 15705358510))) (node (node (lf 828746454143238280) (lf 13087653934) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 134702859460757) (lf 8412471988117571960860) (lf 134702859460757) (lf 134702859460757)) (node (lf 8255152219) (lf 8707529810309797806088) (lf 8255152219) (lf 8255152219)) (node (lf 141303956283577) (lf 8707908152260916215888) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10671546511) (lf 878307492533633076) (lf 10671546511) (lf 10671546511)) (node (lf 11658630518499585720348) (lf 1008922876307046484) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 70925010329633) (lf 129751768203276) (lf 70925010329633) (lf 70925010329633)) (lf 2105473))) (node (node (node (lf 4764917767) (lf 3309861) (lf 4764917767) (lf 4764917767)) (node (lf 11745419399) (lf 105563719991326) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 806234502648332300) (lf 581699) (lf 581699)) (node (lf 7584161833) (lf 891800691847544864) (lf 7584161833) (lf 7584161833))) (node (node (lf 83418980840616371454885892) (lf 3514795) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11142112670088899641358) (lf 126458870415456) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1744981) (lf 13289021510) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 108864268189756) (lf 958563) (lf 958563))) (node (node (lf 18143888187405) (lf 878294296514854936) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466535) (lf 7896071240443822080028) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861204) (lf 120955406614536) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816747)) (node (node (lf 10625612834976808796184) (lf 1026927930309902400) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472877) (lf 125355869208676) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490593) (lf 8560289126291302236172) (lf 141302345490593) (lf 141302345490593)) (lf 70926889394241))) (node (node (node (lf 756688309476966532) (lf 3326257) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121824421) (lf 138549740404776) (lf 97318121824421) (lf 97318121824421)) (node (lf 581641) (lf 16577052686) (lf 581641) (lf 581641)) (node (lf 7181459499) (lf 8191246169420499304480) (lf 7181459499) (lf 7181459499))) (node (node (lf 7822230220957885309060) (lf 3441009) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369155863667154990) (lf 774704908015468568) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 122609976631495) (lf 15838666860) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 122059079008326) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684861589) (lf 107212853608476) (lf 12684861589) (lf 12684861589)) (node (lf 8120639529) (lf 810742501530304542) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 7674485122781442850828) (lf 1826911) (lf 1826911)) (lf 139105067180253)) (node (node (lf 864779649745649816) (lf 1117010368419266646) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4228341807) (lf 9298276008120105762874) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 120955809267726) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224555201)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 1135043458626453624) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567457) (lf 9372081013107238862932) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099008067021611172) (lf 90169885884436) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 43433863667727) (lf 3547567) (lf 43433863667727) (lf 43433863667727)) (node (lf 8560118009301034123400) (lf 102266661453876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832771277) (lf 16577200160) (lf 14832771277) (lf 14832771277)) (node (lf 130307497500845) (lf 8191246171619522560036) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677893641) (lf 3408255) (lf 1677893641) (lf 1677893641)) (node (lf 31339638464533) (lf 7896161310237346398232) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120967253) (lf 1153051258992459884) (lf 8120967253) (lf 8120967253)) (node (lf 9298276040562678857908) (lf 8191291226307494019142) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52229017165839) (lf 11543642179) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004373065261234) (lf 837768498280611892) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1144037465621446814) (lf 999876089398771724) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 14093889002893577470046))) (node (node (node (lf 9463472261) (lf 3522845) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 102265050841116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728417) (lf 806225706286743560) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642343) (lf 140747421515796) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 3227993) (lf 14161207443) (lf 14161207443)) (node (lf 846773498580074636) (lf 138551351017536) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513271053890756686) (lf 127555362160682) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186217) (lf 1062971565098647594) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12550660253) (lf 14228676692) (lf 12550660253) (lf 12550660253)) (node (lf 9002857885867424759956) (lf 864785696924631068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846135515) (lf 90169080578056) (lf 16846135515) (lf 16846135515)) (lf 1153058410315284664)) (node (node (lf 14966841503) (lf 1135014320561684532) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187765) (lf 1135023665873649748) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 8191246158425383026700) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841345))) (node (node (node (lf 13355786375) (lf 3457321) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 10604118046) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 16577036300) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 103364830920736) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117108257235091) (lf 3359079) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 139653010145376) (lf 12819243183) (lf 12819243183)) (node (lf 6241820693) (lf 13960110160) (lf 6241820693) (lf 6241820693)) (node (lf 2007267) (lf 127555966140476) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521677) (lf 954870333587488792) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023615) (lf 8486457122796149047324) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 140746616209416) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9372081034554964132026)) (node (node (lf 10625756967207516225560) (lf 1144021520621748288) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100905971869) (lf 138550008840304) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345375905) (lf 7674512145478718750734) (lf 141302345375905) (lf 141302345375905)) (lf 70926084087873))) (node (node (node (lf 92369178402950) (lf 3522869) (lf 92369178402950) (lf 92369178402950)) (node (lf 128104984289447) (lf 12483657786) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047094281) (lf 936847138313863182) (lf 7047094281) (lf 7047094281)) (node (lf 16846266603) (lf 8191291205416773091360) (lf 16846266603) (lf 16846266603))) (node (node (lf 84023517438318590189256710) (lf 3473779) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783081) (lf 702645112269930520) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951430) (lf 936857586157355078) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131093) (lf 120960238452816) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607389) (lf 878297596123529256) (lf 14832607389) (lf 14832607389)) (node (lf 16711622837) (lf 1008900885134966814) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 7305577262904345001996) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719069)) (node (node (lf 1008911880453079192) (lf 123158389456992) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341855) (lf 1116998268758130752) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418583777378) (lf 140747018862606) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 125351842578499) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 8412679184486756958292) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425509) (lf 9445624756539425865742) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 101716168319113) (lf 15302230116) (lf 101716168319113) (lf 101716168319113)) (node (lf 647179) (lf 1153019920428040206) (lf 647179) (lf 647179)) (node (lf 68727060930667) (lf 9445732852826087604256) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 105564995961004) (lf 963864888458526744) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510272597) (lf 999913478498795600) (lf 6510272597) (lf 6510272597)) (node (lf 7852564533) (lf 122060555403356) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682637) (lf 1008913530189774888) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622825) (lf 954857690277511208) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195735) (lf 6936696424625011425292) (lf 123710025195735) (lf 123710025195735)) (lf 139104664527069))) (node (node (node (lf 1335443) (lf 3326221) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 11543969816) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691421873) (lf 1035953266137808996) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257863) (lf 8560081965106489327636) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723245044522893318) (lf 3162443) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10994736881380117200906) (lf 138550545711156) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906480269) (lf 1062947929088426016) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930401964) (lf 891816085010481194) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 88520954912905) (lf 3277185) (lf 88520954912905) (lf 88520954912905)) (node (lf 93091568007182266614972436) (lf 8265105198911463276568) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 991329) (lf 8117197971152999383048) (lf 991329) (lf 991329)) (node (lf 2089207) (lf 9445795924111591833670) (lf 2089207) (lf 2089207))) (node (node (lf 12819112095) (lf 878300895061114926) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504349) (lf 954865387127341114) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 8117414146134136815628) (lf 70925010329693) (lf 70925010329693)) (lf 17249067231))) (node (node (node (lf 11074183301) (lf 3277089) (lf 11074183301) (lf 11074183301)) (node (lf 6912598055) (lf 125354795368476) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 990890333439754248) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584161893) (lf 8707800032884510294036) (lf 7584161893) (lf 7584161893))) (node (node (lf 46732801122323) (lf 3293533) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488437388) (lf 138552693194836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1835217) (lf 16577331248) (lf 1835217) (lf 1835217)) (node (lf 62129722499121) (lf 122057602613296) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12550660243) (lf 15436636262) (lf 12550660243) (lf 12550660243)) (node (lf 93696104730989123072213014) (lf 1135001674567352348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794259) (lf 8560081958509419560968) (lf 1794259) (lf 1794259)) (lf 8389615675)) (node (node (lf 35736342749213) (lf 107214866874426) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021045) (lf 1144031964640034902) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838113) (lf 8191291194421656813580) (lf 8657838113) (lf 8657838113)) (lf 70927023743041))) (node (node (node (lf 13356032135) (lf 3309867) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 98967321215016) (lf 57727112224777) (lf 57727112224777)) (node (lf 117661100425350) (lf 1044933529236733964) (lf 117661100425350) (lf 117661100425350)) (node (lf 1117020816129425576) (lf 120957017227296) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117110136316053) (lf 3244397) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 15435956326) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 14899634270) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023635) (lf 8191246184813662093372) (lf 2023635) (lf 2023635))) (node (node (lf 51131384569869) (lf 1116999920173121560) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515577) (lf 1008892085954936860) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 9445624753240890982408) (lf 139103053717661) (lf 139103053717661)) (lf 70926889361469)) (node (node (lf 106113677910169) (lf 1117009268907638868) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298010295745849426076) (lf 9298113875234985246772) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1153045214564843680) (lf 9529802766) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304359002337)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 1144039662764933220) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9150593983432754987092) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644005) (lf 9445669792535699652622) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1206980094170578948) (lf 3277117) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128105521225897) (lf 17047060606) (lf 128105521225897) (lf 128105521225897)) (node (lf 1679555) (lf 891811142442729492) (lf 1679555) (lf 1679555)) (node (lf 1639378441600868458) (lf 108862657576996) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 14429642887) (lf 3375485) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 1135001674298916888) (lf 434227) (lf 434227)) (node (lf 794711) (lf 999920075568562268) (lf 794711) (lf 794711)) (node (lf 16712114357) (lf 127558247841886) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730837) (lf 1135014319756378152) (lf 121508719730837) (lf 121508719730837)) (node (lf 67624059232299) (lf 1026913081534218280) (lf 67624059232299) (lf 67624059232299)) (node (lf 140202833862815) (lf 8117288045344570212364) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131228))) (node (node (node (lf 1089541) (lf 3260687) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 117657945423896) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 1117019159479058534) (lf 141300197744817) (lf 141300197744817)) (node (lf 15503777959) (lf 8560136008302017871892) (lf 15503777959) (lf 15503777959))) (node (node (lf 95668115988614) (lf 3293515) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915728511117) (lf 12483166266) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465167) (lf 936847139790258212) (lf 5436465167) (lf 5436465167)) (node (lf 17114685615) (lf 14898937898) (lf 17114685615) (lf 17114685615))) (node (node (lf 6789122479188201341064) (lf 13087522846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702591025317) (lf 1116976278525575192) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900407449786155032) (lf 7674485120582419595272) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8658034793) (lf 8560289163674697580624) (lf 8658034793) (lf 8658034793))) (node (node (lf 105014166282383) (lf 107214061568046) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 1135012670757371968) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338081) (lf 120955675049996) (lf 6510338081) (lf 6510338081)) (lf 17114816703))) (node (node (node (lf 1543626759) (lf 3195173) (lf 1543626759) (lf 1543626759)) (node (lf 15503532199) (lf 138548935098396) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933327044768) (lf 1062947927477813256) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047258153) (lf 9445723839029763080212) (lf 7047258153) (lf 7047258153))) (node (node (lf 83417800140907063963435012) (lf 3277151) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189349391) (lf 136353804124246) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698602707) (lf 1112497972228702268) (lf 14698602707) (lf 14698602707)) (node (lf 70926083956785) (lf 8560226095687728234544) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 119859250954386) (lf 16644595832) (lf 119859250954386) (lf 119859250954386)) (node (lf 1515671) (lf 7084387479601361141788) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 8117414143935113560072) (lf 53332555767837) (lf 53332555767837)) (lf 16980599019)) (node (node (lf 35736342732825) (lf 954870336271843392) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138589) (lf 1135030262943416416) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025212065) (lf 8560280119092047478796) (lf 123710025212065) (lf 123710025212065)) (lf 70926889590849))) (node (node (node (lf 9740061028098481635332) (lf 3211569) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 89464347826474012186542088) (lf 126455112319016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7047094343) (lf 9529876494) (lf 7047094343) (lf 7047094343)) (node (lf 7315742819) (lf 140748226822176) (lf 7315742819) (lf 7315742819))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446953) (lf 138555109113976) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 15570231400) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8560280145480326545468) (lf 1859795) (lf 1859795))) (node (node (lf 12684894365) (lf 107213927710748) (lf 12684894365) (lf 12684894365)) (node (lf 4362543145) (lf 9372062967922403770396) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811278492) (lf 9445669789237164769288) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768237)) (node (node (lf 123705863938201) (lf 1026938375871692886) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592303) (lf 8412670162993851039802) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 7674692289463813898254) (lf 15369789603) (lf 15369789603)) (lf 141304358772929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 136352529055856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738222010401) (lf 1117009263874408532) (lf 35738222010401) (lf 35738222010401)) (node (lf 1062977070778040484) (lf 7674566191972782178324) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 112161730035853) (lf 3408193) (lf 112161730035853) (lf 112161730035853)) (node (lf 8560118009301034123428) (lf 123156980039726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925315) (lf 10737836064) (lf 1925315) (lf 1925315)) (node (lf 139104127639725) (lf 127554355527716) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143619768329) (lf 3539325) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466531) (lf 9150449835259330035736) (lf 1466531) (lf 1466531)) (node (lf 712729) (lf 1062971569863491678) (lf 712729) (lf 712729)) (node (lf 16443547861) (lf 140753058660456) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022421519) (lf 107215270019136) (lf 18144022421519) (lf 18144022421519)) (node (lf 138001528627387) (lf 1116985074618597416) (lf 138001528627387) (lf 138001528627387)) (node (lf 1144037465621479638) (lf 846753699786473484) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9335178535360133824700))) (node (node (node (lf 1409392645) (lf 3227925) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 92369446043676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728441) (lf 9372081032898448162936) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500755045) (lf 122055723565076) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220755) (lf 3211601) (lf 1220755) (lf 1220755)) (node (lf 130304812884133) (lf 123158187999296) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423588720590862) (lf 108863664209962) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17047568558) (lf 936857579513495594) (lf 17047568558) (lf 17047568558))) (node (node (lf 828750302635278472) (lf 13087703092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134702322458773) (lf 756690506821730332) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255168603) (lf 87970057289736) (lf 8255168603) (lf 8255168603)) (node (lf 141303956185273) (lf 9445795929609149972560) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14966579351) (lf 1008913530995081268) (lf 14966579351) (lf 14966579351)) (node (lf 11658900736126696767540) (lf 1026937274816561236) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6510321745) (lf 140746884644876) (lf 6510321745) (lf 6510321745)) (lf 70927023841401))) (node (node (node (lf 9597689991) (lf 3326245) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 117658348077086) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 98415686270988) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 96767761055776) (lf 8121032745) (lf 8121032745))) (node (node (lf 83418980840616371656237060) (lf 3424613) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524477583) (lf 15033303136) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241820755) (lf 13288529990) (lf 6241820755) (lf 6241820755)) (node (lf 111830139851395718072385586) (lf 114361826410556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477269) (lf 94568201084952) (lf 33537319477269) (lf 33537319477269)) (node (lf 1466519) (lf 864776897878818844) (lf 1466519) (lf 1466519)) (node (lf 12839366271999406669852) (lf 122054918258696) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816731)) (node (node (lf 10625756950164884652056) (lf 107215269527616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472861) (lf 1117018063457157220) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345474257) (lf 8707863078881247084556) (lf 141302345474257) (lf 141302345474257)) (lf 70926621089889))) (node (node (node (lf 83572078723204) (lf 3375413) (lf 83572078723204) (lf 83572078723204)) (node (lf 92919941079177) (lf 139649252048936) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047012361) (lf 891811142040076302) (lf 7047012361) (lf 7047012361)) (node (lf 8255266859) (lf 8707755003485306273824) (lf 8255266859) (lf 8255266859))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 1369155863667154984) (lf 6641530511643681980440) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 122609976631447) (lf 16577822828) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 127556637229126) (lf 2007157) (lf 2007157))) (node (node (lf 14832345237) (lf 1116999920441557020) (lf 14832345237) (lf 14832345237)) (node (lf 12953526453) (lf 864785697058848798) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 5903624713299868942348) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180221)) (node (node (lf 1008894837821505688) (lf 1135024766928781398) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228341791) (lf 954868681635692608) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 122055320911886) (lf 1876069) (lf 1876069)) (lf 141303956119745)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 1144050657881211000) (lf 99517413499043) (lf 99517413499043)) (node (lf 35737953509409) (lf 1008923971792142422) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 7674584206371291693076) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 3162439) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906513101) (lf 891811143248035872) (lf 15906513101) (lf 15906513101)) (node (lf 139104127393965) (lf 8707755005684329529380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2214797321) (lf 3441023) (lf 2214797321) (lf 2214797321)) (node (lf 33538661720085) (lf 8265096191712208519192) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510256153) (lf 6936606350433440595976) (lf 6510256153) (lf 6510256153)) (node (lf 991351) (lf 8707800060372300988486) (lf 991351) (lf 991351))) (node (node (lf 52231030431759) (lf 13087637616) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548349) (lf 864790096044884020) (lf 1548349) (lf 1548349)) (node (lf 1144036915530088606) (lf 96766418878476) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 14093889002893577470014))) (node (node (node (lf 10000343173) (lf 3490079) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855876) (lf 105563585773596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 12013600776) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243881) (lf 7674737328758622568468) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1728659) (lf 3178845) (lf 1728659) (lf 1728659)) (node (lf 1062952877965025444) (lf 139650862661696) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15034097868) (lf 129754385449002) (lf 15034097868) (lf 15034097868)) (node (lf 62129722695761) (lf 103365904662576) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14698143901) (lf 14362894422) (lf 14698143901) (lf 14698143901)) (node (lf 9002839869819446395028) (lf 963864888726962204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810651) (lf 7305649318299359805448) (lf 1810651) (lf 1810651)) (lf 1121531563521933496)) (node (node (lf 122606218043535) (lf 1144021519816441908) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187757) (lf 1144030865128407124) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555735073) (lf 8560181039900245147660) (lf 53332555735073) (lf 53332555735073)) (lf 70927023808625))) (node (node (node (lf 10134610055) (lf 3162411) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 136350046027806) (lf 22542605918217) (lf 22542605918217)) (node (lf 6912925767) (lf 891811141905858572) (lf 6912925767) (lf 6912925767)) (node (lf 136904835899561) (lf 7305757417884556427296) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 99516339626131) (lf 3424615) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702671) (lf 126459138850916) (lf 11879702671) (lf 11879702671)) (node (lf 121510330785941) (lf 13959618640) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007251) (lf 129754989428796) (lf 2007251) (lf 2007251))) (node (node (lf 51131384602653) (lf 963877532842246168) (lf 51131384602653) (lf 51131384602653)) (node (lf 1368215) (lf 954848890426392604) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 7674737322161552801800) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2072701)) (node (node (lf 10625756967207516209176) (lf 963886881576763476) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905906333) (lf 139649520484464) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564942032) (lf 87970459942926) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 116061638510497148122693696))) (node (node (node (lf 92369178402948) (lf 3359031) (lf 92369178402948) (lf 92369178402948)) (node (lf 128104447402121) (lf 12886310976) (lf 128104447402121) (lf 128104447402121)) (node (lf 860169) (lf 1112503466699915278) (lf 860169) (lf 860169)) (node (lf 1925347) (lf 8707800039481580060704) (lf 1925347) (lf 1925347))) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766697) (lf 8412471985918548705304) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553951382) (lf 990900781685899334) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 122059750096976) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521223348365) (lf 878300894658461736) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526441) (lf 1144008873956327454) (lf 12953526441) (lf 12953526441)) (node (lf 69825364353055) (lf 7674512144379207122956) (lf 69825364353055) (lf 69825364353055)) (lf 141304224719037)) (node (node (lf 1008911880453062808) (lf 1117015865977405536) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575611) (lf 1135012667536048192) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 7674737325460087685134) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1157564759124213952))))) (node (node (node (node (node (lf 548869) (lf 3227907) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 125357412712548) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 9150548947436481200212) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 8117504219226196017166) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1206980094170578948) (lf 3391803) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128105521160357) (lf 1409136) (lf 128105521160357) (lf 128105521160357)) (node (lf 876611) (lf 806232304161914900) (lf 876611) (lf 876611)) (node (lf 68727060930661) (lf 11006197796) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429642899) (lf 3473785) (lf 14429642899) (lf 14429642899)) (node (lf 105564995961000) (lf 1008900884732313624) (lf 105564995961000) (lf 105564995961000)) (node (lf 712789) (lf 1112511167710609488) (lf 712789) (lf 712789)) (node (lf 16980582645) (lf 127558113624156) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719763613) (lf 1035935127954047016) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622809) (lf 1008900885806055464) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 87970325725196) (lf 140202833862875) (lf 140202833862875)) (lf 139104664527037))) (node (node (node (lf 1597587) (lf 3162383) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 98966247473176) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421857) (lf 9150621013826612281444) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257831) (lf 103364025614356) (lf 15638257831) (lf 15638257831))) (node (node (lf 10604372102) (lf 3195211) (lf 10604372102) (lf 10604372102)) (node (lf 103915728511141) (lf 105565599039546) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472298815628) (lf 12013830180) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9298226494919463764140) (lf 13288128554) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715631349909) (lf 3309953) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916265447589) (lf 963853890657894424) (lf 103916265447589) (lf 103916265447589)) (node (lf 794649) (lf 8190984947447971807240) (lf 794649) (lf 794649)) (node (lf 2023655) (lf 8191345275000580702288) (lf 2023655) (lf 2023655))) (node (node (lf 14966595743) (lf 878307492130979886) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860085) (lf 1135009372222488634) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051105) (lf 8560136003903971360780) (lf 53332690051105) (lf 53332690051105)) (lf 17249067199))) (node (node (node (lf 1105927) (lf 3293473) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 126454307012636) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545776) (lf 999897532694511624) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129454227497) (lf 9445669795834234535956) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 12616958003) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153425) (lf 127555160834096) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 102265185861778) (lf 917515) (lf 102265185861778) (lf 102265185861778)) (node (lf 1515699) (lf 1144008873822109724) (lf 1515699) (lf 1515699)) (node (lf 2056411) (lf 103363220307976) (lf 2056411) (lf 2056411)) (lf 8523833403)) (node (node (lf 53328528793629) (lf 1116999922454822970) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399599773) (lf 1026943871886327904) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010214945) (lf 8707800028486463782924) (lf 70925010214945) (lf 70925010214945)) (lf 70927023611969))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 105564391079976) (lf 57727649128457) (lf 57727649128457)) (node (lf 126457193447558) (lf 1153019920293822476) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355080093864) (lf 122056528871456) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 117110136348821) (lf 3260781) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 16643981424) (lf 35737416622121) (lf 35737416622121)) (node (lf 134154714497172) (lf 16577708126) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056419) (lf 8707755018878469062716) (lf 2056419) (lf 2056419))) (node (node (lf 10478164998020239958036) (lf 1134990677303123992) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4362543157) (lf 9150593952646429409308) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344076) (lf 8117504215927661133832) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 68726792364093)) (node (node (lf 123705863954585) (lf 1135023667417153620) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808193998979228) (lf 8265105214304626065460) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214430625952) (lf 96766553096206) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304359002305)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 126456924340326) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 9371954912317672259668) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 6936696429023057936404) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 94568470126724) (lf 3309885) (lf 94568470126724) (lf 94568470126724)) (node (lf 128104984289417) (lf 98967723868206) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794253) (lf 999897533499818004) (lf 1794253) (lf 1794253)) (node (lf 1639378441399517284) (lf 114360215797796) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 7822257240352062128152) (lf 483379) (lf 483379)) (node (lf 8120967255) (lf 1044956071842349148) (lf 8120967255) (lf 8120967255)) (node (lf 16980549861) (lf 129757271130206) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730829) (lf 1144021519011135528) (lf 121508719730829) (lf 121508719730829)) (node (lf 94905178124558541550665770) (lf 9150611973642008690728) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612375) (lf 90169349013516) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345131196))) (node (node (node (lf 872488965) (lf 3293455) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744801) (lf 1135043453861691504) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 108861583835156) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (node (lf 130304812916909) (lf 136351925076026) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 1112503468176310308) (lf 6375989319) (lf 6375989319)) (node (lf 17114652847) (lf 15570108458) (lf 17114652847) (lf 17114652847))) (node (node (lf 720660063086346376) (lf 13087604776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103915996881045) (lf 774706007795548188) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 81372987424776) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 8707863116264642429008) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606352326799) (lf 1116999921649516590) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311901) (lf 1144019870012129344) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329681) (lf 122055186694156) (lf 70925010329681) (lf 70925010329681)) (lf 17114587327))) (node (node (node (lf 2617368583) (lf 3227941) (lf 2617368583) (lf 2617368583)) (node (lf 11745419427) (lf 92369580261406) (lf 11745419427) (lf 11745419427)) (node (lf 9445602263833815416992) (lf 806222408020246540) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121098345) (lf 90170691190816) (lf 8121098345) (lf 8121098345))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 25841409253391) (lf 139652339056726) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 999902483382517820) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132188991536) (lf 8560280138883256778800) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 119859250970770) (lf 16913031292) (lf 119859250970770) (lf 119859250970770)) (node (lf 2023609) (lf 9297996768450533867548) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 108860778528776) (lf 68725987057693) (lf 68725987057693)) (lf 16980599003)) (node (node (lf 53328528777241) (lf 963877535526600768) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472885) (lf 1144037462198173792) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490641) (lf 8707854071681992327180) (lf 141302345490641) (lf 141302345490641)) (lf 70926889525345))) (node (node (node (lf 92919001325703) (lf 3260721) (lf 92919001325703) (lf 92919001325703)) (node (lf 89464347826477860678582280) (lf 11275206696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436399625) (lf 12013649934) (lf 5436399625) (lf 5436399625)) (node (lf 8255283307) (lf 7674737335355692335136) (lf 8255283307) (lf 8255283307))) (node (node (lf 7822230218758660702340) (lf 3375473) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369129474381430824) (lf 139654620758136) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6376054855) (lf 16577790056) (lf 6376054855) (lf 6376054855)) (node (lf 1859763) (lf 114362497499206) (lf 1859763) (lf 1859763))) (node (node (lf 14832378013) (lf 878300893853155356) (lf 14832378013) (lf 14832378013)) (node (lf 4362543129) (lf 7822176178857304195102) (lf 4362543129) (lf 4362543129)) (node (lf 9298154428528259072156) (lf 78074720927756) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224768221)) (node (node (lf 123708011454621) (lf 1035945575126450262) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592287) (lf 8486457139288823463994) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 108861181181966) (lf 15772475619) (lf 15772475619)) (lf 141304224751841)))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 1106053) (lf 1106053)) (node (lf 95119098552483) (lf 138551552344176) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221944865) (lf 1135023662652325972) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099005867797004452) (lf 8117288049742616723476) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 918828892453707908) (lf 3440961) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8560081976655523119240) (lf 11677859886) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925339) (lf 12013797408) (lf 1925339) (lf 1925339)) (node (lf 139104127590605) (lf 129753378816036) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143619751945) (lf 3359103) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466515) (lf 9298023787849274884120) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 1062977067421630568) (lf 8120885273) (lf 8120885273)) (node (lf 16443547829) (lf 140753327095916) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165847) (lf 123158389948512) (lf 52229017165847) (lf 52229017165847)) (node (lf 16845873339) (lf 9372080988917983051816) (lf 16845873339) (lf 16845873339)) (node (lf 1008928926708973726) (lf 9395585036) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445872510601273245884))) (node (node (node (lf 2483134469) (lf 3277077) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 11544002588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557105825) (lf 108863664611398) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274597) (lf 127553281785876) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161191059) (lf 3293521) (lf 14161191059) (lf 14161191059)) (node (lf 130303739076749) (lf 12885819456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 114361222430762) (lf 1712209) (lf 1712209)) (node (lf 17047535790) (lf 999907975236206634) (lf 17047535790) (lf 17047535790))) (node (node (lf 828750302635262088) (lf 13087752250) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 6936804533563976614036) (lf 810742501396086812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967087323) (lf 7305631303900850290696) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284712) (lf 9445732885811436437596) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12819095695) (lf 107214464221236) (lf 12819095695) (lf 12819095695)) (node (lf 11658900736126696767516) (lf 116559776186452) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8657838173) (lf 7674737324360576057356) (lf 8657838173) (lf 8657838173)) (lf 70927023841393))) (node (node (node (lf 10134560903) (lf 3375401) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 123155906297886) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 135799081615372) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 7674638256163890004000) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (node (lf 51132995624981) (lf 16577511494) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023669) (lf 120958896275516) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521685) (lf 878297595049787416) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564839) (lf 9298023790048298139676) (lf 1564839) (lf 1564839)) (node (lf 105181121531399715726983196) (lf 127552476479496) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 17114816699)) (node (node (lf 87046201075363972919820312) (lf 1116999922857476160) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103915996946589) (lf 1117019162968784998) (lf 103915996946589) (lf 103915996946589)) (node (lf 123709890896033) (lf 81373390077966) (lf 123709890896033) (lf 123709890896033)) (lf 70926621089857))) (node (node (node (lf 92368171745412) (lf 3391797) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104447402149) (lf 11678351406) (lf 128104447402149) (lf 128104447402149)) (node (lf 860241) (lf 891790799531458574) (lf 860241) (lf 860241)) (node (lf 1941739) (lf 9445624766435030515744) (lf 1941739) (lf 1941739))) (node (node (lf 2080563219) (lf 3391859) (lf 2080563219) (lf 2080563219)) (node (lf 97318524526761) (lf 7822122132363240767512) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 17181335680) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 129755660517446) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861581) (lf 1135014318951071772) (lf 12684861581) (lf 12684861581)) (node (lf 12416622761) (lf 954857689606422558) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 6936642381429482881036) (lf 53332690001951) (lf 53332690001951)) (lf 139105067049149)) (node (node (lf 8265006124671624773784) (lf 1026943873429831776) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341883) (lf 9298113881832055013440) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 127552879132686) (lf 59930162520101) (lf 59930162520101)) (lf 1157564759124410592)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 1144052856904466556) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862469153) (lf 9150593984532266614870) (lf 70922862469153) (lf 70922862469153)) (node (lf 13208400238713586335782) (lf 9932455956) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 9961593097067773902854) (lf 3211591) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 10994520702000933650442) (lf 116560312827956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027432077) (lf 936847139521822752) (lf 14027432077) (lf 14027432077)) (node (lf 1135037413930598604) (lf 8707800041680603316260) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88520954929301) (lf 3506559) (lf 88520954929301) (lf 88520954929301)) (node (lf 64324987297813) (lf 8412670144302153367576) (lf 64324987297813) (lf 64324987297813)) (node (lf 991317) (lf 76974940848136) (lf 991317) (lf 991317)) (node (lf 1040503) (lf 8191345269503022563398) (lf 1040503) (lf 1040503))) (node (node (lf 10551960982613777367054) (lf 136352529481848) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222026805) (lf 1008905284121002036) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 8560081960708442816524) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 16577003528) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032807) (lf 8191246162823429537812) (lf 8121032807) (lf 8121032807))) (node (node (lf 1220629) (lf 3195229) (lf 1220629) (lf 1220629)) (node (lf 1062946280693858444) (lf 117661971955796) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15034097868) (lf 11811577904) (lf 15034097868) (lf 15034097868)) (node (lf 62129722695729) (lf 108863462883376) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550643859) (lf 15033172035) (lf 12550643859) (lf 12550643859)) (node (lf 9002857884217955877012) (lf 1008900885000749084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070931) (lf 9127149576) (lf 14967070931) (lf 14967070931)) (lf 1153058410315186360)) (node (node (lf 122608365592719) (lf 878307492936286266) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 1008923975818674262) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313249) (lf 8707754992490189996044) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808609))) (node (node (node (lf 11208351879) (lf 3195179) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 139648580960286) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 936847138179645452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 8117414157129253093408) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 99516339658901) (lf 3457383) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745419407) (lf 15301738596) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206549) (lf 16577593424) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007219) (lf 140750105870396) (lf 2007219) (lf 2007219))) (node (node (lf 33537050976269) (lf 1008913529116033048) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023591) (lf 9150539909450900865052) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 8117459179931387346952) (lf 139103322218709) (lf 139103322218709)) (lf 68727731888189)) (node (node (lf 88521357631641) (lf 1008922877850550356) (lf 88521357631641) (lf 88521357631641)) (node (lf 7084401006900703232156) (lf 1135043457082949752) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1013431976714698912) (lf 7305631307199385174030) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 116061638510494949099438144))) (node (node (node (lf 106507) (lf 3408183) (lf 106507) (lf 106507)) (node (lf 101716705222821) (lf 14228488276) (lf 101716705222821) (lf 101716705222821)) (node (lf 1477237857751449608) (lf 990890333842407438) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 2056427) (lf 9445669802431304302624) (lf 2056427) (lf 2056427))) (node (node (lf 10671562903) (lf 3375481) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912544936) (lf 810742501127651352) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108003719927611542) (lf 999907980940656710) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566565) (lf 127557308317776) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914654638229) (lf 878304193193394216) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526425) (lf 8265096195010743402526) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 8117234002149041668108) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653533)) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 9298276011418640646208) (lf 12953575599) (lf 12953575599)) (node (lf 13134568226422340206628) (lf 8117459183229922230286) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 1157564758855778496))))))
set_option maxRecDepth 524288 in
private def p36913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23844718dbb1212242c42e886d01560b1c1798eb705460e840b58a489b8312ac8458dc121471e4c57450a19a6e427e2e99098a13b1ca427f509b82d607e284cc7a51e4b150c2cc4dc1a12637048488f23210236ea6e0cf2521023702849d06b002e029a69bc4ad211612ac241848120fa11e469b8d6321261a3484c8d5ea10b16f484250998b7a057484bc8e71efe156284ac90b10da4222849cd611aca424629b87a50b96166269bcddf20fa34da845d08b2121423e2e6908ea12312b46f7508f8946061429b85990ad215b43d5908d8e221e3a845c4831dee1a34471890b08f241f46a4886d083242261799087858e02aa842c15d0ab1420e05a8b10a10300bc8324e9d9dce0b946df9069121621b417982f5058e096c056801f002e008402a8d63005e097c0448e9d1046233c447907f02a205945888f20a0ff0ee418c82c1046541a6834907d80aa029a83dc159011541e605a90778a86052283ac563157541ce2518090a0e311e46b1506f8f4a3ba2836c4830d1a3c8a835c4a3030a024273ac4830d1a39d2834c81d11c6120c3468d631b7e419e0178088a0cb120c82650638e521c942ce50618e521c942ca505f8922417631286b2a0b70a1403c50598b6a170c73250578f4a16623b8c7710efa1bca82ac05b08cd414e17186b8a0a309847c8504f89221894358504da0760222825c76702ca412634690479e92022a822c68d2087407c4625041885e11041b1503f891a40f618b8315005540ee7a4868ca073233c474868ca06f16d42e18e809f1f00bc1338f8ea06b18942335033919e21c2818c7a50fed40be81790310b5216d479b5031a05e3cac2d08f30a05f16ac2e085b71e4d40b62528096a05730142335029825201e2043c07f006a054c043502780ee01d41c18130a04b06a40d68362a047090c30f5021806a02347a4868aa03f233c474501d870604d280dc10709f921f6392840910f91ec639287b0a0330f243a8878e86730c4c1e1833b0672011410e80b50055405e1c2829aa02b0c4406f83790675404e1008f46a02317342b648af915e122a807c825112222e2806c403088d1cee391873a9fdf00d4044481591fa205239fc7230e7d245e7f78916a017242c4714f718e463dc2804c3871ee10e4618783909233246448b4895912a1082803c359089940160f7844aa007042c800c4c709fd221648c88849fff102c171424d849a18ba7fec6030de53fee0648e369ff33f8c1914ff78e46197439c4fcf8e463f3a7fac40d0d653fce072856890f70594716480d901a21ea191c30d06453fc618883cf06ea1c4c19d4fef923223fa42dc8f510b53fb61a582e2912f225c481c90512053fae3878790867f0c4419f4fe98e961e3a7f3c85b11ea241a7f2c31106ea0cea7f1c87712013f860ea8fdf903a3f7648588409fb71c4c3c84fd98e261d2c3c84899901a226246fc8f511bd3f5e39187091fa60d2c39c4fd58e461c341bd87389fa717ac3174895912a21de488887690fb1d5c3d8480f901e21f41a24fd1912e2166482885891b7246446d4fcf8e0e1ce27e6c6eb06c53f2e31383629f931d2c3c682af0f213f1e18987250eae1bca7e2c31106710cf6188833c9f873b243b08ec2871f0c3c1c74fc191b6246442b4fbf8ce21a327dec0fd02653eee585851b16053ee608181329f33081412c483791da20da58bc4c709cd2c4629e81488f2f06940d0814d06260e6c3708362866f0c4419b47938f2e1b643c9461b8e52040c26384fc8c2b2c4c5888687162d113e3918f98826f185436d861a825f04dc1a6812e8897113c1a4844a98632fec61787bb18613ede05a81489f6b1c543084fb38fda100c3d84fb187060a6a7d7c17d1f5b01040484fab887e10b41b14fa9856e129402180929f4f0df414d8fa586ae111a7d1c4a30082062c048486987021cfa169c2d3068a21a4482888088cf11542334fa18e460e1439f4f9f8d7630a2275c37d070607ea271c4e30dba13aa7cec6d90dd2138214ec2a901250a5e14b834b05393e5e1c2873c96473e5c5918b290a0a2caa7cdc3870e7d3e661c3873c9f2f2c6c592850916392c6e287851b16353e5638487369f27042c2c9840f09fa1ba43d84f91806e3e3e0448f8d85e23e2e40e890b10d93e2605380a900ee01d4085840b070630127c3c08305413e16484885c9f070dd42244f8190423dfe47688c290cb094412786b29017202c4324f7d8cee1262429c8cf10a53dee29f86f29ef3242c42f4f7781423d2e7a5885e9eeb150c24c4f7384b63d1e01b8f47011301fc0444f718e0e1cea050c08101413dbe010801b1edb0a3c03b4f6b870a0a4a7b4c07700ea3d9e1c18294913b242444e4f658ce21a2a7b1c34510ea246443e4f61850201da7afc029004218942334f5d822e07527adc85d1212206a7acc05101413d5e14480769eab12742604f41881e1d2c7a04f538106028424182a09ea3206c7a7c909104d3d3609183629e97242c4144f4991d2233c4114f4784263d1640f884f91fa213a7a1c5f90d153d06392858d0fca1ec2602c727049a0d8a115c21b045600aa5c9c37f03d604c20e5c3ef0396108a58fcb1f185a191c5c94b1f8c6618e45ca45fd8a3614a42878b1e8bd318cc2f485fc963f2c7c6028f3f820613f279ec28d04f60d8a79dc367073e108230fc5e90c3d3ce610b82250055) (ReplayFast.packedGroup 6 0x1562150c417076a310c242848309020bcc436886b12162424471885f111622fc413868d076e380c78e8eb9071612cc24f82a120da002c2a1809d0326052c0bc8f211a42156225acccd076a310c7378ddf1cea127c47188e7121623b443688c31a9239dc20c8d70822b36dc1f9830f048231dc69581151c0216b408e81dc822b127c2b984b5116224144408345022a34840ee4db79bfa0b3475a4d7185e60b347294ccd876a310c6668e6102ba05646dc8db71ae2126c2598dbb1b3317242614ccd876a333420b8ee7121621b4179848509063ba434688e9119e208c0458d71059a3662774ce03059a3ae2773c4850906238c40e868d011636fa71ece6f02aa057471e4e9d82d63a72772c37f08893b8e2d285589dc33e144704ea582520d8a6c8c8e711da230c6d143b5876a21746c881a31d4938f678c8fa31c793a960a880a7003e005c74ec091091e05226c8c3b50346364272ec5db09853646621885d076a029c00b8d91093e05ac0484da389b6156a6c8d0930906120478e8da31e321a3420988e711da230c2ac859f2135358e0d1907c9a6f0b1c20982f28baf175c261485d85ca15f61608a86876b310c17284831a6e21741da8ee51dce3974770849f0d1a238c473890b11da210449188c30afa0544709457d9ac63ba420f85b30fba15f40ec4d638902130c2cf85d50ab23b8a1dac85d1a6e310c1728d9102a23a9420b8e7102ba05540a884831e363c7471e8f191ac61a3402080b50a7a064c47188e7029a242c476838b108222341da83191d393a967378e71893e384e048809500860af26c8cc4310ba34dc24184811b22105c70981931ce2127c752890b11c6222c45f868d076e0e2c69085591e4205e429e809100320532752c49f10823a6e69081d89ce3105c2418f1b1e3a1a34471890b108216b40ec4e139b22105c621885d1a6e120c2408da3093e029c0558017058e0244179886d1216238c45f906d0d1a05e479085a70ab1368e2418e131e393646621885d05ca39bc73a849f11ce23b44618d49089639dc20c8a3d157605e43c94d498902130c2cf85d50ab239c2690c59f0985217624284831a423b9c6d1908120ca1a346a4800511c2015448480a910ba0b1c1508ea49a4334dc2418e9b02a2398420b815902aa05746dd8dbf1af636e434680b5162214f447188e70326053448588ed07162104436888d076a0bd418c8e9d007a0114690825f1b213a7607481110b5a076a74dcd37188612142418ccd082e3a6c0c98e9d208e41b43468dbf01162074485884103b2167c2d38f2120d3126c2615047882e238c485884110da074c0ec82f305ea0b1c8378111082e121447388e911da233c44688230772022c18c8dbb1a42169c12f81171b7236446bd8045016a40e60ba80e89d3b12142418f1d209236da74dc48320d2242c43682f305ea0b1c05680170042015474d825b05ca121447388e911da233c44688230116348412f907f1b213a6e3468e9c9c5306e40534deb893e029c00b80909ac738f48418f189a6f34dc773848509061a34470890910ba06e42a180a70156007c163814f07160a8c7524d37837234dc6b184171886120c6f5868d1a023c7424f8543014e02ac00f8023029e126420287590735384e3468deba12a238a6b1cd37188639bc73a849f11c602ac48582c710da0bcc20c8e770b9e130a69bcd3702a2358c72e8da302a6056c7148ee31b1306e48414d63837205446b18d8902aa150c7db8d7a9ac705440ac816502be39c48418e129a6f12142418d371dce41246d14d378906333420b8d370326358c6df868d11c6242c420886d03a60bcc163811d20de34826b1cccd082e1214241808b10462074467890b11d221c4420868d05e6074c163811d20de358a69bcccd082e120c834890b10da0bcc16380ad003e34dc6df8543029e1a341c58dc191ce0edc476888c9a6f41a4485886d05e60b1c0568055090a120c0458d37104640e46b14d37a1023a72666c4851cea411c6c4482591222092621c483095a310c74d8e031bd61a3425684ab1c0233340d38dde999b23a4467882311ce23b4461888d11c6242c42084ad18f212ac7008193082e33346ff853720f635c469b815102aa37640da80b5008237040a68e050716171c845c3b503b60c6408880e89a6f105c471890b1082064c69b507b890a41ea74dcc4303463a6a792cfa31c7d3a6e62184ab1d3606e47724dc18f4a14dc251818b0b9615a46e085949d3712ac7928e7320da105c471890b10da0bcc1638e9b1ac241be02a80a89d373c942558e7320da239c47688c3199a3c7c20b88e3121621b417982c705ea210467f8f231886064c172908104be36ec74d84a3008641bc0a88155012e38fc0db80b50a7a05341cd86d90eb2421480c849908962762842c7a30d6941be08e81d2908b23b44224f258372310a75bc90b117d370626e84fe9acb005c010907e9a6f170c0ec4c43895a12ac241908b1886380c7008e051bd642443d2868d1bfe239c47688c3199a377c2e98f24999b12048424c43a11612ac2418c431dca3ba47738ccd20de1a3484888e71dc623b44618d371cba174c75b4d3789563b9424085bd0ab205440ab90791c51310e84584ab1a6e41f46e08d61188635942e987a51d6f16642cd853f014e017427f4dc19a6e12ac24284831b824284791906d2102)) (q (ReplayFast.packedGroup 6 0x207c47e883502de14f42b58b1103ee134c05780b50222033c7214baf883212a48488f0296eb131c3794b5586fe01ca491c285205123de313873506c5230e84b868c907b1cd43fc44ffa0fa11cc6a540f5813612a407a8ed4876b23dc36a40f5813612bc2548efd013612c425480f51c1606e425484b11c1641f42398d6a81eb03d41da809b096212a4241848109fe105c41e81931246381c3b3815d0d1a238c473890b11da210444688c30772156c18c84d316a6376c06481d296a701040b880b501e1248e0dc883d896212a42418481124620f470387670d1a239c47688c30ab2167c2df90991c19248e0a8815502ba247e83c8e40907b105c2418543107a1a3447188e7121623b4436888d05e60edc474c2c70716234e056801f029d20f6254907d0ece11cc6b3479b804208da27fce15013503d61da809b095e12a4242848301ea067e7938dc520963cba07ac3b5013612c42548485090603d46b98e072096382a07ac09b09520ed447484171b1206e404d84a9076a12c44748923082e12bc17280ab05c20b0407a844b0f262eb43b187671e5503d63d987a5168606442a180b520c616740a7831307361ba43a084ff01ea0d342228b75175e0fec38f879b033e247c469883c924705640ae8dc291d312142418e7d1cf2412c6c543b591d2310c2f2809b076a12c42548e0b08e635ac3eec1b920f90ed604d88e9076a310c172844b1c2a105c29b859f096212a424187dd1c1a1d8c34688e311ce242c4768841124622343f08b550326162c5a9815102aa376c05a8041029a0e2c8454b5396aa064c2cf81d702f2145c5a94b5596aa05440aa90831bb52d5680083b68fbb026c4748c431c2a167c5aa81b902aa054420b8537013612a4241906318f61d8c34688e31216248c3ee87990b3a2c4405e80b909fd31ee8418e4696ab026c47483b51886385425481b9082e0b94225907d16aa105c0c5812f18f635b408e8a289887026c47485cb1e490ed62cf84b109520b9462185cb08960ed46b98e0b1bc238340ac8417147a31ee3b19074876b12a42cf8c430b960ed2621c4b1095e12a46e28e091cf6056420b900310462074467890b10e2210417981d9058e064c05548e9813612c425784a905ca120c621844b11d2128c78f8e091c1637847068537082e1d8c34688e711da223463d815102aa15b42b48ddb0e2202d43c78c7d8ea2053263dc4af095212c4704853718f631f425183b707164042800c38b02f2052a78fc8e909460b9422584af0952120c78f8f311e5e39ec3b184190d1a239c476888d208e05440aa90011c8614f402080b50ad2025c0a687112031411e25784a9076e14f41c58d071a0a128c808c17916ae25c40a68569093202f43888e3e9e3f3c7c2548f009e3f120c70a84171e421a34471890b10da3c7a790c4a90ec63c0a70ac4a91cc523a625884a9090638544748d731c1637847068763207641ea70ac4af0952120c7988f2f0ec640ec80148e989520ed61da88e89b133c846e343b5882e0b9422583b491d3120c73e8e7f1b161d8c34688e9119e208c808815102be362470a5011890a022a801c4af0952371483d8e7aa003054429e856c9887310c04d4f25895e12a477e4c43896212a46f884af0952310c77e4f21a0f6208c46788711e3f0bcc1638dde9e3b127c2604f1b8f561bca78cc0ff204d3ba62d68ee7823a075275cc1190062033a75aceb711693a6e0dc90789a6f238c48588b490bb1ff469b86b48137026c7694833921620ca04dcef7013621743b38ef09cef0d64222485d90ba026c73b8ef70ec6175477c4e77a0d2217273ac821108a0772739c11903a539c62e490689cdf1ca48014e3d8232033a701c729021613fa700c8fd10693586189839a90bb21747774c798946348242ec09b0956217463c8d609bb30e1c1b14d619e3e1d9c7914c79813612b442e8dd90372026c256885d1bb241f4838876708f2357a42ec85d05ca128c6908c789a5714dc8084c7990ba128c25684ab01361d7463c8e731c02105c695819302f214f42b6859f1ac236ec0aa8f249ac3211c467887105ea096c23c8d6100aa00ec03b4d2b895612b4700907d1a55212644888489a5711e46b04c7990ba128c256809b0eba14dc71e8e0318f21d8c6954e3d837238f2729c729200138fe33f867d0de538f629b885d02f2384e0a4801920e538160bc856c9bff150c6fec1af18ed377e0dc80aa9bb3380c3b38dfe9b77105c0ec4db982de15b26dbd04106c61cd44004da3a1223be26c8c03d00f135260c981d89a5738142e590910f4a159c8018594988706e484845d7858229f21dac2c11751026e769809b076a120442e8c43093e3ebc2eb84b31a5636448368f1f1a9238fa6c8c09b1886217424f8d718ba2130a6a4c1631b2134ae24f82e51a43061470945d7893e3ebc24184811c06376434688e711da230c2eb8d211bfd175e24f85d69887310c7774d2182c6368a666c027093131de2e9905691631ebc2cc488b807e04ac142807c8dcf1b6c373879490bf126c2eb48278f4a1ad204dc09b02a2333462182e51ce238f225ac75107350a8622c86f2822b00ec048409b999a12d420b83b51886120c1508ee91b6e1a3424f88e311ce242c476884110da223446182f5076e0ee41b4811501363a6a08acdb7093e105c2408115007602440bc8dff0b72) (q (ReplayFast.packedGroup 6 0x1ea6fec0451bf9406e02d8076868b0d1448e5011807e0a040394e77885639da804c02f011936460928d90a0070b740544f899e7a0c1a79dc049013d35ae73b80728c47047c09383628c0b181431185f296370b74055492780920282492c0610159244605a80ea84b3189c12c490f81120004050490b8ce20b3415149098b3210263ab84091ac12416030903491fb09e4145836291f7018405348f98092206c7a780a091eb02840058f8691db01547c448d78cfe4212390c72120451e7e2948b1a853f020c14f42a581060a9230fc7210c3d188639086208547020c151472f8e3a1cba38fc71f0f3d1e8638f87a08f3b1c7c3ce445f88a6117a051c08101450c861868320864b0c34192409d81020272052c0810149027e040809e91ab0fac79d408b80fe022a046c07f0119226e0b48d6a896b0c4c25a48899136222241dc89b10751b5648286d4868b24141a24891920a2352433c89110cd215644888549063224441848819216220200ac90b00292136485884c919f23d446b43b592220ed2464c911121d221e48888869177233c493488f919e223a456c8ed124903ee47e80fa900f23f440348ab91fa22ea41cc9091071200e48488029153242446446d591f21b52453c8fb0da9122e455848a914b22a42454881914e122a43fc8ad091520e6452848a868b22041a2480590fe0d1207dc83901f5005640280149013202400a4807900e0052401c80300293d6625880811eb140063919008849b1c9c1264ff7899e406a7f6c3851fed3f5e32b8fd69fa71c9c7e94fb38e4a3eca7c9c7251f253e6e3918f9a9f2b1c8c7ca48698e4621a27cbc7231f2d118e22a846289a3115c268473d8e461cf239cc7230e711cde391873686770c4419d462f8e4e18ba234c45508d1119622a84648be711642f9420b862a082a79fc7291e7d13ee39484fa8a071ca428144fd8e5213f2280c7290a01233647688cc9fbb18b412c4f6180b63cd601f8f609bfb0d8c093832b01d114ee29d8dfc9e5f0a2c13c81a503420d8a796c05b1e4b0494790c03d00e90b5616a8f989e3f0b541b14eeb80fe19c48104e9f85ba1aca73ec5f90d2139de21e8e4580ae3912723c42b05b60c1a722c05906c5390e2518185022901f6147807b80f6005c03e4e41893617542614e158ece156211ec28706c508d611e801b0469383602f82df0151382e38787949c130ddc0744e0783660d8a6ffc4a302f202426fec5390de537b62d68dba9bc338fc3584ddb85220d8a441c3451136220a6e4c02501dd371e0ee88bf9fba22fa6e2c03f051208f26b9c543037235ca40ec90b1039370e11382969b6f115c24c4d938b9e06e484c4d8b9dae1d8476f439b8626151c1cd4d89802e35f60d180a69ae705246b6c01f014d35ae0d190829ad31d543d84d678ece1a326b2c02f04ce02247c582f49a173e2c1794d078ba21312682c0551b21310e3d382e10d69121620084850381247e1bf88e39cee04b2461c3ff1fda1112446c48309021d9c4614835957a2ad43df8ab889ff16fc2ac4485869a11120cfc6f31c7e116424c40f5882e0bca04dc09b033e03d425484b11bda12bc77581af09fd067e07a809b096212bc254819f1c12069c04d84b10952067c2578e0901ea12140a8888d1ae620d4703816320f2376a446c15102be05946ed90831c0d121604d84b10952067c70584af1c1203d424184851ae620d470387670d1a239c476888d02d6150c0a58c770716383420c83b6906b42448474485890a120c41a904b1c0d20d62428483212220d4706419f81ea068c07a819f014e007c00b8e9c91bb1cd43ff4871920a23720cfc0f50346026c07a84af0952067c43888e31e4e05946e248e382a2238c6e1816320f235f2471c15102be059448f487190e205444718dc502be420c72148e39a0a14dc8488c4311c534160a88dc702be420c7224c4389061d8c34688eb188621ce448887298f707e40fa837f088d310e0a882f3058e02b400f814891c705446e4815f18f521c683e841910e2348c6b48d6d02ca42446b34871875e10644718871188642040b28f28988737fc6e448e39b8a42047974871a12237248408f34833f41f404d84a9095e1214241819f1a4635a46b588712096359a438d07d090a120c8488d6d106b1d8c824419f833e026c25480f5095e238c41a8f271b8a3cbc3b39080906b026c07a819f11c612a41728485106a34246858f291b8e022c41188cf10e2223c17982f5058e096c12f80ad1d3e005c010805f00ba41fc3b28f352082310a41ac09b01ea067c47184a905ca120c41a84a90ec61d9c6ff8f2a91c712a4257848511c637146828d071e5e4204045875d0ec6208c79888cf0bb221c417982f5058e099c0568f2d00be017482087fd0f4e36da471c4a921223c0425482e509063c8441ad0810d1a238c473890b11da21b444682f305ea0b1c12d825f015a35946c9419f81ea41f404d84a9090a120c41a819f1a46359c8258d6a833f026c07a84a920fa20d425784850906067c04d80f5095241f441a84190826310c6c48dff1e69362607a809b095242046e485d30f4a37f42a08d4b8ffa1e5438387fe988712a43ae8c430ece2ebc79a4c4389523cac5d7c5d30f4a1ff241ac419095e12a441a8d69212235b241ac419082612bc2548485175e37147978f31210200bc2ec808b0eba) (ReplayFast.packedGroup 6 0x584836922b9f0215528c0c05b08c915c604191808ad715ac2478570a183127c048486b859a0bcc436886b1ef23d3c8609178a41720747a7920b011948a608480ff00e93d9e03a807704923d9a913c4ef0b42300a912c03b0d51488e0c782ad0129488640582a2a07740ec046521f886e0c1290ec16f1621486e7228076a4333d34876521789b6429290ac125007a10ac21b843d2216391405990eca427403c25d50b1a1620522908c129241f0ca4074520d904620bc044920b8002027a904c671054945a600b801f0a7a05e40a68b11012e15b420383c9096909be1b6826e8d5312948b446a18d4212443544fd18a86052a7d9c5891f661ba479f424f805640f4127836284df09bc7e884228e9b1d343a78498a40f0e1c09a520587f21e72901c017004208ea900c2e1035a02aa8ffc05b206947f625181850ad13e5e3ff87fd0e0e3e5a7a4c0370bf23d228fdc747072147e603080a8a3ef1d0c3ce51f58db21b742c484fd06b21ec28f9c3db202947c633b86a4a3df1d2c3d851ed893a12f2771c5311dc547ae29b8498a3d300dc04451e7800202328f2c5f91e8d478e3d286b6a3c30aa404b51df87160a8a33dc4d10cf50a76021829ca3bb216c43c516da2da3eda8edc4970d45476629e8568a3af01747d551d58e5e225c21051d38b9642ea8e8c0410316025a8e7c54302e23eda8e6c02f2397056c04651c98716471e29e814ca2ef3de440e807f0ce22204044852f000a45dc0a651c58916470e7bf8552a38305a40d38fb6a37f1c8c33050c980fe080486451bd835e029a8ddc77f0bb215b424b869e802b080400a51b988860c228dbc831117146d60c98598a3671af433885f90d1646bc42ac85511d546c625a814ea35f080410951058cee0b7470691050d4546b60178f498d163d2404451ab835e2c6a8d4c1af0b31469e17880a3234b3d3c43551a3801645e28d0c3790261467e7a79186a33b150c0e0519b8092242c166880b105e02728ccc6770d6922be41888aea3071c5c8c15197858e0a8a8a5c2c7229546562778580a32700ac06e823a837b06f405351918bd61bca8c7c6710d16463680f887ea317246c3ce51898ce220e28c3c0510962027a8c2c04102e202428c1c22f1f89459608e9164a30319c4440517f8f4a1ac28bec58109da11928bdc2cd22f319c47c3517787160a9288fc14d223e0522476c05b08ce23b423251758ec216fc2ae517386d61cba8a7d14f162145c62b685690e221d34379516f8a7a07048b6c407029945ae4648768a2d30ac404951358336169c89a5167a19e449c41888c69e333c6403a5165809244da8b1c2510be2082a8b0c1931f6d457e08585009bb709f46ed4f1f814e3c7c054515d86f20cea8adc2df05c20d8a8acc50b03a9455e0de81bf06c53c7e2058f1ea2ab133c84e50cf8b4e433a8a9c17522a302d40a6514f836e453624c814d0eb235828a5c1930159452627984d0a28f0884015514580ba017c1b14e07836e381a8a1c1291c894506010823890af203c42b826ea27f38fc7ba4f5b8ce20a947ad808aa27b136c71e513b89ee134289cc4551ef944de0cd85ad226b449c899c1d522632114416512f807e01d2896c12106c544ae0328362a24f12cc8935129825e2882893c19b013d449686f809ea24702bc0a751218cee3dd288fc4070969447609781171441446e1bc8134a23316942a94f53859a08047a9480990162022060c201042203044035117894a0ac404a5115906e208287fc70d21fd444e074871901d544460d7907ca21f3834812907ca21b17642b6467b8cf619e4379510b81d203ac38c8fc4a2131dfc35251078a761bcc33d8498a20b3f4c35951038966249a880c67720b943fe1bd873aa1fb02dc26840f3804a08da076c0f3003203b287dc5450de543e658d82dd1c1a06b40d490251e7a10f41834db789421a7c3c2c7850ee614ec6db86f2a1ef068c84550f5880a12d2879c67705561a8a878c81b1e9e4372877c19320f943b647e8072a1d71de437950e98942439e3bf869e91eb208c40d880b1e9e23d2872c00b0141438e7a6807a9ad70aac6b550e1a1ba20a440e808aa193200c86450df9ea202327fec6091ff943761668f58a1b7249c2418f86a1b33d6c7c350d7814e01741b150d5898e13f2869c03b0125434633b86a29ad700fc14083031c8e0c2416b8f4d1ad5433e29885549e9b04ac7a650cd89f2043a852c5312149432e412808ca193206c04650c78b6e1cb460650c58c161a8a861c7110f214306005809ca09f1e9482750bf80860aa4047509380b601d263bcc770f4a424a85ec0051f0d42ee3d28594a1730b1c7c350b7820a042401550b59e9e027a859c25b060d42c60d2814d1ac212d437486d9215f139c2b740a5814a3d2c7c346918ec21b0c34850ad803e01d2855c2011f0d42a63768618a14f189423150a58b421552850c05b0055426e3b086c30d19426616690971052028284bcf79010219c4166888100263e1a7bbc2cd1eee242a433c8671f0d4256722807290cf219c4575093892e1ac2847c6250cc518161038604a11705a47db5085851e049403d507f851e0c1a83dc0551e4941e6276845ea0eb0814015507388860c1a838c889124141b60b09069806a023282bc68d209312242ac491182d22442823c12311f940a626d8554a047187422f502191fa)))) (q (q (ReplayFast.packedGroup 6 0x332841c17521054eee35f868aa77314f40bd856ea08f05b41c981a5028d40868108075208e01da810c05900ae3d3481053b7834e150c0b68148a76b0ae404953b38012210441980cea76316b427784af0b014ebe0929010a75b126c26053ab8c3a41e42cb53a9832228da9d3c3870e754e96982900f25e14e8e2e192f8a743170c25d539f91663d3c45a8f79059a468c95f4861909e21829cec0d900554e6e0249126a73314c42ac42a188ae0a828a7c019003a453a9cbc1711d354e460199390a72b1c2c39b539388a614c42578838a72309948d951c18a8647029c7c4b322f9476625191d89063066c25985a70a6220c29c6c14b2717053c05a8190a713010404b4f5390223d3c4098f791ea54e1e0f38074a70b0154801538383ca49ca9c0c3c921e94dae1fb8747071e41c43ce4fe3a6d63f8c8b9537f816a051a83ac45500ca41d29bec10302614dee3568498a6f31d143b5515d8e3203948ae461f848a187a9bbc6f90c964dd61b9872ea6e7208c0444f459e8a46ba9b8c76924720e3a8eac36d0ca21bf43eb91d4a6df1014171536d8dee194439743238e060c8a9b5c6fd06414da61ba93678e263f129b2c7f107023dc29b1c0df02614d860c39348a6bf1c1c39b535d8e8a0e429adc4050d694d663838fc8a6af0b3417953558c7a18829a9c4ad216b42d4804535192321e729a7c709089d4d367a28214a69710348f753498f0615b29a3c7470e3d4d161bb871704520cf299fc70d267d4d0e2008448a1b7206c7a788231016436a9a0c37b06754cfe1bd873ca67b0dec3868fc4a6770b1c1834d379a6e1a3299cc78b0d494cde22a845724e14cd64a0802aa01b0e043f5900c91c70dfc0f588e29d3b068c6b68e9c9e33102c03a807724523c64094824906c54cce8c08ef69f170bd47c5808aa6631c2c227532fa5c63c4a996cf9b1f4201ea418c8310b014cae1c18362a6530f4422553278b5212ea992c0a3234a0bca8cac53123294c8e26d8e38a64300ec967531f831e4bf298ec179012d4c6e0b2808a8f131e24379531980c20b1c05445958a7e165298bc06108cd4c564828f12a6270184015531184020a92987c11704be01b2986c2cd257e469417852fd80864bf2985c6f31c7e11648f55309859a0bc2983c49f1f5d4c162de84baa607010c1598092a603125435c52ff836e02d48a652fd8566025a7aec1571eb94bee03088fb08ca064c27685808183020c060433786f20cda97cc11903a9248e01f8922a5ef00fc80d52f58222077275aceb50ab14bce0a8808aa5e3056c04552ef9dee4bb616e91f8a5d7101c1b152e9809a065404f52e7816a422c2a28b1125cb444c27080ea8f37005c3cd48d188fa3562418c8d11062027a971c4711ded4b8623b8f12a5bf12dc93d52dd916a12ea96dc3ed05a54b6623e8f129f1b3e3404552d783060ab404752d5894605e408a52d3817206840a452d186ee0cda967c183011d4b360ae8dbaa5970cbc11952c982e63a6a963c17f08760f9a962c275040a08ca961c0b3024203ba960cf8101154afe16680a0a57b183c30386f2a577484c83652b983c623ea95bc5a3256b12ac25d51db891e476a959c37901ca04ca958c3d30f2533362a3839719994abe25e8589214d4ab630584a5056e4342955c237046a081c19886f2a553129415c8094a54f127c14e52a582ba169c2988e14a547056404652a18d8a19c425d8d370d1545f629888a91e9e169c893819b008e45f293fc41f24fd4a7e263929d821613f294dc60b0d414a660d188faa52f1564865d0cb118d4a562a184f3017a1342949c71109c94a4608e8a24a51f1e04350528d886209fc184522ba456022a945c49f022944ae031912aa3b305e48ec5289870604b2943c0ff0b2d4a163838668a507009400d80ee9b9301146e4823aa5032f2c2918bb2a4ff17140ee527d9ac2053293dcd5908f23c0293cc45509312bd618e8af4a4ef055471c527580c21192939c37f089149c6081909ca4df0d641a48134a4db083c1dc4ccd999a05328a0c017228149ae0128238a4d345040395267823228aa932ca211472032451f52638946061404a5261831a03b292fc55f0e221e3292ecde31bf217e46fb525b8946063c04b44b989722a0a92cc4fd0f3d2e8e5518ab7073e2ab259ccb3917462cdc1cf8b3a97472ce41d083a517392e6e31286b305c6018427e846896732ce45cd83ab17452e9e92c8bad17420e7c5d35259a4b22e8c1d38b9ca4b30e8c1d68b9aa31f020c8c7525788f211cc7774b2981ca2ca292ac4731de9494e08080fd0055494625680a0a49f33ac23d8c3c94d729ac3288adea49b00cc653524b830e49263c1856aa48f09845c652458bf236c2921c31d1bad14ee301853a983f041c0154b2b8d7e1b2c7804b298e320cf2592c74323ee1dac464891a8a4b2cac60f8b250a4a2ca260fc52b0a4e307a595c50d0a2614545955241895a028a91fc497247b123c34f51738dfa45ca91dc80d122948e6442890ca46f125c91ac7270e4a1ac26aec06308cd303602280e8980f02cc0744c0388e211dc23e8d5c964717e4653479f96461e7c60185110a163032601cc070a3a307a3cfc5230f3e145c6014b95a46a2e543298645171d2e5691a8b950c9a30a291ac64f0caa19245c6523389b648b2918c6c5097548be3428838a16b012485a881aa45b) (ReplayFast.packedGroup 6 0x57c0b28e4ca9bb12242a954db891e1302a6cc3e3058537f605a8dfca0771d8c0af903aa9af3de47c342ff858e0bfa9fdc53d25a64feaa6ac2a727b14fee0c080450a7a422c05a93faa9a71c8c39287fea9a353440fe534f8eba534c9a78800a9a71d742a8854f10024cc460454d181fe07e2a0cc2a72831533e3cc87fca9831894a608d5d297e3cf2a66d2d31e7923d647a8088a99743ec0a754c989f20d8aa63c5db0989439604488231036202c7a790e522f1531625a84090ff9530ea5e870f0cd1530631290350cce3574032873506c652fe16d87a70d6d52f633486670bd61862a5dc48d098552e60ad84ff8ec213faa5bc53d02f615b2a5ac03d1e3152cea09806108aa00f481e8f18a8670cbca194f1980aa3c62a1fc175287d409602a948b007e444422a9413284240928acc50522b14e662d39398a85b1e0ca1654b180c21154a459421221d52be02a948b221d234e2a188d2a95b05d474d5249831a4922a55c16f286152a621d816d03ed0f061fe83c10969529e0b08761207552967038924a947107c0ee54a188b2081c01553c98b66107c0ed4caf8d864f22656ccad195e376aa4fc53d029d48be9178558a93b19c4347549b8e1e186248bc9170f393a761ba83628c53010c3144d899b123a72a4cc0b709c1525e2e68537116152563578660a927064c47d549189da064c2c052cf814e007c074837503e5427684e859c8c530acc96741ad88ce23ec31481ad0352438e6ed90e2a313020c8c4521d83464872a47d15d06761c4c2b5548d8b522b52812c45523f223ec0d69025049e09547fb8468a91700fc095905aa9130ffc2235487883239fa45fc767117d52160c99082898f131c79f80e89b8f169c952815d1b8d520e3618fbea9030094606543d823250f2985c76f0ef64c2aa3fc62d08d103160628210a8fb081c2f9547b8a5e16621c6c29f1f0e0e3433983b4a8c3010ca304dc188323702a3cc62508d151de3b3905782ba415aa3ac7ab0eb551ce012823aa2a305c48a854718b161792948c44506fe4a42a37c7950ff151b629893b0a8af04a4a2b546b91c200147c29178a8d310041e88444a8cf1e942e587fea8cb02e40154fe79fce1cbaa31c311062a08e2a30c2b324c1517e01d84a3022a024c0c782bca4c306240474805807a048405980ea89e31b349e442c982520ca49304113850a09d41b140fb85920b2c40240538162014c08984f101f5517626f86f2a8b705cc0a6545981fe0d8aa2bc32b1819515620383e2a8a719c485554519c0e420aa1dc03f050a50eaa27c025046551361708924a897407c338944b1ec935b60dc8d6d029d512e4058853235e0ba485554498ce246bc42ac8550d1d22fe0ee88bf0ab9370636187631b821a32069c00f01a54c76251931c837f0b840df80aca88f4e4c45e92a4a88b09f43138666847b09dc11e54438172053aa20c179287f14f42b7543d82aa07727ccc6271f3150ee1958232a08b4a943b39044a873402c4365437910e2012a1ac0b502e203aaa19c0b502e63032a18c53d02954fce2a193f2a85f0cbc098542d82f615aaa15c05500763c6683e8f1920dd50a620f82f4a84f05742d392a5117e36ea9e7c4a3279d50960ac81d8a7cf19dc9f352ff8a7a4bfa8a9c53d22a5508e2df841b03b1508602a803f2079507e16c80ab08020c128a3c231228d03ce00c80f2a83b0c4418a823a95c309fc195823495bb2b7456f863b15c1506e0ac81651cf106f602e81bc91a706e44695419865e05fca0bc43707cd505624784970d493c7e02f8f1ea8271c9c394806108d1397e0d1814a9c1f397c0b281611c1d397e72f815f1c2d504626384e0a81f3cfc3788f4c9a0b04946824e858b4616ec742540d8e4e11a2476c45500aa40f4476540b855e4ce2883c4a1220d50260ad90cea80f0c5c189814c820b041407f8c0c9e6f16c42e38f36a80b1ad43cc8582a80302d40b99400a80702d4a00c045065e03c287dc54721f54ad62d892b4a7fb20749fe53ff891e1a9e24b86a6a7fb22d495b52ffa10605d497f53fb834a41d46fe53f9a42602329fbc01d005208ca9fac32704694fce05a814ea7e31c5c7e250d7a04a435a9f7c5e50ad94fb6394810b06c54fae1f0813b07cd46fe39391bea7d305fc31181f2a7cf189474f53e59f560c029f1c43d06114f863878616a7bf10c418453dd8bba07e29edc0ff02614f661978234a5cb041c97252e782d24b9a864c0372191475617691d4921f12b44875169894645a28ddc4a12375412e03f904a9fc70dac7f1535584864d529b6c7c926d94a8e01792a2a4ab11f492a5211807a4842866c0632199431615590c4a76b12949da538388024e0a30fc6330c3d4b0e01e92c2a58b00fc962534787ee4d1a925c5d92495488e2519222a40f127c04a51fb8206481a84fc3f723f51c860d3909e8c7318e439051d18946474298fc4a3263d4da61e79368a7af1fbc8004b2986f22ca28f9c71323e54f560818e528c0b19f43024ff78e523fda7f6c7091fd94f4e5778abd0f9a2bc299cc4a126714f4621b83089eaf00fc7ab53cf8a7a49e29e6c0ff03814f2e2e891ec9b7314f46dc53c9883e0bca9e3c28900f516062988580a78b064c0a753c389a62442972c10309ee4b92488c03d024a24427facff50d614f060d2842b03f14b2e02292caa77f16ec25d53bd822e)) (q (ReplayFast.packedGroup 6 0x5dc096879512ce012461e49679e9e02041898317013e449c0c9814f0a5e150c65c8c47199e345464786710ece045c4b38838ac1b58b462c883f2c624674b0681712c1e16f4b118f5d187958c6b168c590dd61b7c01d90a1233a05440b881770f2a58a46448cf10b7a22f441f83112c4633240ea87672b660324552562f8402561e01c9586ac5b582c62c562580764282634c479189931762358c5c98c758946608c972c3631a4b16962f18c6021c4108f7f02a6064c05f8313062e46740a781910a860abcb198c7f190258c49cc56338a5e054c0cd8d0d0b7a58c42ac4c6383260c4c18b8c4f0336053c2a18c62ac5f58bc62c56318eba5052b17cc6902a658ba8cec35106aa0c4c18b8147233a501ab17c087104221149d1562d8a7a5874b15c46b19a53236155951298d358ac634831322a531a62508313062e314463495fb0a7a05440a781930116206c7a7918722723232b15cc6f191258ac61e8c5919c2588c0ad9352ac57316467096232c124bc4669919fa33e206ab14c46b19f932ae2358caaac4b58946605627a24e064cb105625a44a585ab11c313062e064c0cd8b5719c9581e893809f2c0e311ab10c313062e2d5c68655138502544ab0fc15102c257ec650561d894244e2b0dd61b19815846b08846f19a5586e9c29616ac330c74664561788f230f2b0ac4791881584e0ab9216ac2311ac620560f88f230eab06c4791889428618a831708aa4282b05c1792bf5582622a8315062e00f48504d6d8a8635b2b03c19316af150c0a74b4d96ae0e9c5a6560582f657ea513c11d144d580e3a28893110a0e42b00c5c3156957fe18983112bfb28ec51c839f147957ee29e9406abf303ac1bc80f0a20f182488355f7a4ae353aafac4792bcd57ce4228ee8a8b702d41cb945aab670574ad955f190021ff439a87a906c557be2699400abdb033c0079178abd71c5c37955e983aa1604454883e9e633cac2d38f30abcf11dc6ab55e588f638daaf1c1571b59578623e8efe865b0cb43068234abbf3e042ae55dd87164e2a29dc6090a75576e23d8db0a4c301049305531850654c2aecc4731a61523e1bc948eabaf3fc41804d2388e6348aaeac1b90159574e2de92baa9eb0a9ca7a55d184b653f2ae7c38b029d23a6100945311d24822ae6cff71621572e69d846f1d1d5726ae4846f2b7157269c295c788d63542ae2c8a1119a15faae1c54303720522ae0c38b2b7f06e49f955bd816a516aaddc7632ac956e69c295aaa29f128c6ff853d02f2453aadbc37304d156d60b195b38ece1572ad8c4db145556be389833eab5b11cc69a55ab88e63542ad4c6dd09f95356a6a8ed2868b10541a24c5782c241b462b8820ab4f17e456f55a5806e0232ad1c46b1d5156862e384baab3f11c477f559d8c8a194c8d7559b88ee11ac77a55999cd2565e2388e60ab2b36c42388da8ab2726441078998ab2300e40aa9590973f2e7c5c3820f178d564618e80ccab1f040c280558d88d63bcaac5c46b1b515626a9e8ea8a743207445a93a0ab0f0c7410a558588d639829efc2af27bd560eac08d790072363aac0c037006a386a9a6c15f063a4d340465261855a498262bcf7f242d315662b8c5506c54f8622c848d092a1a949f086a2aa2700fca89557f8dc6082aabed57103220522abdc3810f3d55e619b807a835306a481254f7834653daabbd3f126ce1a82abac14f029205b46b055738b1613f23c4c783296d1dde3bb8788aae3053c0a483bf078e0c22332c7230e4e1b5c37186649e6f16f479b4f278b7e3c9a7e6c6e11f9955be1d68b44aadb484c0444b3d967e2cbc2bb8b3caad70dfc098556982fe0cbc1ef4cb189ba02dc0754c919922056c65855678e2a13843768616aacb106c1db5563aaba03ca9fdc18127f555868ce814caabf0f5c077555d84fe09cc1b1555b877e053aaacc35d069604c2aabc0bd09cd5556127825306c5554e800936503f955463838790aa9f02d4aa6c16902991e5e3cb8148aa9700f440280f1062e0d8aaa4c28f055e4f42aa3c17f086e07f2aa2c7651dc5550e0da8362aa830abc947553f892e15baa9ec2c7215554ee3b2855caa4f48d4a935539816a05a407455378a7e1672a9ac3c501e154ce0da81bb06c554c630594d4aa5f1b94270552d8336461a8a1c03d00ee450c03d552b870e04c2a94d0ff0e761c2411c552786c6543c183952588061ad2a91c407038154862038148aa1f0b5ca87551f82e63edaa8ec5cf0989546e2128e44aa331c9c3918666aa2f10e4184551586c20d3c098551386220c5411954f5887253d2a88c193230d543e16d8362aa1b053405e86f2aa173cf4181550984ca46ba965d1bf2595541e7b8873b0e1615baa82c431060d4b2e11c8e9d86223a7216ac06104e618b416a4fb5808a0cbca6a92cb004a081c7da80f0aa0710e41f35501854e05ec0798b10a9ff05647744f9980be3e62a7ec439060153ee0889432a9f31e6441a87c10f8e2b5a83fc44320fd51be36b86e10e4a51baa7bc16d03e553d614183089bfb05a46fe54f383ce1312a78c625214e35743588ff509fa1ba43d854ef896620e2a76c2c711e953ae1538300a9d3162435846658c321992a73c28325ed312e00f84649893312c6248362a9cb44ac27c84689c97057c776487b90f6392aa71c7250d6d538602d8072a9bf009400d80f09c9b) (q (ReplayFast.packedGroup 6 0x211418589671a0633f46298c7498c3325c63184b9188e207445a8c51095a2084422830b12ce34646878c8318a7171c20f815b1a9202aa628c4bb260a171c68844b992ce1b3467b86952c0a325c6298c510b7a259c17286810d2a0c2c36686cb0f02318433b8353068e12e466782b518ce0bac1768c6514c501c6038806f0055319e34a830b12ce0b9434086cd0d961e0463084b9199e0ad433b8353068e2a4c1748a6718cb0a5482e962a897319dc1e884b90fda1ad2630c39d06260c441f18a4d147628e452187030e8a1fd43b48a4b1226240c8b94c518cee259c365830b18a1314e33b89670d96318c1858c9702b63146687905d2c51311e631869518ce259a185c695192e0adc4b3835306a20d1c1aa82c70616311c3ae878b18ca171c278886d20663adc7bc88b718d2315463093050902120c2ac8553215605440ab84d318a6500c6284c6992ce325c1638c6509e221b440e8695188e1e2c633c2e5011647a40a88c91056a344a632c695188e1e2c3c0875d0616325c15b8c671a2216f40ad92f1104220747bf88b50ab212049824c47988e318e15b8c58988f1a541898311188e022c8f4815107ca0ad4afd8c90988f311c185869512ce0b1c1898311104640cc17982f108260f8415a8ceb04c2329a62ec46d19d5311e4b382e50cee317434a896705ca0d4431882c7192e0d1c1898311089a0f8c0a88c470116208c81984f119ed311e1a9896705ca0d4417182b7188d0c2e34a89670cee1b34365830b18c6259c17286770d9a33dc62ecc5d2c55318e37786df1a32343c3c084a126721a7c15a861698bb0d4c1a886f106aa321a517c11d145d0c2e64b89670d960d4c172835105c60adc62392f10616208a623cc65120a3172185c9670d9633ac1a9896705ca0d4417182b7120a317434a896705ca0d4c1a882e3120a0c2c61bc3112c22318c653430b992e259c17283530d2a0d441718905101616f436682c7073a11ac97888211efe056c340830b196a30dc85584890cea19cc2aa85590e021da44898c4589aa1b52553c6cb20a12a768d282ee8d2b259c1728351068e111464b82b706a631a415d8cc9082e32ec6238a9d05c631145498695156e0ba453382252142417414d4a9d86a20d1c22283130622311454e8aa711f61a741d29139027a57fa623c967192e105c6238cab2c21311e65a82e506a60d441718c4718e932ee4b38c971992105c15b82e518d20aec1a88347088a0d4c18a83111a0200fc65582e3188a2a4c34c8239156e0a243658cbb059a320a680c45b2c2132ae4b38c97082e0c541898311007e50844d989bf074e276434c823913aa0a243658cea9943012495f4c6998d23322643c62522fe2e6a634c967192e0b941a88347088a105c53e4c63856a182c6e24c498626587c0b28c8722a632825ccc9b7073e271215bccb3192e259c1728c4918d248bc6318cab12ce0b941a88c4918d248bc1a3844505ca0d4c1a882e3194e332463782b7082e2e62655c96705ca3124634922f2c4a32ac9798d01095233c46648c6f0d8a105c1669623264934066808c750d8a12b49cf93052c1633f2979c03b0dde1b7c18a8311056608ec11982890c2148be01d834706260c4402a903f207a04540498937126a41f4a348939073e329c9818cc898d331244b38c6905ca0d4c1a8922f18de0b8c1668c63192e0b941a88347088a332420b8a92a45f325c01d82e506a20d1c02a903d276a1114664920b882e24e2634c20d1892589401d896705ca325c6788cd30ce212a46348c6f00aa40fc08a809302ee0af2634c201059a588c02880a4989330f46348ca718d2259c1a3835305ca0a4c12f8c489e7701040c480e89893325c1a38355026a312268ac25f194d344e1a8834706260c441ef83e50f021132634c96705ca0d441a38c69088a1bac36f8fa9192e332420b8c452c161e52667ca7714fa0bac5434c6980860c4418a82b3046608ec1a9834712ce0b9414d860b0cba0d54a30812d199e1b146344ccf95ce14ac5184c6382ee4672626cf4b28a5312608e8a2297330b345cc4c47859a2a4a622c3130622310654e8aa7074e2aea404c8092411259eb0d8c9718c6259c6374c3b916a482c459496788d6259a5abc4ad01020c4c18b919d02a2022c40d8821103a3d3c7bf88b5013e449c0c98cb9029e344cb104967988e259c2568081062646740a892f31036208440e8f4f108a3dfc45a8b57189a31046678047001a34540c98c49188a454c9d18c3a989312b41a98351068e0d5498286bd206a312268ac313062e32e40a78c451a2714bc2de922f2609333e18983172c0d31362568313062e01249a98927224e064c163847b029e125c2a18cff20ba344a5abcc4d00924d4c893819316ad311e4b38c4710364bcc8ce4c8f82b2022a623c4ad1e9e311c6478ccf013d323e6478ccf832632e2647cc8f12cd32e61898317293d323e0008313233a454c0a8808d104221149d18c8896af0c4c18b8b571a29311eb158cf112ce12b467096091912574c35e91ff19d5259e62c960d12ce00ec8508c4700a2334a623c03b21423d3c2568313062e027c8938193188e2d5c67f4c47895a3d3c04f8193224e02042298313062e053c2978543107232e43388d1492cf58347a7962d095a259c62280492c4e3cea4b3cc592c5a4674b0684ad0dd61b7c1a3835502e2) (ReplayFast.packedGroup 6 0xa243618f911d19308677c8ef1265a3bd439686bb165a138c71784db18292cb60928f25165a015c28a850118414f9ea298ea6a7a70594ad253a18e5a30529b8c6bf18214be671184db1d8549169228d8ea5e73bc4954c4711e0d3e3600c801f00ed324e010801b00ed31d67c68dac9867321c6428112986336b426d8d7897ab30cc5ea8c30986b222c9e94bd5986630d2445c88b186230cc63a488b8f7a1f143db8bfe8617016c232849d093612341858f57007e222c03a8077207e048c81583ff081a101426285db03da17449968ff71e7e3ce401586dd0dd208643c683e716722a3476f92f925e50c2e185849f093a2f5403d82f7057d30d63e88c3498671f5c3e087cd18652f56185905504aa1c9c02d84651e5a127424d849f02564c4c26285db0ba2324ca078f3f080a1b74374833d0f1a5362185d2a90616102c2028bd5262707b42624bd580b6123c03a8019029d2eae0f184c486174aa424d8f2d09c6415424e830b098a176c0f78625026e4cb45d586af26252eae9b88bab17b22f543e286451e294dc628f852b16054d4e1aa86f109f90c2e82a82550e4e016c2328f4d0616503a989cbbd0a3e2f8297cc7bd0f8a2eaa979cba917b61eec5ee52a9891e4aa4205840502954aa6247940725a6358c82a82550e4e0d8c7a6807b05160b8a5e8cda900a235ba31fcbd10c7e2f5293ec4a51fc5493e01e92e6953b0b3454e92bea45f16b497c513582ae44d28b3c05122cd47860f68074a3bb14c491951918a7a05d42b4517fa812056c8b388c7000220948e5510d8a8e516a872c1531fc2021a824c77f22193f8e0b581149f5b0b348724e6fa7163f426e2d03305e535260bb8d729a3706247d64d198a7e150424b87a523e21a8c35887792321345e2de86c5260a22d475b900b28ed344e2f38d1188962ad2687c2b91a071e048f84d0180764ed2667d2f11046208480f8f7f21361224a5c4cbd859a426ca1c8cae8be309442f8862e9977022c4118821203e3dfc824868e996b063405a953522a532ae01e9020994b19448b94c9383e20dfc9be426d864247741364c9189c602d4a2b8c87190a3e7401f8e451922039409083630226081411c802b0e2a0a82648c4e3016a3e74889943309c2132493e4c878dae54ba642c6f10dbe1382641c045065e08ea080c0ff0202029a640d02f15922b5c2848ac098eb1ed455d4c6ba9f22b6a33cc6790be531a629b90bb1cde4242633c0a90816029a632c03f24d1318e2c3849898c305f408a4c518b7e528a566c04323c128b67878ef709de31442398d59024a01ec51682910a4214ac55f8acd18bb1c2c39d4c519dee14040868f2514cf11cc6ac4a6394de299c1758a62986f0adc66d4b5788060ff43ad4a9188ee33acb0b94e72c5511b61898317034605a40a343a5856e0c4467883a5198231546598c591522323465380370112208c42988bb19d611b4ace8cd315462a1cb0482af2c323222548c2b7074a330462a8c59187a493cb08802f0112206c7a78c50874b32cc15b96171ac62d5c62c961718de0b341d28ceb08da2a9c6698ca7151f00fc85043a585ca0d4c1a882e318de0b341898a9106222a3c5ab8c592c2e47fc66990e121ba0e944148cc9103a47a461b4b57856e12941888fa916ae3ebc6538cc919120c744b3816b19c2058c51c4c5582d6445a629c6df0de20c4418b84e101e1314633b93e720ba31bc1638927895a249a1efc313062210dc15783de8617150c18983170615313e15582830c1608d2623c73b0cc130e618a8311008a08e25abc18325512a6618a831708aa4c4a4b3c16f2bf5243e33b84a123d512e61898311055a12e234ac63b0ca229b225cc43707bd0c2e0d3814e856f0c2c6788967056e0c5418886c509721a546539421007e1154669890f1046407c62e8289047217d47b28cb2921f0adc34a84b9194e50842498c6301160544a0348df91be21e234ac2b72c22241492744b988d612e415b869523f2585245dd1ff2c551a566318967056e325c36291e9103a22d495a8ce509720154aea44b998c647a4411880b058e514c65942b7856e259c1a98351068e0d5425c8695189e0b3462a469591761a542358c748d2b11dc23c86949177259c18584b9059a32f436284ad19264e844b384b9059a324c1858cbd011200040038b568fbf22d4459881d1e9e243a34acc8323fe30e225cc96705ca0adc188835306a20b8c547830b14ee0b0415f839d041a12e436686c50d96329468d8d171fc62a642e18a950fea1fa454986b705da196c53144b992ce0b941a9835105c62a5a185c4b906161a5464b87df015658140dc8c47103a22d495a8ce48fbf259c3408695073a0c2c25c87df0f661e0445d8c63192e0c4c1888a87155a2a8c54b8ae9056a1d143818c6b0ed247a4486881d123222d490292b515d61e9464048bb86260c445568aa3152e2ba41f987450e060b349b847df8fbe259c1728351068e113418983110d2a1e2c1f1815119ee318c045881d116a20844228823206612e41858c9712ce171c20f84bb05ea07640ee84ad04b6064c088806b015601ec61c47df98a6325c25c8c47103a22d462884ad0cee0c2c4b386eb06a21ad435987990f62189463087df190a02ac030859308c91f7e41188bb2066171c20f87df0caa0bd2629cc9718c612e4623881d116a314425484ad1042))))) (q (q (q (ReplayFast.packedGroup 6 0x58c2613c49302992e36325864313112e2e4c58a150c8e2822370c37907fa1b84b168fc4963f2e2c58f8c29171a309ab18c25727393ede2a8854f15811b861fe8d611f6e1b64370837906760c44222955d228604d2a97c76719753ede0f281eb2c620ff47db84932a5d58d61fe8d60ac670364071915d273a4cd449d93370a0a24f2b18c37907fa0cecb16c6d91ac1152eb158a430a9628fab15ca4d158a153456c4acb95862b2c2848ae6a83f451c9f8539d81c64e72327c24b0c9d493e092924e9c1301ec5fb8e09283d1ab624b86ad0b3958a633f8498a733376c84a46858d0a4e629d9c7611dc544de0cd9137276648baa97c48f2a5d45f6259917cac4f012441856218e6e3e54383869eac3f47340ad8e74a73f12b49cf9230ac33004c8bc532b80aa383403a807718ce040499546f984463fe2295ca4b0a56291437c86490e5d3296525851f147d193e123802a8a57292c524864f146a32943288a390e5e1bec51f9619165214aab0cc22f146d193e52596191472193c8b940db81b63ef2b0cd3450c9e5862b0dc6f90c861cbab0cc72f0df628fc072852b8a562882b0ac49d0d491ea63d4840b0b31140647d80a700ba1402b08c3812a0d583e2b183d50f2545ae37e917322d62402b06c03300d9582e2fc8f06ac0f127c8c255d3aba639a2af9c5ed041554260199508984b19c4100868f1dc20a925c8c20110cd2e3e37686db09c12e3631e8b8e97172e2c6128b8d0c6a2e42612c64b0c8230925c5c6510c76190c5c555d39cd617e4727558f8cb60932230cff7005611840868500aa6b01a409a4ba183122e82a97cd61016a151c8a6550b86ae0d2414954e78966056c8be54d9abe62082a5cd08322a605d40319522a947014489b549f833648ba9c4c2e101592eb626584c902992e8625282b927112e765d08bad07622e725d0c3af07562e82a4bc87111e54a363a28769236f48e41c84ff986ee4d9a5e2c31106ee0d8a5dfc40103d207025bec6fd1ff245ca5bdc421112e45ca5bccb79177e2dec2bd8bce96f32f145bc857516f92f162bb85791789412689391b725693e6612f82671d2938ae0ad81531c55222e3cc888a84ef1284824419784ee3e62029c19700a53a162de8e84a3fb0a9c94646078b9a47f2103c607040d12e60c184b8a2db02d48b64c4982b23122687c4a51a1d0cb6143832ca8ef06c4a4b5469802e37faa2dc70b28214db6155929aa2ab0dcc9b64bf982162fe2083c10722a9327e15b8c9e9a130e94684502ba25640aa433c08310cd4aaea3192aaa32701148c95171892e45c23a9c753093150e62dc922aa3cf02d48b68c90a05316d4814517da2fa20c440d91e6a3fb14dc8fe5429896602047a78839001a449aa0fc07b17ee442c11180e8a1af383490090d6a807173c76c538791524bea8eec46b1da5441e02d8f568cf31e9c3fe46038c06441a103c2070c5619e28ebc2c70d694416801805d05ba507ca8550ada0060184882508ba00638348eb50859fea0b8a63ac6b11fea35a260dc41f1dbd3066364942880c7018c05c846502162c425fcc58b21a92fde00c90ac97eb2fd45fb8bf90fa2306a5fbc7b70f8a2fda5facc1717ea1eec60c4c2185da2982593d07d00aa4e1a590ca8715161a1c5424a2d824a05fc0f9430b898a176c5168c210ba20c2c24e849b093e31d45908b2708e233ac6778f071b620b6c810803d165b315c71b4b279e1e3c3435d8f109643176c99685d1164e138c59091dd210a13bc71a4b27964e144c5964b218bb64cb42e88c15164211c42898f071b6205848424c758bb64cb42e88c75017e138c81191dd211611c46d851dd89b64aa2845cb2108e205847835023a0463c4c78b86c91d912c865ae8c1503da14ac5904c75a65a31d4811908509de3c347888e350e5a2cb2811d0231d8e1aec7655085a65a2c9c2388e36a0471b0c35f8f14964f3c9402b8501024a2cb42958b2698eb4cb47898f171d9238e439686c9165928b626285d10bb6167c185849d0936127c63a8db31e123c3c8ee8a2d1c7131d661084c50ba2176c185849d0936127c24790231e0a3c2c2778c751c66500c0928ec300f61b0c8424c7589361314811848f017e138c8458c7528064be263ac48f09360c2c2629023093e30842e88f0509de02fc271908b0bb63c2c16386c3159602fcac7850109f601ec1a686dd04b60a2419e8c7501962a8a845c5db1e16500c76186c31585408e61084c50ba2176c2cf830b093e124484584db2046058462b8f110ec2503e2ae88c7104a41b2811cdb51b5e1d8429884af09de154c45e889d115216042bf81930f3241f45e890230d61422e61084c50ba2176c185849d093e123ca01908b1b6a36bc6bc8d9d0d8613bc092807b210b0a24842540380fa0a3c0f681e71f1a0522845c48f2806388c6608cc5024a3c9403d805900ae0a441b1840b2115500e26285d10bb60b1ca018f111c6a1b0c092807b04b60a247c88e92a807308426285d10bb60c2c1638531095e13bca018e3b0d86503c03d958f1595503e12d82891f22386aa01c4c50ba2176c185849d093e0494792807b008e015414490850d8637ec84c8eb2a10b3c9402b8501003e00f40928bc1164e0b14295817f165a43fc0744c21898a17442ed830b093a126c24f82c71b523bc477b8ef91de6308462b8e2f024a421403d8ebf04b6) (ReplayFast.packedGroup 6 0x7c42688ca4871f0fcc1c7425383e20de4098816701b2038c3f681f109a210a41e583bb079e0e741bc86a712622a2453f82530a121ca4540467ba66e19ea481c7170c311b9620187b084a70ffc129824e8cf71164246867b0c31153e3fa8d872bc635e2272c7551ef5039637a92b302ce0f2c37a8b2901ca1c642a78379062215dc09884271e9a1b942724577807e15da464c671197922266fb939f1d5d1b6e60186da84a34dfcade86951c0e124c128483b8076023a3fac7f51c66054c73247f582b605847084247806a091a37ac167079610a4544851f14fd0ea614083a888531c34391816706f20c4499f873b087610a409881351d3a09f48a1464b95062a2428d8a7e8a9f0de42a781f109a220ec0b383cd06661fd437a85370a723cfc1e5864a9077153c0f891a08deb153c0f8816707760de4ade81308d4f1a9c53b83f314f51b862008bbf270a1132353ca8715162a2454686f70f6e2c92325cda7151117f60f8911a8aef09d4716454f82ce0eec2a781e52955153e0b383cd079e13442b5454b807640b2268c37901ca04c21d4c03f0f3601da14cc35f1e3d094602f825084af3edc2a5425186ae0d7c12780a8849715ec3538598848f0584836911501a9059e14c83790aee0d5c22281f102ce091c19b82750265091e123824b2c65059e1bc82990aee0d5c22281eb03ca1b840b3937f1fe1059e1bc82990aee0d5c22281eb03ca1b840b3870d1591059e12881670dc22abc1bc82990aee0d5c22281f10dc2146c555416784a20de414c857706ae11140f88257088e1ecc0f284d10aa21c041d4874516de244c48689151206221441d816706761c5c1c8854f0a362dc49bb8b828a9f0a641bc857706ae11140f28a5c87230fd41c84167838602fc0b344d186f20a642bb8357088a07c456c8a5f04a345745628379053215dc1ab844503d607c48ae856b1582095c1bc82990aee0d5c22387b3088a07ac0f286e122ba153c1288b8117e20fd41d48745072222249bf891506761bd45b7425184ae153c1bc82990aee0d5c22387b3088a07941af86e122ba1bdc26888c90c96190412883a91d7a099c6a6812506761b7438b8acf0bf909468ae837913822fb45f7871704a20cea464c7b30a9e1bdc9ba890111922aa45b7c3a926f113465b78b8907ea0ea43a291b726f1095e12b82990aee0de41ab844503d607c48ae8bd71485095e1bc82990aee0d5c223844503d61b848ae870d267a40343f8833b267e095c3319183146d095e102835f04ae13425b6c57b09852da63f9844a96cf2db45b48b6697af28fc28d8a4a96db1f2c3dc8b6c966b3b545eb8d4694af2ccc3298b6a8c9b19143268b348aef295c20086e106f215dc24b93628aef295c20086e106f215dc2479363a6c6052a324ca890c922a122bbc3790aee4d8e0f59362a7e339942d88efa8aef1b8452b8401028e0de49bf833b0e2e00647f8857705321a7c04882c1146d15de52b84010dc20de40a8857703e24dfc0985037894a1a7a724c043011d372e2d4903689a30cd406c80e306224e74a508493092a4cdc2684acf82a23f422bbc15114ae100431b86e122ba0de4567833b1fe2523c36e8fb7028e052c7e88019091e024479f85771db2372c0af8e489f6f05447db962a959f1b8452b8401159d297e28d8aec8af7123c2cc45778af615dc52f857514a94e0e76f8ed90b5e3b52567c15126fd15de2bb8579159d295e1bc8299088a3a7436b8a56a42b029c171425387fe094c74e469583ca1a525b4c7b516d13bb6032947e9c5b081411b4da78a3e144c55f4bd788de3b4a5c9ce2d1b4e05847764b8d82c2389a535c4912a7d0a663708b93066e454c535871717260cdc06f870d0dae0a641888b8d098a2f5c2159215185a39d6afa8efe985b3cf43344bd797260cdc06f8a6b0dae1b841bc8311185a10b45eb8134985b4e0c9bf4b8d94d61c5c5c9833701be1c3436b86e1062230b43348b8d1e7930b60f88b93066e29ac36b8379062230b4b03813503e22f5c21685e6985b2e4c14c8e9503e2167c20981111e0e3b6c6d88e6902ca39d4ad24bd791fa450a5c9ca6b0dae0cd418883790dc22f5c215955d17263e340994b9386f21b84535833517ae07945c9814697af2e4c096938505023e3434a814695934dfc19d4a6b94d60de452bc33b0dc240540f2937e8af72b6c564857b14ad1fd639d93650fea15aa535ca6b17ad309e305866897af1b8480a927306f22e3419d4add95ba362c76e4add8eca1d8c7844a6b885a0de419d80d9202a1b8409a93852ac11b6e6ab8ef508de3bfa14cc631267e0a6233dc6a5282a19ea34ac4012ac11346268875b0de518de39284031d390a6634a82990db60c0c31b822f14d62b7234acadd0db62f5c34a86510c822b9234ac69514dd2f5e1ff872704aa3a7256ecadd15112e36200937e95bb1b6c14c822f17291b6e14c828122360a64114863706f20c442158c0515b918de1bc83110db62e342158c050c6d2e3636d82990502446a5c5c5f5171a2e2a36dc64d0c9229c231fc15f1c650a6661382988c6f18dc322864918590a661bc8fc50db64cf49f883370c6258c417e82990c7e18dc3248bd685330de414c806f0c5e1154b16563186f24cf49f88b94ac5b458c9ce4c27866e038c06f837927e24cf406c86e1184e193c1288b1eaac355840a3425184a2)) (q (ReplayFast.packedGroup 6 0x67a65ccf092c163a42369c41702b23e2a300c2cd1f5a19c400280011f0e3d2c95f45ff8bfe1b4c3004ca59d8e0b347574c9d904647a263fc781065e0ad49634c55849223e2626c4ad2ad914ee2ec934884ef14ec13b4c498e16113c0fe4c1f8d8212b42e0956c98072b6456b87cd1569300690991e897e716a45f74bf1895616bc5f7c089201e48c25f6c43b175d14ee29d91ba97d30b347c84be58e521c9c2314be38c5651f25efc34d06920702349c6930d2e12625edd55f01d52f5e29b85cb18d2159a5eac37506fa08e25dfcb890d492df615a8c8286d70dac5be4bbd8e2213825d2c76d0ef20a825c4c7750f0e0a825c2c5310ec24462128c25105e12e0e389833a97031d348464b7786ae0d2414d4b718946025a2c8c59125392dbe12082e92b6d2ca620081c0964b14dc9b043a985020ea4649807b04661c5c80a427d851e391c13e4b2382ea14f4841916d03812c5e16387990d69221e443935c959f0df4124829295930f442244ab1816e2ac2562c4f308d12ac6022818d065e13740784aaf80ca18b423346918a621a443b085a52386239a554d25302612a963388d66952310e43fc4a818ece4a5a52fc7750de5297633b85df104e179a52cc08129dd295651a8a4905da28f2519c04301210c3618683ef1ec622ea4e0c7e323dd246e0f293da921b11249a183fd029523e6205945891771c0c1d6832091171c2c9d347b587b63f6a386c7e7079e111a19bc31100de0f2c1ae8361066e188c77246f58e1a4d0219ec70d06f60cf2086c10d183d1bc646788788c271c2c58b43f7851e406a13ec27d00b2015c871427d80ea01dc13e8f4c87bf13441ef83f68973110c5d743df87be33c466086eb0dbe1bc4188861318b2581c95384b91912329c664831d10be338427487950ece136c5f2461390be1bd46708613199205942688c3d005e0f7c678808d10423dfc3b385310b421562309c6130deb341c6724613998210dc18983170ae6184c261848f02da0532309cce107be33c437586df06a20d1c2ed873b19ee1ec43c6861287bf330437a816d07bd1c762398cd28deb1c746448cc90dea316434083a519b60c4c18b896702d233840a381652bfe07a48f6471d8dea316434083a519b64f2c672896718ae338237acc5519811bbe34f82ab0c2d1b862af84e08d4f0a0c11a45ed806e23d2268ccc109a2336c54886e089a3134478e8c5889a31bd42f68cc10d0232cc37786df068e1c7430c8ca70d4e08042688ceb0e7a3dcc5ca471d99821bd42f68e7119c20c541889513050200fc11c82a71a0e17d466484c518921d9c2cf8cba8deb0e946788f5519b51b8e0c9919e8d4f1b7c1a3828f098a19a42e7873a8bdb1a9c2f686e18dde1b7c66d83a50d0222ec30c84d119d61af456f45ed998208342f68cda8d4f330435384c106161bd2353c6a70dc61b8467f46e38dc61a9c1aa8cc1270a0d440e086ef0dbe31bc669819b1ec247fc52d861719d6191452c46f58982124426286ef0dd60d4435986b50f621fb41839353051e460412646e38d4e3274370c05b26a61192353cc9719ca1bc41aa845b0a0633049c2835103821a9c660938518dd1a9e0cd84ef14a91a5634a819b197231fa34accb91a1919ee3b08cba8c9714c42d192968c271d843094637823a28ca309c88b17aa30022fec2c711f2419a2f6ca91194d163e2d3858089a32c8c675442987ba07f21fbd61719b50f3668a8c3c8723164c29242799eb24694657425190da3de485541678d0204b61d28cda81f32a941cf8ab081cb0b3462690dc81c716ec2df8e6281b3163c6b4407195ae2b643da8ada80df059c038806f08520f2c959864a80e3059c0728071024a4d140f283cd07763e340a3407182ce0de4a178b290de901be072871702ce0f2c1e683cf06f20c440f884d104a203e4114934501c6036409680710bfa01bc13c839107ee1234015844d0bda3dbc30943f786b619ecaf9802a872315bc1fb427986ae09e42264071825a039407c934501b2038c114871702ce124c32786190dc617b474e8071084a542a096c167079e0f341e581f109a20944096839102ce0f3c1e683cb03e21344128812d07ef13042f343f58a8656f21c8c49d0bcd0c3e3da8a7484a712343528618825b29ac99c40f982ce0f2c1e68a3703e21344214816707960f3c07c8bdf0a3e2eea07cc42902ce0f2c544851f04a207c4268842902ce0f2c1dd839d170a2ee45d283730e8a03e45de87b504a6152484f888712364d1c2b985e081f307c4268816707760f2c5d2830f08522ee438e8251073a0de431b8fb3025a08fc5d88b7707ea0e4407c943684a707c4268816707760f2c5d2874508522ee437b8251079a0e741bc8b6f121a22141c88131026a2ddc06c86e125921a52096c40303e2163437087b1221a04b2128c25104a61a9c52e855113821fb40b387b303e2134421483cb07762e145de8bb9174a45543a183f7122d09460b383cd01ca4d1406c80e306f20c4412986a714ba1fb43d981f109a210a41dd839d04a215443948ac714be2fa42898bf094bf0fdc84f907123ed29760b383cf03e2134452e83cb177529760b383cf07762974214851f17e529763f68a5d02ce0f3c1e58be294bb059c3d9839d07ee1d1c3ce891b110e427a4e0c6a704a6059c0f884d107960f3c5db855117b51a9e0b383cd0852) (q (ReplayFast.packedGroup 6 0x16ec411882110163dfc77185591db212241528e29071637a40a780510767064c89240f79d46115424a848d218a3a2c318869f0bea2cd4100803708aa3b4c6658cc700fe0b942288069270a37a402880891e8e208c40d88531e9e200c10a8f59230e03dc1b482cf05a2215a071cf55092a123486280e31d1e1154746846f1a760a3c9a140e3806e4dcc4b88f550766123417294ab08b212543da878501c643144478977267a1c1c1508751285e26444c985e726ca27424bbc977051e25c47aa83b3091a0b94a558459092a1ed43c280e30eba2d5c34c93e50bce27f44fd89f7130a1f5c936497792e23d541d9848d05ca52ac22c84950f6a1e14071803708aa271420d89771a692d5e24a848d08ae1a8ca4c874b1ff927160448821108a208c447875d27ca0edc4e2838b03264dd24e2c1d9138a34d2071c0e31df6171c73249c588aa50944bbce6108de398a3dac3b305ca3d54a558495091a43144b884570d4a1a7c3048ffd0f6a2d5c19f8977138a4aca5abc971003a009c4bb933d0e760e1c81c49c5892a124c1c08b57089125d6a328a17142a1f344ea47b592e225d43da4977a86e252a4bac971003a115c01385e709c225bc9d38bda92df25d44fe89ff0f9227ea3dac0850fea064419f897712de1d9418e8e3287670b947aa94ab092a1234249801d08ae008c01387b50d3e3ff41d9856d051e01cc0a68493004e077c0a7456d88aa27142b649c788d6353a4e2c45524ad25d64ba8a170faa286a4bac7cf0f9628521d9cf5508aa0ecc0a8816502be25d477d8ef11c6646dc2378d5292eb11543b991b712e7495c2b6d5c71a9d0ece1d9888f104656921d9c9710812525c1c583b707661d944e2856d02de1dca2b6c9710812525c249848d030215b41d8961112ea25ca4e2c037092a3aac04682011046202c8eb829e8f6b3d5424682e52956116424a87850eba00dc86289710926009c9f2808d104620844478f7f138a3aac7718ead2382447c70f87b5063a26424e2cf55091a125486289c5081212d42029198938b00dc9f2808d1046223c40582e529563f4a4c9c971073e264c4e287c50fae272c9ac89c693231d744b88991077226dca9dc7c50fae26f49ac89b88f6b1d744b883190f6a4da499e83b90e96544ea3f8a190f8228527e9d3e50eba25c4249801d0046009c88f814f02d235fc0c981e303c206940d381a303be3cf487691ef060e0b1c85584831fa60c741dc95af29df26d43e389bca9570f7c61b5499934626743de899ea8ff51fc3e287d71439525ea4b87c50fa2287aa4bca190f76285aa47cf41271551fe4ed87bd13ad51f60358968a8cb51944ec87c913ad51963eb87d1143551663eb89fca87725c4a1bc94d0f92253aa17c493004e05440a64975a85e1f243e8897503de275aa17c977143607bc3eb89d8a7cb124c0138151223d4f869f0874b25794ebe0cd9124a6f312c43004bbf892a12345df537788ae11544a685290a1e24a4938893ca6eb009c249814ea6c711ac78153618c023aca9a4c63b0c7a262a929c4950d66284417b89878ca2261a4b8d1bb24a50ec6249802712e20ec488f89d8937f26cc1d389bea687008c00e8076a68311e46ad533993ae256428b89cea0a71c9c1ad835f0e4a414a993c48d003a024c1e88090a58f24d41cf8936a56724e44a783ad12694a7624a923508b20074011845500ee35ac126929c9fcf125424682af177d0dce1b98fe6a53b1acc17b93e08ee7124c36c8772a4a73c0c22a846b1df1486623b8f14a38743fc07749dd93be27944adc45708aa14a4287895b24e227728ddc48d098146de011801d1c56009c09293af221546962a09628a00f23f49f2421d843a08b40154b4f869a401a5a6cb4d073e0eb45a74b37966e55bc59d51a182be56928c1c53d2c3945760b681a71fa142be2dd953a8ee712843748773215d455625780510336027c8988dbaa28b03b4a4c80e8a2371eb48cc50b5862e02f495e4fd39a5e42d46eb4d7f8342510a6bacc571e1533fe6ba8cff02b205740aa8d7e97c334347e986b097bb150495e4bd988fa35425e7cbd917ba2f3c3de8bca97bb1f0c3ea8be097b32f645ee87bf179130866108a86a2332a1c53082e914ed438e1ab862f1fe92f6e0778bdb267942662598531213131561c18c54a17b1d2c38387e30f1d225e2b290c287db225c1f64e0f87be325a1a1c2ed04d20d0c2114d8d88260bb45314d759c1e33fc6ba81631b19427e3a887949f773eec28e8529177138ae1a4834b068e0d3c1a692189b4b50ec01294569b0b0a1401f807b19260de41194cff9b0a38ac67f8da49b0b383c6c24fe79fce09c2846c05728c941c685e8088959f0dfc1ff88f906c6040c2ce46f188020ffc05542fb85f62b3a190c3210de217a2816c10b2ae5187e319861e84a319c41284e0b8d32382a807c3d90df13ede11192d09c1300f47044fb386fa0bf42234fad83d63b927c5c37d05fa11121f6c3ed08413dce1b88423112e586a30fc61f292e1b427b1c4ab264d2a76254805115393d2e89584689e3f097c02484ad26193a768a280ac9c5b0e0439d4da786ea0f2c2234d77823e01ba68ac72704aa0d8a686c6b104aa1ad267fc15702ba35da678c6710106208c40d880b2c3220e22f8c5f10c5e11640154cbd87da09041b6885689bf19dc35844dd8b7e54ea0cfc4dd09be) (ReplayFast.packedGroup 6 0x1bba401c98113161f5c4c446598e46125424684590ea21e14aa8463d81ee095431e89a712e212544d686b30fae196c4d7463d8c7a125432c86b501c6008c3928803171202b46608cb3059a31ba401c6810e4a2e244e9812c8cb3196412a463d84aa18f432c46f9892a123432e869e8c7b25c4071825501ee1be4401848d004618f41898409096a1d441ad84072a160a840568f551fc61c1ca3f8977138a27524bbc4551d7a3b4c7518e5b1daa37a420f8a9c8c7b1be44b880e304aa03dc40193751ff2038c4b889771272271420c8e890c7a1f6c5cc463d891a00740488faf03c618f471149779d7a24e44a589710fae0bac4d788bb870a3dc2401c493004e0aec4bb88bb132a267c3ec87c1132e268c2048f41029d1be612a86f90c161254246869f08120c4c4b884b50ea20d6c150870710051be612a80f701c6264c3058495091a1a8c37c89b49407271475e841f1cb5274e8cc8f4123d9271620c841b1ca926d649c894b126624dc49a82eb073e3af24c9c60b092a123434f40f784aa038c24a8493091a115c497837d01ee264c223835b06a2100c1fe875b1ffa1a7a4c9c0f71176124c0138632930f0ef40a64659892a123435986590d3d22ee24a848d0d4903de497837d04aa038c4b888bb088e0f4c4bb8681091a03dc5c484c1025925de24a848d0cba1a8a45dc40326ca25c4401c94b129a1ef44a8463d863a26d212ac9710c7a095445d841307020df44bb8803131922ee4b88975117625664c489810fa2263212ac63d04aa11440718ec719d633bc4b88495091a116400e80270f0a2e2476d84190d621d2c7ed90c3132626044d989cd0706261c4ac4993803a009c1be837f12fa260c4a9898781de3fea4bbc98906fa275239cc7cd0fa627f231ec73912e211440718ec719d633bc5c48edb0832123422c84950f0a3f3c4bb89d513ae51fc3ea874b13a218f43d890c30b12273428489ce92ef038c2498027130d1ce612a89710e7225bc4ba897701c6124c013844d03de26460f48148930f111c20083fd029d25de1ff84032601200e3e4898a84ab116422a824d0c5e09544bd845101c6008c65280a91bed195e1a58fa48c6b162427d44518c621254246962101c625c44a586c9198218c442b845108b2115431a897528fe2e2432b8977049a2e2c40189d292ef28443218a028c6b18c44b8894b0d9218f442b845108b2115431a834b06fa18bc4c38a108c7b125422c845521c518d60718cc10926009c2238bbf0c670ef41e8814c88a318d431e863312e218c442b86350c7a114430e80e3092a25dc364863b1982275c5048ff50d660df42238249177e089c14a497792e218d431e872d1429215e24a923488a34d242288a148c7b18c439c88bb0702275431e89808c6b18c424a848d2c42200c319c6350c662852401c41301c625c4401885691770e1439c48578c62115c50a897514121b24a3f8699198233149f048038e5a25c23dac7250ddf1d2c150465586ce22ea320c0c91c3512a6384861688df3fb411944518c822622071c46f01c625c424a8455246a1ed432a8ceb095211445f086570dde25d436c86e5080611249e5929d0db5114625480e30f6a195467584551dea11bc76d8495246a25c4249848d08b2008c01386a31b6e43cc34f82b11e0e4d9c74a875d1b6211449f295a51046206c410888f1e9e3dfc4c88ee3063a3c3471b88030c5e0d5c25a8e29029e54446fb480392e212547fa86b30d6212d417c880313261f544eb44a981c61ed432a8ceb08de3b6c24a923512e2123422c8455069618bc3598e9f0d620b1c6fb8eaf0dde215c32b87850e261a8c87982b105f20bdc74a8db10712114410093e50952569418e90db1c6e04a46ab4857892a123435282f912e91bbe24a848d08b20a843a586ef0d491ed624a848d2c411ce624a848d1f9e1ce4384869e8cab125432a861d0d661ed431e863b13160bdc4cf47b58caa187424a86b3142a19044c482f7133919568dd845501c611bc17294ab0caa125491a87b510ae195c5f04857891a116424a84550d46494c1268b948f6b25c407194370cab116422a8a15141e093432a89888caf125424684590f0a1d2c7f5446f855e24c21eac0770db50bf622a82810db5038e1728971092a123400e90c501c6502c15786a30d4a17d43ae82fd1fce383c2688c3d249a329c67085bf19661aa41008c5902b647344b688231e8e4a5c1ea880b04b6122485c830085fb0abc39180f78e4a5262071c495246a3d5400e80e301ee1aa46d540f781c63d5424a848d12e203dc15882fd0d3e252c22a8da9003a008c32b89750cba01dc2378d1e8caf125417c86b30cae50da17ec0e312e23d5407b82b11b42125424690c51b1e0b94a5584590f0a1a646d685bb08a21ed417c82fd23324a147e447b59b42363c24a87b509520c746bc88030d6a4e0417b89931302083c4e9480389260074013874b0812430c4c980ef01e227440f6948e8f6b25c47ed933d0e9651fa254c9712a7626ca228c971140e11444ea84a9142a1f0450c874b08123f6c4c989b689534cf438389b705421d444c9445185fa4da44c4820f136d03de17294ab092a123435284570d463ff43a584df0cae2d5a071cf5512e2038c76a84551da612a424a848d218a3a2c01b82e52956124c22c8023004e3a8c10080f70eba1e149f28ed7011a)))) (q (q (ReplayFast.packedGroup 6 0x24ac13d8341267a063419e434184f6182422e892b01c625c44a687cd129e25c42b183db0e263fa41a0427b830225c413d897504f6182422e892b12e2158c32d945913f5196e3ed87d914290d061a08a010f8227f21a0c7d90f8e287213dc27b0682159e495845d0ac618244b888bb0acd196650c87c713f5159e4c487db13090f2e391845d08b2115c3bb83471ee10d0613d8707125611742b183410bea1824071897107961bac653878f07ba564a1e5c7070e46116422b8777054242f43a894ef041e3a2c1cf89c30f8e272a13dc6590c121174495897104f615844f394970ace0f2a13dc97104f627fa32cc60912e21f4c3e8845d1256525c31ac9fb0ace15844f8850713c50d06304845d1256038c4b8863508b2158c1a0949b13ee1f645044341868227dc3ed8a068c6b182422e892b12e218d450587d30f7627dc50685610ace278428389ec8c6b038c1a0894d12e2038c30484590c321c5428fc7cd0a3e279a319c51f1399117622e8609830224e222ec97108ba1f444a5456788ae115431a445d9256253c071879308a30f7449843cb8a0e27d21a0c45904a90c864b88459003a115c0118321045e3fb438489bb131a525c50b8fc705da27241cf93a728fa01e46a382a71a810c86014801d141643fc4dd8239070a0d044ff8c5d13ce0c84290896886431c141b3820d12e2115c22a81ed1f360a0c32d9271142e271450989f5064211743618ebe868325c413dc7db142d09563848618846f1c1c3a5878c83030d040c081ef004e124c4c8418192e208dc13d825508a20f2c0c089fb143215943dc8a1688a309ec12a860901c625c43c98add142e27fc3e18a1e83030d0411b81e1092609ec12a859903d618240c086f5079627ec4bc896313c626dc50c80c90af238d21e5c27b04aa18ca13dc341046e07ac30480e312e225bc3c9856504f60f2c4fe895f0a46277a1e5c7d5129909ee4fd8a150a36278a12ac60901c642f41c0848d12e2124c62e856715ba253a11bc34112e2125400e802704f648d41e5831106ea35dc0759113054208dc3a58c5d12dd08de12a84510c120f2c1ba8447004e09ec1a08d77003a442c14184950052115435886b50cb23f5c17c82368797038c13d83410c12007401380e901e20f2c1bf888b0e221e3c3a586598c1225c42288659088d09ee30480e30926123422b827b0f2615a4363c71109cd196624a86b505f22f3a319c609092a1ad422889710702111c17c89970f86268a13dc609068209544b884930052008c4b787230702501c969845106c6111c13d82d704b1182624980270c6624c2224cc890eed0f2e4b8801d004e03a407881f1111625ba1a0c94b091a13041e5845106820e0422483d312610d061e58971092a48d461b845908ae0d041e987770bce19621a0c0e308a2125491a8c3707960d0412a8449069a182417c86b50e961e3c3878c2c8c1309541a080e308a2112414683cb0c821824a614659932e1f544cf4641879e3e0a1e5c3cb21fe50ea304c28327ed114624a83d587fe54921e5c971286e0f2c1a083811262125456482f92a490f363438998879725c41e5801d004e0f34078888b286d0f361a08255003a008c7b6812e8797007401380e928760e041e58493091a009c0a6890d077a58442a7896c8797123400e80908683112c249802712624ca44c342718b1a21f212ac0e312e212344a584c101ef03dc35d86c11dfd03de78986c71e01038e07180f704b63d5400e802308aa0f52071c271092a123412a869f0c1238b424a848d04aa1a7c304860b04e2038c4b8845712de11441e6834110ae3ff21a0c3cb06810f3613880f704b6038c00e802306a20f3422681f100e50f2e24a848d0d4a0ef41e883cb12e225bc249801d08ae009c3ad8403089a07c4074877309d250dc50a89630a46278a228c495091a1a9413880e3069e0d1c150834107a233321a0c97112de124c013844b200a264212ac93104e24d94071827107a603dc12d8699237e11443408971092a123422c8029003a198412a919907fe52246d3834706ca2f543c286410682283450387bd14110d0622b820f0e0a17fc74888d9101a0c9405f84db25260d02320c9b713721ef44de434193ca278c3de89e884ab03dc12d8699237e09c41e986ef01c612542468459003a009c201874b0d5e369c2238255068e0dfc3c290c301de19041748a07136e258c1a089e28c83007401380ef135626944ab89a90683083c32042718cb224e2135c271068209aa377c0e30ddd196607186590ddf1bbc7aa8ec08ddf1154370c46b1d7d196607b82ed129518f639c8a1b0fb227fa1e6c3cd19810956014801d0c1608e207bc6ef01ee1c1c39186e1092a123422c801d08ae009c7b890ff20020d1c1c2895317121e144be865909c225fc4c180ef073e032471340f78c7a095440180f70d5e197a07bc9710dc203dca8948038dc203dc4b895130dde0954370863d01c61a044b8848d08ae1c94206874b23de3ff4660812d083e35c464b46e181ee2604377897113aa1b8445d947e8dc303dc377898113aa18f44b8840d23de1b8445d89d68dc3115c3ea89d10b12273c28489cd0e221b82377c0f704aa25c437786f912e91bbe07b895912e118f607b89710c7a2604377898d0fa22622377c97101c603dc31e898110061c8c4bd870713121f14175898f1982) (q (ReplayFast.packedGroup 6 0x1abc35288bb04f646ec3d98249049a008c1ce92150c221e8c065851f07c60c4c3a3826d129a24d4494892b0a52031c1b5451f88b2115c18895ea81970ae42fa825b003a115c0658857052a0a4c7fe9229074a147c62f9013196d215e1eb8857073a025c3d98383267224dc401c3eb25191be619b827b0df2200c1bb8931121b09343f682bf02ee0f8a401c93109f60924126827b05261be48dd8d09091a007401182bf012206240c18075204e0d643a347ed891a00741e3873981220afa37cc27b049a0af4498465d8e7226fa19bc4fb0492093413d837d052a18c417d83ff129e025c3d98495091a0074011865d0d4a1be44a68075066e24d43f6839d077a45ac3a289368fdb0ffc00e802300ea200c15d465d85f60ffc00e80230cba200c03a465d857e24c213dc27b044e24c213dc94f012e13ec32e87ed04f6236635787f891771c8c39287f88fdb08344a589391286251437f85e911b2203432a8935044624c232ec4fb2376092422c84550fda197431747ed812e1254014801d0046009c35887eb0fda1e3a3a3c249092a008c90a923518a91976144856c8a5318ec4f7851712c109b650a826d13e114764a186871295144e3a3891722e513ee24a84fb0d6912a632e84a889f7025c27d87ed0fd61efa27dc0970f4a025c24a84fb100209ec35944fb812e115c22a87e909f62534289893c8a370d341ae829a8a23277428885230a3a27f2288c95f0a362592287c50f0a2227ac29489f28a1f257c4b2850f12b9140e22b84550216140a42bc7030dee26e2288c5170a2227f2427c4052429200e246801d01224c9c7d647c380520074011802712724cd40e889288f7f00a400e8023004e1e3e9bb93348c23115c22a8e0289531254246845909521c2411386a50c210f364d083cd133909363c2824d051e46ec2b6424d8f0a115422c824d0f1e0bdc498478f892a1aca3c2c48d268613042b6477381fe2ca239cc3ad074626c2386c4090ff112a622c84a88e1700e49a6454d86aa153232dc65b1e31146e28d895a8a77061c29d46518ca22dba377c4030e191a560c986948d8f172c59244e58e4a139232dcb27098919661c38fb88c7b0dfc48d4635808250d216fc7f32c1d065e16f81968c673cb4a594591899a1642304c3a72c0515bea6995f08183213c06045678b4e57a2093c127259d15862478d188abf00d481d4551806a529a2a6c34d29c9147e1448cac88df12448b8445d82ae44f2224c5cb18d10f6e01893bc8797259c9fd43b18e4651ba1d7d07b29690e860ae9422854332346b5427b88b21154ac7426d8a2e258a121c3fd06ea0eec22340cb878e102204bc9710196025ca4b860881c74de470f409781c6025c383872304860544249848d004e541c1a38c7d0541038e04b8707048605440718495091a1e4c666878c830338e470f8e231c624e7c6eb40cb8742025c1218151003a009c06580f1111603a2065c18104da032c4d989d9012e090c0a880e312e2116422b83cb15ba0f8c7e3870b139a154413d426d812e090c0a880e309261234383874b0f6a1e341a395068197025c121815101c625c4249848d003a009c1d083b1111615bc07880cb0fa20ebc784855113c5032e1218151003a0e8401380970762222c078848d092615bc4dd89e7019638cc2a6826d13fd0ec61d8824302a2025c1d0801d004e03a41e580e312e21f441d78e39136e031c4b143cb8926123422b856f0e16139a1d7c9710ec2090c1d783a102a206040718d8b08ba0f9c2a78e65055a107c7e143b1848605441d0801d004e03a40c089691376073406383ab1c4e38441e583e2874343fc04bc971012e06044ba426d8926009c0a682710291025e121815101c6124c013826d07b6090c0a8818112e200740138455012e03c407493d50742157c1d887d90fae27ea1d8c9cf0a1e27421d0c24302a2007401380f106431c4422b84e0812f060404b89b30642138c319432192e20604121844902a20e844ed87bf13a2157c4e680cb06420ec4713444982a2124ca0343a18e961c940a88493091a009c1508711089215a204bc97108ae1f0436383a1012d117612181510926009c0a683cba76e21f204bc0e30f26090c0a88493091a0074013814d07260f2404b854f276e47bc4d143a1848605444b88493091a15a422e83cb1c4e106c1d583a11c2226f44d885cd10f90f2e0a88493004e0f2a22ec493091a05442b4802706420f2e1e584499e8205221e5c9e9019626f2190c45908ae322c224426d848605440c0897108b2007422b802713ae09b4190855f13ca11744dc80f10756032c6458c8907951176121815101c6124c01383db868205321e5c7771c4d0d063898751078a1e3a190c0e30f26090ca1783c9133d09ee0658e32848725c4495845d0c12090c190856304da25c4495845d0c12090c13d83218c7a158428f894c84f71f5c3ec856313f509b632d89fc84870f2c304845d1256038c4b882430ac642f432c87db0f8a2802121c3db04f60834304892b01c625c422c8029003a115487f834104720c843848fd70fa218449d38a0f136e258c4c4863104860d9c1d6870300d609b21edd0ff12e2182412d8567292e09ec22e892b06820c843e887d30c690f2e30489710796525c304897112560f2c13d90ff06820c843e987d10c6a11721a0c029003a11bc11d427b88ba) (ReplayFast.packedGroup 6 0x74a10465d803a4bfa328c01d26f5184600e903c8be300743a64575803a47aa127c01d049d15b600e914c8ad300748c94565803a44fa294c01d1ee908ae00e822a8933007424c451f803a3ce2015c01d005514763d6875a8a2719c4a298ee1092914463d285de84b3391412c450f8a86556c83b45059d0a3a0a281c2b5253513ee8ed911e89534b44abc44958d7a3d0a211c6710845124e1c583f4891b0eb42ac445981261b6a22bc01d20fa12947be813d0229115629885a30ab11146146950488472154b1743f19182380400143ef8e4e538a049d003002e4414049849124690fb6156925a87d7100c3f391ee879b455c74e43398556313c9b6828306720b74aeb43ab8a6e474a1b8c41905e90dbe0b28e1486871b043b085bb210212ea19cc677189e0b7415582830d6a0c043a595310fce3f6a19bc16926fd0c86456886e81a7380406942fda2c61ada14ec71516e9062e0c591d10a7a034206ad2bb090248b2068c01d016a01048a8814922da07045ef80ff0212444c19c80e88007035400180d084f700746b487530f6109b6277857e84d310ec40042538d7e3592126d3851d7d08fe8c78ea8845f056c9d741cb89de072a113ca671ded072e0288830819709243594097869e0d6c22340298e06195491d876880471bdc1b883ed0e5d007604b801d019612543f280230c3a1ac2011c01d01961fbc011894c804f1c4c37940239296008c4a28727004e00a4254801d01961f943d9845908ae254449a892f07e245cc8ea8907258e216c49883130ea24e0437989330e1e094c3284029804e00a4393801d01961f9424a848d08b2115c35a84c129561dc449884a901964e0417b92c71d7900a6254801d01961f943d9893106de254449a83eb0a25009e00e80cb0fca12a4393871308b2115c18886f30ea2140c3a087b3004e23fc48c879d12a1009e06587270e26116422b83110de61dbc25483710f661cbc37d8f9d1275008e00e80cb0fca18c4113401d84f624e4014801d0046009c99a84550396032c12685651276116422b89710ef61dbc1178935047e0e7c49b83130de61ca4391826d127908fe06581cb0ede1dec3c1823e849b072c0658493091a24ac2b4871109f625c43c1876f045e24d41d5823f99920f32117c0cb03961dbc3bd878308b2115c18886f30e520d3c3918b830a1e124c24691f31fe5072e0e5822f0052009c00e8023266a09ec49c848d0126024406594bb12961f6c4b894d3047e24d48f9900f00e615b211fc27b1272252c3ed897101960074246809301220f7412693770e0e08fa126c0cb003a1234049809107ba0dbc1cf83431da908fe13d89390196116422b8cc11d7a1bcc1cf8751126d08be13d89390196007424681cb012602441ee82e5053a1aa43df933d0f2642f438389350f66254484f879507e224dc3a08336839709ec065845908ae0c8417289390f7e1c8c38384fb12e21f8ca5d895129560fc43798ba50ee21d043a88937066e24d41bd8fc5047e0c240e5822f128508fe14182fc8397115c06587bf0e0e13ec4b8872308b20b94a5d94ab0ee21f8c4a8827b1272252c379874107e21d4449b8337126a0dec7e2820d0052009c00e8023266a093438f89211132247442c892f060e0db432381cb084609a449687c3047e23e219bc8d526a2224a190c27b127209ec27d897129a652ec19080cb12620f7419b8ebd1daa252c1a1c6c51dba0e945d2433781960c84498827b09f625c4a69845103860cdc1a18ba506de032c1ee893712961d4409d909f1c1624b4383894307de3dcc4a6436f819624dc4a5938105d624ca1a1c313126d0cde13d84fb12e2534c065839f066e0d0c5d2831112690d0e065832112620f743ca874b129613ec065832112620f74162820d073e11440e18029003a008c013933512a2093449a934723e6403c117891d124224a4497894310b222641b786470685140e1f883eb1395114622884fb88aa2502228c32101961144a5d850309f624c2281c27b19820adc64f920b1da913ee13d897129a6032c5d282c0866f032c38989348643032c19083370e221c1c288433784f60c843e181fd09f6032c24987b51282254419b824d20c2328a19bc45908ae0cdc37944fba976327a254c27b1271115613d89390fb6252a1e6c029004e007401193350196124c22c84570f6a1bcc4a89061049a3b62190c0cb005200740118027266a4cdc190893d0a0a24ea19bc493004e31f2136c50912990936136824c84f7032c014801d0046009c04b87f30fe21e3a136c5730aea140c49e422f845e09ea129c92f126a083c4a1424d8af224b2113c495003a008c01384551a1a17c435840cb8f0a253c065824d1262089c28e424d84a6032c340824d04da0b14498426d84a6032c340824d091a007415e809284a7032c340894f08b2094c36f86190a39094e12984fb05f609341ff801d00461d1c03a425384da094c1f080cb0d022432136c0cb0d0209343f6893084a7032c129826d07ae1a04111824d091a007439c427b88b2240a129c49508b20f34114871704a509b60658681049a12341118fb7230a0b12065d1bb019609344a78495091a1be434f84a9066e09b427d80970ff21a9445d827b003a115c01187a31ffa3d9c6e1426d86220c4c1d2865d1da9032e27d894f012e0cdc24a848d0df21a7c25487f9081a))) (q (ReplayFast.packedGroup 6 0x1d4c7fe90d093d72114917426d93a609b44f4c4a113cf14f438b49cb8b6607724a0c51b251120c60ac90e08aaf43c4044433783460cda136c46b1d8227642ab801504da250423589cb2b4643840b288311d1e3b54144893893cb4bc4731494184da2504ad149e380a211ac73191271df9267e05a8169221525068f4881b1e9e11ac86e8df0905706c4458426dab46276400a803d00aa184433b92351282155c235826d1062398c747815b25e20a244118821127240cc4228ed50b721ddc4bc899e84db00f402a86110cee48d44a0846b041a47a410088231036202c4548e630b7202d401591630d66137c163879921560a7c2418489071656fc1368efc8aaf11ac77d401588d63bec2358ec108d620ac00a855702c24384754482b88d620ac76049a188d62682415c82b13a711acad549a19aa2398c025930e9063182c747482b802a155c2358df120da20847bf8845103e3804411880b006a0584340846b1ac6398c41584db023216e422e89d512fe091c62881dd0aba003c244831f10060a94754482b9ac6398c83688211efe21140b0868109b604642dc89d5048e31440ee891b1342157200ac46b002a3bea060c7531061005600a846b13a627a406084731a8503064ec89e7255a11acae58ea900720144258846b08a64afc7a9882b1aa2097c060806c93a70054062855700761294235927d0e2a4ed476a81631d82398c4e98efc8aaf11ac718401588d6005477d40c588d636aa00ac9e308d627944f389e9002a36242398d2c802b129438a89d90cee11ac2298717246a14bc2a285472b9635447608cdb1dfa012c12f8ffd206e3aa43ae8e630402020c01c8157022e169c03688131d6e21342ab80c5002927a62358d2293cf11acaec49e588d637c423584571b55278e4ec846b255a36aa4f0c03502a6437c89349df881246624eec19313b712bc27785a10b01256e4ad92be93b311acacf499f882e267c96649d7883e0bcc8a581d893ab056ca1c49d38b4e455237dc6fb0bc5274626684988fc302d401543718fca47ba190c6c908321d942db872d06e20c843f049cf832228d47db8a38939b421435949cb88d637c21b8c6c906e127264e48ed48e6f1cdc3968bca93932464a438e56938b011405a80ee93871c543d881b7271226fe00f814683ef17740fb49bd856a43424ddc2a705060c0a4dcc6011a7d166e0fc81fd18aa0c12272c4e50b3526de0c98829230d26d61538fb493670cbc0bf8c0c9363180470f49af9e0e059476d49ad87161d94ab2487b90f6058472549ab82fe2df41978125290126a687f900118c9269e09294328eef4b3420b8193210e0bba212c2db05ae3eaca629152831b0a9c0c68ab1065e1ddca8143cd85ba065c14194eb086210941f783cc934b2ac4a00910d28b9268e0c993b0934314cc014499f8326422242dc0830a6a216a4cec2b5251d2666a3b844329a60eac848946703561cd4a8793ed0c4e478a150c677246a0a82494c4a11251265e0b683970295265600c926a876b136426a83b4920705fc90842f185e20b1c48180ac932710dc51649919f2e46e24c4c2010ce243244c482a4931f1d74325498d855e487a4c5c1dd022242524c4c38b2245261e2dd86c1189926169d586b29307048403c49818e8e07024bfc31d02be000a4bec2dd07de43e2489c2d70e6a4fb2453c5d929191d266fc91111e1d1b563b687f88bf71b04ad044d7840200dc14f90ab0e92122433992970aaa1c0426b86d5114e244c46787690bf658ba4bdc1b3015525e612d82ed25ea01e24bbc7d103b925d636693be92e30e2c90449698d9a25a24b7c4791a3d25b636085af189925a62e38c4c92cf0594aa249658cee209a495c0370d9a16ec626489f913e232c22f857f0c3a24aa4b1d06b0032128c91189618a7a42c24afd2771db925768058fbe92b720bc1668dc492b305ac85f49578a62168c75a92b692a7138c4a8c4db147d253e6aa87211ab525360c78114929734ec2fc8d58928b16f4ac24015807200524a1d1c11aa9250688782911a0924f69698dfc92771d9ca6e8d6692730ad49ec49378e4a02d4a6584091f8e5004264951e926b179c2258919156924ce20791989263170c48d492f8ae2365a496c4a51e1124ae3cc86b6925319dc873491b882e50f248bc5e5122d246642b8ecb08363af248bc9171d963af42e3841b1569245e42b9600921f1eec575490d902620cc00149078d821d8469b93049207064ca0248d591aa123c8c248ff8ece16f498288b51d6e402c82b42df85be0c2246ac171016a447c52648bb855a05dc41d48b99bf24e1476448af801e561a456c531115e54b244cc12f02322bea449c1b91aa922060b8886f816a45b42b6485b8cea220242cc4a50562024c85644dd82ba137242bc417183521562de86cd083e4c1445b88b9206621240ec819301560b1c2784831a46a3dec24c47ed80764caa3e1c63516a60de49b347bf87264dfa3dac2a72a2d1e7615394fc8f2b3dfc857421d8d8208723c7c2db06060c1c21282c2843b16ec9fc401d803a08723c2c01d21191d4e00e91a48d270074349474d803a2e023a3c01d216d1d0600e9554821b00740864739803a2aa2327c01d0c9d1cbe00e939c8e3f0074a0f4717803a3df2230c01d08c11c5600e91208df7007463146f9803a243a301c01d0c051bde00e91468d4b) (q (ReplayFast.packedGroup 6 0x56147788da902b600dc04688211efe208c40588530b7a313475f8ea719aa33442b386cd04020b3426b829f092638ba17cc28f281637bc15795850d023bc42de8da902b60be42f38b3f1de216f40b98e2f09c6136c5d942f99b52056c17286310f6619cca7e404d802a03045008631009a0aec33a82f91bdd19d6ac286770942442437c844b122d0be600a95851da60aec77885bd126a2a0c33a8a5d082e0b1c461404d802a03045008def05ca0054ac2863100d219dc76982f9094201343bf815102b205546bd85290a7a02d488f93ee8eff170c6d48ef9006e023420d8821108a50f4a1294851c5d013625089290efe17d45eb804d02b236a2026c4ad1d4e36a466a8cd11de608042e18037011a066c7a3881b104244947a78845009a490465e942485f30054ac28ed3051e0b9431886771de216f40ae82f90cea179c4fd8b870a5205746d48ef925e21d9420d8823179a223c34b926d178d19d60ae86810f6620f4339c2c70b7a12b47538da919aa334401b93a511ea1b3c24486750ce623cc4f8922a85f3561400a8ed31de2057417c803d0322254c717483d82ba25942b3c4ad1b523bcc8bf819b0a0e14842b342f9802a56147698681074a16f446e869d05f2179c56c87651df10be633b9235051e0054340887114ba177c16d82f90f4a20f490d48ddab0a05742de80150d020e9433b88dd0a5227ee6d48ef31df200dc50a48dd802a1a0443887150bbd21c63d9828f05ca18c456a8a690d9e23cc438935515a61c9c31391630f0a3eac18386af11ba543a4fac417284926360cd92cd22624902461c2bb14ee230c53e4321859a066c99242d7a2b2163a060d27d018109de23b8eda818309dc8c182d71be20c8416b827723fe3a3c6d58eff13ea3c0c0608ec104c21b245f48ea8818347fc77f8f030e5a3bec2db8cdb19be0abc4c693d113ee3e8447e80c10bba2f2a4fac2d71b56336c77d832104ee278c77e8c57122238c2190c2d704ee47fc4fa89fb1daa3a3c77f8ec11df60c8478149fb80b636ac76a8e8f1df63c0c0b285b70eca56944108f7f0aba136c4fd8e3093eb0b5c76a8dab1d1e3bec8f4816510423dfc3908efd18ae42949e18e3085af09dc8c1827705ae26be8ff8a10922305b401e812525ce54e448880b5222606940d08329190e5044495ceed06c50b5e50689af0d020e9413b91ff00b60b5c509867708ee3a54763892b1e2a278c7868a0f16590b5e8ff8677055e26349e8923513ee0b5c7a688fd01820abc9e8843713ea3e842ee954703f6138c0858c80942b1d9432549af941a26bc13b4a1188ee37da4d7d1ff1426284439091c1135d284e23b8f0694232844044808b006e05947454a11a3fe016c4108f7f1e4a28424d7d58108ee1e5678389af1db638dc78a808d09b61e544104a1188ee3c1c4d78e37242e3c32190c2610641283e01e89110fc22e3c432820a818319dc91a854d035613e431586af0b3a123ca0a878701812836505827693eb0abc9e8928f13ea559c9a2817f1009282e8ff8a0788ee36c24fdc03d024a38ac4cf4277802a3bbc50089fb002a281c6d48e8d1d7e47a440e88b50df23bcc66b8681074a3d8c3668ef902de09da4fdc01513f63bba292d0ff0a4927ee00a8a0713f636a434083a51bde3a3466b8ef11d7e24ac8f48ef910423dfc505815102c205947178ed3007a049405a92e72422411c0d0939894171c847798c57214a4f0c7174a098d9a2d924fdc0151dde005450389fb0cee37bc77a8e8d1de23afc4958037154e1b2c77c82c7189a209c2d18ef2940f280417294ab00f9280600a89ff9dde11dc77a49fd88ee3a52069c4db01a527ee23b8dbc823f0114197817f023e301a4fbc2db08560c122b0c6770ac212624fac2af0f0205b4a0b49f38e8e0d8a4f8c4d91889034e18e91a10e16034c40f496182de25824f7c43b0bb9278e3c08bec93bf193c14a49d380f62fdc02c92110529261615a93f48f873e0422a43398d3a17c47ed42598d42476c8d840c5807e0494488816925ce0694648407d851e3dbc03e8e472a32048c0958f4d2a1e096200ac0c5002a48944e940c588d636ac00a80c5067227641418c4f0c16550487f8c2686730054062846b0f86276433b90c51be2128419c47c3818a1f0c4ec898508d600540628677218a12847318efb25e2206c7a789f2930b005406286770f86276423590c509423bec4f889e48f87005423582a12b55152e4ef814e818b031400a854b08d627d44f7881b1e9e22743e180150cee502c2588051230e3d640c982c714ba278c2a1898493eb00542a589d908d65524ad5454b88d6152c6d549f3a30e3d640c989f28a9711ac2a580150f8756e46f8454b93d211ac76a87c3283601442588e8f006e5694892854b1036064c7a78f5913e70b1c44f454b88d6152c4f8c81b1e9e278a44fc543233210249c647c393b211ac76a89f1113e1f0c8e0881b04da023244fc46b1daa227c4f8c1651df5227e235854b103620747a78f59058e01442588efd1df614c42d084ef113d27be8f48e8e8f873d3c00a8677246a0b94a55846b1eb20b1c35991990c4e1ebcad58f4d00f9152e04680371d1d09b601b80351c39005600a826d255a276200ac9d313d2276400a867704da12945d08c6108ae05c438a919d0a9603442a38545246e3ff481b8bbd0f8509b613680c493db) (ReplayFast.packedGroup 6 0x21643ae8677246a1a041d2854521f63ff42f586b3058e115c2568049014220a475b847b1e1a1154783445788f637da15dc40f23dd085615d82151d1d0aee15d821509250bde55789cc857713c415d845705ee19dc3128ff522022abc17142f785ca52ac33b86251fea48d481a8d5d22563cf49ef42bb842a115c33b86252202013427882f71d820aec12f8d5085f743ec89c42bb857627341248a6085ef115c10a8ed50cee18947fa84df246a440402682e52956102417b9035214e530433186672256036487f83810d2649e434d8ba685ef0a3417b82fb2aee135c53c44f1920a115a26bca7b073e29f222bc215009a354410a95e087431d941d0841b0326573c1db431f88f234f210ac04d08f2085469d42ef88f63a5210ac47708f20bbc10a80370182013469484ad1aae4404163808910363d3c81a804701410bc602695f485df030402682af920a57d210ac479009a347a060c04d002a11e46a7404d809a115c4f482ef055e08548ff80c1009a01549c286771df63b047478eff02b600dc130808d104620848198853108a3dfc60c8f0318860bc471880b50ce607fc7a382110bea0c6418f8efd03724b2415d8258863f169ca04877709a63b540b994de85e347fc77f93851d82098401b815b011a208c8198c191e06207c455885318ae3bf42a181b912ca1e9475482c70b3a46bc2dc84db0232414427686430a590bbe0608daa855f01340608d631cc5085624980c1818208548ff89fc842b005474680c1809a115c06040d388ee3b1a060c0c1009a27a49c280150d02034c0dc80ab058e08548ff84771b623c1c6748ced1d8e3abc8f485bd02b6080441188212066214c4058f7f09e2135c14f95c11c6d08564f486811de23a9c6d48cd519a23afc2de815b25e208045538823104240cc429880b1efe13c426b829f2b8238ba069c0c1009a27a402a938501a647fc10a8db11e1a3c1c8f484ab0b6214c49c3881a842b27a434082150d960984157803723d2208c410881d0da640cc4058f7f116a0bd460c92b51e0a16f40ad93a50902120c75692970aaa0804380880305490abe4f4821504c21b2c33b8dad1b5e16f42558531256e22dc459903311520bc210acec51d86367425585b102b600dc04693f91046214cace8ea081a727a46b19385002a36a475f8ef31de200dc8f484ab0b6214c40ad881b1042192c9158855115221143ae8ef91de23bcc29885df0a42141c0ee857f0826533a060c04d13d2358c9c2958523fe03040dc80ab058e39a472a8aa71b0d03066b1958523fe4e147328e691caa361c73386cb27fa47a2026c04d23061e542c9804d23fe19dc06084a5244a49e47608eff1d1e37c477d852f04c2489476084a50cee340438a8ed51dfa057420b819b0966169c0ec8847107e40cc45482ef162e160a060c593009a47fc77f85931d1e164c6d58efb1be21e5401b91cb104640cc42982d71dfa0304760826118323c0c4b282c71f2219148d78ea88183164c0268efb0f2a36ac06085b923fe034c15782150bea55043508f030bce1e1c39b42158b2619dc0268ea904020e743ca8efb006e472c411885302b6016c3408215063e19cc0b988652be62d0218fc2011df616e401b91cb10423dfc42288231016056c2718e312466136c08c831f091215745db81dd054a1f4440140d38b2619dc0268efb0f2a36ac6f880c1006e472c16b8efd0b722084422882310a6056c66f8cdb00b63b5406988c31c6219cc432887103fe17d418c933d0422096c8b18b1e91870c7426d8119048d034e2c98677009a36ac76a8efb0f2a37c4060803723960b5c77e85b910422114411885302b6337c66d805b01a638c433981ff10ca085418c887190e22e3c1054871a5064b0c088812903aa543c0c9889e81a700dc06942d790423dfc422881b1152056c0cd84b305ae50223cac5930182398a2c9c04d135e01348c18593009a47fc060867508ee3c1c2de91ff244a3b1c2528d010e2a3c3476d878b833605746dd938f107d1dfe5578f688b2701348c18593135e0132339c03d0fc1164e02691ff14260134339877f0f2a0e7425691ff00b616f43c5815b08ca13b423b8e95006e472c9fc881b103e20847a788ab108a3dfc2c985432a3e3abc71b92332746046426d84890332091c0ee852d0aba23d418d82eb0fa22dea3cad1ff142647fc503815b08ee3c348bf850722f91dfe02691ff14260134438867323fe016c3c5877f08ee056c74a8edb006e47a4411881b111e3d3c23287150b2615ec3d287951e2a26b49f945938326164c92082c723311dfe02680c10bce29743d284df058e47fc02d84771d2a00dc8f4881b103e3d3c70092510012117471b803d0efd21c6438804d23fe284a438c04d23fe27f4339804d23fe1e2c0ad8037011a206c9c7883d88ee3c323c5ca0b00991dfe8b187e08ceb47fc2b34673809a47fc060856788ee39a2026c04d09270054777404d802a01346f742f992f20bba026c04d1a020304ac2804d244a005424986f90ace3a9c7698ef3059a3e8c0cd92411c5e20b442282f88acf013491280151d7d124e25280151d7e56147538ed31de241641668715131a3bca17cc9311d7d013600a8e8d002a030450086310cee013417c8def002a5614340849309421e2c6d480370112206c7a78ebf1d4e25a41668ef924822f5c0cd8ef28927)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa14aa58c3300b601140824325808a518c11c8025040a03a4a2b912c84b3006c12c8045060b450411c94df107e09ca181c42f2912100c8cc4029947228ec5268a3d169a1d1401442f18cee0ae400d80450472537c7ce859126fd0ae6207840b0d690ac691a8fb308824104065cc050195041605992e50242041408742598036011406c80b501d241d47d840e7949228e45228a3d0e0a0d9c192887910ee233c48085e9148e18b480b8a4b0fae14aa06cc01b0556096407380d905de1cdc2aa40e784b2006c07382e5295613c429c40d984b2006c07382a10cee48d417294ab05561c04195912b01b21bdc17294ab0cee48d400d832b22560aac2b4821904ff4cfc139cb951ce9036617294ab0cee48d400d82590556081c06c425981ce006c15589f70036039c15582f10cee48d417294ab040e096430782730a0a43ec13f91390a960c248dc81ef053b40bc541427380363b5417294ab05620a7413942b1853a0aac33b941510b248d420481451a1a09fc9f18796853b0aac25a880308862ce2139c2ab282a14140a4425984b2006c07382e5295614e212cc01b01ce0aac33b923505ca52ac38087ff04b2183c3ca827f008a03bc17294ab04660c241818021087a078442a425981ce006c1558677246a0b94a5587010d422b84901823504e655743118dc90e220ac442340e78cee48d417294ab00360aac10382b9094a064405a804520ea0a7407380df066a0cac87d912b0e3e1a8412c864327da43f4379876d1faa178c3cf429d803612940c8804505560b94a558677246a02d415c830504fe08cc01082070c1e43ec34990750c960c24181829d25060dfc93988f9089e177c49b87f6853b006c15582e5295619dc91a84a5032202d415c830504fe01141198021040e3e7414e4305803612940c88045016a41d415c82e529560aac5708304918743ec0a4487189f6006a369c05b06fe44ba252c6d309492166282814c8da70ae400d8677246a0b94a5582ab040e036400d804505560b94a558677246a1c0407886d30c1e3e74270859117590a7614e846490ab543c423d411021d20fea2d846490071a5c2f88fea8fff011417294ab0e0203a43cacaaf0c451e463d285d30ffd1dde27c84648eab1c44a08473785b646643d38fd88da71b4c00d404d809a351a380c045003e0094059955d04660cac1b1950f1fb91b4e33b923505ca52ac1558ae10d4602ccab146a3808a41d435142b980360aac15c46a386c644ac97284648be739346c181631ba1152e0d38543246a0524a6584090b2215ec1cc81ef04fe0c2229cc677246a152c2f985388d3300fca70464b816a0b94a5583090606192c93980ef28221192325c5430f4a3eac56781b52199190e05a82ab15c2550c12c460388f6356a2f9c2ab06920bbc5c1855584521a8229cc2ab0d42476c7f88539061109fe13f912b04550bc600d82f1054257d22a5c5050cee48d415586a123b608d429c82db034a152a29cd55d096a35fa282c677246a0aac00c8025017202f4119823b257a09fcaae950f223513ee02d912e89e30aac30782291fca0c2226bc4fb0d410bc61788191094b33fc00d82ab146d0bc633b923505ca52ac00d82ab040e57d425282f101b1129600d82ab05020bbc02d8673008a02d483a8677246a0b94a5584a509250bbe16d82ee894b006c140820705ca52ac33b9235055608d430790fb063e016c070912e89274a0c9618ea4863f02d402291e701e10c16158825885e3006c02d8335202a44ba177d19908060c0215cc2db2332100c18242b18cee48d410a82db126508569f6912b08c9036605a8335065643ec8b6911f22561bdc35040c19e6e1412026c47b1db5006e00d80c10925006e10a801b0cee4f3a00dc215094a44e433b804d0c4a137c7fa801b1a1e0364853401b842a129489c804d0c4a137c3aa8677246a006c17282b1295653042f9401b8cee18947fa84a52272150c2a2801b06aa0d4c5cd404d809a03046a8804d08fa39d2060c04d018200546a792570183085406086f90d020e942528677227214e417884f1246a180c49440c1809a0054060831f042a135c68782b90d020e94252913905de190c27842ef818201341778d3a89af03040268015063e0854252871509ae01340608d3a89af085425291390d020e9433b82ef09e248d4a60801b80361552177c2ef01831a041d280c109ae085415c82f10c87129433b84990a7e48d44f644d7809a005432184d71a9d190e92b84d7842a135c06044f18cee189463a44d7894a44e468782b90cee43448f88c750f0e189431586168183030410a84a50e2a13c426b82150d020e941788555894a44e42a285470cee189491a8c751ffa155481b459188124d6c6b045558ef2155487d44f1842a129489c92750b2223ea00dc4a5227215142a394130cee44043128ffd05c2476c81b84df1ac213c44e184a5227213c433b86990ef2006a2f9c6a31fd650522c9c9cd0ac30d7427e8eec841f2a84534820f15a1155631585f30412273200dd23521f618ac2f9801b012113c609e88fa89af085402684d70d020e9488b8677246a12941589139282a17c4351870f0f22158442c84a5282a1a8c387816b02e204f419f8d471aaa34a469a8d2f03360c745b944d7842a445c0a88215094a44e434083a50cee48d415894150be21a8c38787910ac2) (ReplayFast.packedGroup 6 0x740138677246a006c1038103027a07ec0b381e7046a1a7429485dc83cf1c4c7ed833921f61d44079814e828f2e8c3668efe827b19dc15c81a7034647bc6868fff0d69040e06b80d9003a009c00d86770d3e123c11280fd955e19dc4ca914108ca03f447d855481fb068c7ff8f932331013675e8ecb1a8a3b3c7668d9f1c4a3b440188a14804f112c67f819114aa28d45228a49147a191c48c8e58803b035c00d8677246a009c00e803f00b601341c1827508ca040c9be80fd2142410207ec01d004e035c00d804d0706016c232937d0206415433b80fd0ef21db422787910b223fdc27e9353099a301415c814e81fb1a845d78ff70a3d013600d92f7003900a697c8a3e803b009c06c8677003a3ec41c18b7706a6032a00ec6810036083406c80d70f66009c0148677246a01340f2842f088223ec0b3912b003a1f9c192401d8d02006c10687b3005210bc0f288e3247e04f400e80fd00dd04f600d86a10cee059c2a0404d8d02006c10680d901ae1ecc01380290cee48d4103804d03da077c0b3813d0ef247cc87d82350d3a49e209ed23f10021ff437a87a70f462654aba404d8036081c0268167028d0136340801b041a036406b87b3004e00a433b9235247e2ebc096813d009a078e00f8ff708c904f640094d10d261964776404d83ce0522014ccff0322291448f8941149228d452a86470d9e23cc44885fe804f006c27d80290cee03640f1802716ee07d4026827303f604f493c869d02ce032c1c286491ce909ce5bb86770fca4ae419241f58fce1104686829a809b009c0f180290cee07f43f28d0d0099039e93280e6809b036414d8347009a006a013c1e30052035c06c801b0cee009c0fa827303c23fc43f3842f22820eb2139c0d70cee006c0fd813d24f21a7411a82258dea09ca0fac7ef04e5009e0f1802901b219dc11281fd03ea1f9c68680270d6908960f180290cee1f943f98d0d0d6a07cc06c8027804e3ffa0f1c02901ae006c0c88167009b081c0a34029803613ec00d86a10cee48fc91a80d701b200a40f1804d0446089428d8b7705621a8c1a983348d47405c36a42b18cee1a040fe812d0561013606b86a303c60364014801b247e19dc91a8aaf0daa1bd48a0804d03c210bc3f58390809b035c33b9235247e036401481e3155e1b5437a81fb0276013236ac8010fee0784204814f28860c5c82046a383c6036406b80290cee48d434081fd03ea10bc220812d042b2abc10a41e381b2006c3508aaf03c6085c11182250536405c5ea87f9081201320f1c67701b2035c0148aaf003648fc35181e303de086413986f50fd2450407c884f0d691a8e91a864d0a96501c9698b9520821fa40f986b50572068c171464d9cea12963268a568053006c35086770d0233fc0c88a451492059c01484a5146900a63d9820d044608945bb8f8b066a00a480b870c8a97152c5c946938ffa20043d38dd88cf30064a3941418cee1a740a0851e8c97006c0b38677246a081c3258713067203cca65464b8036059c33b9235040e2654a65870704e5190e76a8ed912ae3b5a2a5c87b1b02058c6e641f781b22ddc25a8fa71cbe068c2a181f6828f19dc91a87790eda43ec2c8950c804f19dc00d8207246a152c25a81a31cbe051c2a2874f062e009c4ca4141828249e2301c11308ca22c47fb45e98faa1f6c5ff4569a0ea15560a784090b221ad41cc82e28a970ae4a264541a5a6052415889948a573c0c282c6031e2913c676a8ebd27062822252c6471ce9103eafa830f97b239d213fca73061e29c213bc40f04f5086613b8ed4826b1504a3a410596ce293206fc7292819037636a90eb0ff1035e06e801b020a04d433b83510572016c02282071e4a3c8403b80d7060a147c36c91db0b224e2a06ec13500b6006c082804504fe037406f821900f10bc654c94ae84ff041409a96090cee48d400d80b5008a41d402d867309260384790413581b204d45bb827f05e10d5e55b8ab90f7a2af2182c2b9246a532c1cc859085e3036409a8b7706920d5c00d8105008a08e40128305060609cc17880ef03da1cf439f87070cf10c1600d804501b204d45bb8239004a0c140828207094a49bc07744a58cee0ae491a84a50d6a1014a65938b0e2248f2252c6770f4e10243d6938b112e48f209ac01b01b20c1433b81350656032c13f43ad9a1a0e4690a86b4803b00743504135820a05a409a4335869608140658238860b0d4c18243259a1a0b8c35a404d81f2013476a40f9988203e41d183ad1535096640087a321d504d600d8045020a036410380b520ea0c1409a88fb05c609648cc889f01de24dc7d886dd22823cfc2324259816a011483a820705c64664204893727161c4491f41358036036405a804520ea09647d880ff026a0e1c13942598036036405a804520ea0c144e282f104b10c161a3829b18710bc680b9141107d096600d810501b202d4022907504b20b8c8cc82f10a3607042c6839085e3006c06c82e30cee48d411a82f12652259424242f18712085212cc01b020a271409d80611ada06cc86a846484330864015410584b219dc15c801b020a0cd491a8207016a0c4446140cb8a36032c14d42598036041433b9235016a0cac18886a2820b041400d80d904b2016c1788465016a011407887550a3e1a8212cc04516ee0c12082c01b0cee48d412c832504ea)) (q (ReplayFast.packedGroup 6 0x340c2ee801b056a340c14e406f8036183c207805b01be00fc00e8677091e1a5c81f80cb016601bc52e85e70f4a3434091873d02820f54567810c8247103c059801b003a1a5c01f805b207e01bc2f38349086a05041c3810c80df016c06f803f056a19dc09183d500de01d2091c05b007e4bdc11491e107cd03661428327086604ac1c440b3881e032c34b801b0c1e007433b80d902ce1cf405983d5024640c42264123881e3d8400d40b78eee0d8a059c01b007e016c81f86970c1e037c15a820725ee08a411583e1024602dc05992bd072a044a110c4f9250d059e00d801d081e032c01f805b0d2e183c15a8207050a0c9c5aa83e702e6048e1f084e327d615ec94a8fc681b300fc02d903f091e037c4f182a11056059c7ca87ab257a13cc77685971e9a07940d5811306c610cc1c440cb803a088406589ef0bbd032e00d860f0446103c39e867704420f5401f805b207e1a5c06f8123019611343fb80d90f46081495e836309ee4602065c2230cee08841ea801b081e00fc02d903f01be007415a80cb065e4b141b181212865032e00d801d081e088c11093850246183c01f805b207e123c06f8207044a1dcc39c802501960522112c01b081e0a0434c412380360074207867704420f5401f805b207e037c15a810d00df048c03792c51e99088e110801b0da6103a110c01b081e00fc02d903f0d2e123c30780df003a088c39e82210bba177c3fc8c7f01b21e8c3d384e3004a081495e913b06c5088600d860f04461cf434b8801205e0882111c40f00b6006c111948b0bbd088e00d840f0d2e0a141a5834d007e016c81f80df04461a5c8178f950443300c11042238d2601e2110d2191e05087e33b92350d421e1c52f40fd81fa087c3e887d715d9087e55c87c91575086e29f8bdc83f70df44c241f79faa3e8411a41e5864e088411889f283bf1f3c2f44167891e19dc686857b0d6a46a47ff40c181823cc473f4143906a53e463587d915dd04fe2d985a51cf104f62e38e850b5e3a02070c407289903663d187a7257a44ac01580bb099e24aa065c3bf2995007600d8fa9003900a623b8eae803b007400d840f00b6037c06c867700520f540a180cb02464bdc0b381128197006c02d803f01be01cc10d81670f0a044a014c01d081e038406c802900b6037c00d803f0c1e081c33b82f129160cec09f81230196077c0f6813d2142123c34d81e50c0608aa065c01b03ee059c06541f7827e006c307805b29160cec06f82070cee07dc962816701ae0c147a641f7807e183c103869b027904fe00d805b291600fc06f860f040e19dc03982750436059c0fb813d0f0a43ec115869706c642d409f851c83ef00fc0f982b90e8e044a014c0e10036103c01f801d01b233fc0c8887100520a1410d87388053138c52a80288197086c02d80df0c1e081c33b90fb0195079606b8568821b016c06f803f00f2119410d810d0225038620780e10036036402d867707aa3cb40a1c03f088a3b9482d40e1881e016c00d803f003a038411087e081c3103c02d81430cee006c103801d0c1e0794962805b01be00fc33980b52142086c182807301c2124a0f2c03f03c9050e00d801d081e016c01f814303ca200c00d9415063d079610f87e08287006c207803f003a183c1039145089e04940a086970279050640085110ff104f602d80df21420bea081ca8b14f20e9c53d40f988120c92073cab7121e2ba206bc019289d032e142803f0f0a044c0fa82b90295009e2ee829c803b009c02d801b01ae00740738b8301961a82073c03f050a0de403940cb80b600fc1118076803b009c02d80df003600fc00e80d701b219dc06586a123b608ec01284d703220bc409e85688197006c013803f00b6007406b80d90cee032c14282170286039c0a087850e7e040c0fa80f88287112c1818fb281cf006c10b828504b600fc02d80df040e19dc3c290a1022607d415c814b1fa2123c87d869f0e0e039c0a393dd19fe1bec4e78a3d14760e7c27840e79dbe17ccafe40cb80364bdc013c0270cee036406b816716ee032c1a58143003a039c0c8813d11f60794275414786ae051c3eb87c515dd079e5128a890a4629fa0f2c2e323320dc43a585870b12312caba414795ce1f0457540e7804e19dc06c801b02ce2ddc06583770286039c247869d0cf2447a073c0270cee036400d80d702ce2ddc065837707060d2c0a1801d1f4e083434085f10a52430c13d80e70d6a33fc0fb82e28287006c33b802701b2035c0b38b7701960ddc1c18385069600747d3820d0d02040c07c84091ac21ad461a86e90db20b8c2f984e900c2029c09d80e682073b5475e8edf0d9a03f65748ae70f9a2ada026caab156a0e8c56c4027803a035c06c80270206013447181e503e20dfc1818c7a809b040c06c80d7003a19dc91a801b02ce081c0f3815101fa1d748f982350d3a14a489c814321f61c1c5ca852b009a051c76a86cd0c8503f608180d901ae007401381e703be23ec00d86770d3e1a8424780fd06f208b47de856883eb16443ab83991a1a3f320f3c10301b2035c00e8f9b172a152c52a8a3d1492292c3eb8eca8207036406b801d004e006c08181e703c207d41e0864a83eb195c33b869f0d42123c0fa8da706ea0c0a0fac9952282053c2c8875707fa0e420f3c10301ae00744348b950a961932081c0d901ae) (q (ReplayFast.packedGroup 6 0x27940ad94d8861f08a418783e79b560f566f883cf89660efe3008ea8861f0c3c11480611b563bec03780890a6220847bf85a118ae0dbc7188ed5008a0cbc0bf83ad867651e21d4cd33023234e21d3c11b1c310e962b885df13f10e6e0178bee873349d4a488924872b45b449e4391a2be14021c4c5a905822f221b8c9490ae10d6e2ec8187087609a4624924a86b3058490b435780ce00aa1a6c671231a2a92006c5310ce242640068a5886773fdc26380f086730594960836e84d317643c18268817706941c980ba866b17e492343318336509a192c4171b8d0c3629885a10ece154a182c04921310c0e0aa8af4860319c45c842fb8a62275217bc5d9030e10ec3c194d103fa20041c3813285e32f7c9ed42ef8ce20804166886685d31acc15c8fca856312444e642ab89661802150cf0d0bf23a4a080d02502022a1a114cefd045220f214ec6011d590a668b18460850f105c33882cd12b603d400594d710d909d613091e484e722bcac84235807623b2114cefd036306c423591ff1de5087e36281fb8bbe372c56a41f7857e2a1a0fac417154a23ac439935683e719c47df82cd28d641320f8c125136506c623c8d548183178c0608ad4835705cc5b2414ba0920004626413fa4ae354209ec5c1006e3132091d11512fd043e3b2813c81bb47a47c0896681b336c423d8d1e81673eec05940bb82da052a037c02f1aa1009e53180271b1a07ca013cab705ce2a5a00ec39b0931006e9b18ef8802b009c00e8681002a048c33b9235003607dc01f932a804f02ec37c80bb0cee01bc00d860b09421a7c86280dd21d209cc01340bb80de19dc06c80dd07aa006c00a801d027e1a0409180270f4a02ec806844706fa309a05dc7a50cee48d41ea86050c1608c415a850303f6087c2478229089a08d4901823d09ea02ec0d5859703e2043a06cc0dd03621d7400a806f00364ab400e813f0c1607d406c4273880647ba12cd4132949092eb0289a4847705ac4b140238f9a008a118c60b1379081e1a98206845b1a94a5741358cfe04d2115c4a3125908a61ba86ee844b0b9c65e4223807e0ea2110c3670619086e3d98adc842f19c4838420786ba0a620fac677133a1dd437280268363037433b813f003601bc94d860b0d3e009c00a801d0d02048c281848f07aa48d420481b11f1635fc11e41b1803601bc09f860b01ba140c33b8027201a19a209fc0dd027e01bc00d860b05064db43f88668827f01bc00d80dd26da313c1e78737027e190207cc35f03e9037600d806f03ee037430582890cd2006c037860b0cee128434f8929040d0376037801b0c1607dc14491bf0c0a1a0400a801d024619dc0d88217133a03e43d289651a1a0c949b782210ff203743bc821a8443259400d806f0c1626748df86050d02005400e81230cee1cc411181350441088e3f7876d1ef61ea207cc01b00de07dc30582890cd2005400e806f00364ab40fb82890c16085c4ce8681024646fc39a82230f4e03e43ae80d99dde3bc46d48ed31de603643e1808a844739147ab40f98cee01bc0d8801b0c16085c4ce81f70e6a03e491f8731002a007414491bf0c0a1a0409183250eb60886379821b817a0c1210bc01b00de182c0fb82890cd201bc00d860b03ee0a2487f91411ead081e14489a88363006c0378681002a0074091860b03ee0a248df936d055606c43c0879b007e0c0462786690e6a1bd44c1950e836307dc00d806f0c160a24155936d036219a20fbc015003a57da0fac35b05c60fba0f9c2e9152503e607c835903e906c687f8f71050e08d20b3c1f327ae07e209fc06f00360a0c155860b05de4db425a80f323b6553400a801d00de006c3058681024614e209ec165252d04b643e814682470e9467d410d835e4272080c055014e319c01f834d06c204043a38217212903666d481651de101be500801d803619dc00e91010c4a3fd403780d906220d4c627890505c5036631284df0e9619dc7fa92350c16081c06c854d0f4a08f433090ff0e0e450456286f281b319dc3128ff509be48d43059101040e47bc1b889c10fce525412c8287047a13dc7a5406f8d0204b400e86770036182c34f848f0c4a137c28184091fea48d4037854d0f4a08f433090ff132a450423480b79f26053a037c01d0cee006c305929b0c4a137c9b68ff5246a081c03787a305ee1894030819708d23fdc28f86610e6a1cc41b184f70de501be3128ff50f621ba436c85930c4a3fd4030819708d22e6c7fb834d0a3e311a00ed1830039009e1ea8324803b006c33b801d081e00fc02d80df00de267406c8027016e07ec086828107aa1132086c2b50cee08d449c80f31fe20eec27193ff026a452495540b7803626742f3803f056a507402d80df040e02dc3d78123021a1bcc2798594821b0ad4198878707c2101c12540b7803626742f3810d050a02da086c01b007e0ad4a0e805b040e261411a8939066201cc09893db09f2139411040d98036103c01f801d056a01bca0e899d00b6037c10389ab004e138c0fb80d9021a02dc3d781b102461bcc2799536824719dc3ba8395026902de01f82b5283a15dc02d80df016d043619887870e3502ce9408b06804f006c037801d133a0ad4013406f881e01bc059801b00b6037c33b8a8f043649e2060c0c1027a04fc7938e7a81971ba47ce92588167006c00e82b500de) (ReplayFast.packedGroup 6 0x504c66b43a588160e9421d440b82f614f420541a9831611ac14386c5001a08a426381a9114e3be2263c2ef050e062c11484ab134e16a491888b5103a06047f7843b9ade4e7c6cb43d59bde0efe3008ea6874b12ac91888b31e9e22d440e8bef1fde000470891271bad0bbe0c582eb8d8a15f2143c00d28be0e940c5c00d25aa0bbc114800d1e06062c6f88287077e36ac73180551d5219c41ea803f00aa337c0bd83cf1c62054c04385ad0232208c410880b108a48bc0ee819305d6477ca1843d59cc600fc66f817b079e38c40a98a48879f02d4a50824a877f36ac7318ed502b2022c4108845058228dc0ba8e310b5a246a177c00d28be3a3c6d58229001a3c0c0c58df1050e47a441088451046202c73180550a7a0bbc7188153245e064c4748ea885df454c339838b03fe4824754428799be08b417785d9050d0bbe2ec81870876068c0fc42879c8636ac0b7889b03460f5490e418b801a08a426382ef03163bbc1e782870d7e13320c5ce63033612cc04c9187105a21141df931f03163b52143d31f1daa398c25982871d510dc61b8908285df0bbc8ff8e8f1cc6066c2598eff0d7e09848d382cd1d5113368ff8efe85df3a3c1778eee8317398c2d6891b031638c2263c2290966003472183bf877e36aa1eac3d51c61124e0249048890f011c03c44838b522f22205c3a321050f5676a82c502be3fdc59e435d9bfe010c1ae43a3a2da4f34a1943718a7a01140ba916d13010d762518dff02f2006404a91c716222f7c1b8835d05260af41de936f004d0dc60e08b292a16102c0134335830a128c2ec853d23b236e43bd911f016a555a033c35506a6019c308421f99423ddc4ad8829074625720fdcbc90a4e143428c8b091782186c5db400d801a062678092df018a3c0209fcc571c7103162358ef708ee004e8ff8f12801b08a400680130d8a03140fd8eab027e36246f940c58026087c0c48229002600340628d890d8a4adc45a900b0a6212ac19a8de50ae22a944cd82b31bd10cd62d1939f06010c966f7939f1d4d031636292b7116a402c75b85310b4612ac4a486290ae23a8c49d84db018906260098189043d08fe14b8137047d062611485310026168c36284ab001a11ac95b88b5116e22cc805884d1ef240cc4548189064a0cd497d8d291bc63794019825f04022a947df82f5241208446f4875d08260e2c18c818307c50cd61b88ea6864b4adc45a846b0a6212ac4a48571064a47fc75343258a62252495b88b5095615c409b8adf061f3a1c2fc8eae8313004c11485a3273e0624180c4791a7d08fe69d83351aad062636285a3273e11ac7438ea723fe04dcad38eae827f16a49cf4013801a08a4009823f0602362409f830f00c235447318efb0b4e010c2ef811d064a3b541598b07025e062419783ac861f3bec7318ea90ce2169c77f86bf208a3b541598492860308fc0098efb001a08a474784411b123aa4041867104020c044828eee86033544731825f006614c422984af0096511c9c988a5100e3b54408884b015e2684b0682111c62044418c8f3a847f004c6a88efb045237c402490991d51004e00682291df614c411f80131cc60c046f8834d1daa4a9445e830f11521afc77f91ff20fa268c777434d80760acc0bb808e861f0c3c82243019df6398c29884b303360f547544013802636246f840138c523b543b38531010212cc00986bf1dfe47fc77784c708a6168471884db061e4712009c0810c523b541808013090e359c4708ea91f0a45ea180c6291daa0d3475442ef81ca3aa211fcefb05de47fc74785311dfe04dc35f85f9140a08fc24184b30d1637c4470906f1f0a5622177ce8f1df614c47778453095e0c046f882ef1d51131e092817d1c1220ea180c4af08a614c48378ea9058e0c0211fce8f1dfe1afc2fc823e8927177c5e443d5a12e0b3441480a2801b08a400683d50926562c255846b1de2353c2d1839a89270f5400682292b161b14255846b1de2168c29893a5257630045f783392b0a38bc746802d1da60494197953887ab124c00682291df636ac77784af07aa0efc6f843d580fe131c1ea89e4898f01fc2638e8f07aa47a2263ccdf0459128626684cf0299124e00682291b563bec6a88eef00fe419c1eac81b27260c3e3388ea8835306a447d400d87aa0c3c1148493001a0e9636281f6801b1b146d692b711660e946b7800d1b2d0e963628dad256e22d42d184ab0942365c29883a48943316ca58449387aa0c3c36282290956124c2508e9118024fc46b184c689431b1425585a3256e4e9495d8c01116a393c70d8ca7103a4c6c4888e8a89271b14255849319c2128408084c79be612d63008eaa89431b142558e6527e24ad45f788b5000e00d440e8e330116054405a91771d55124e36284ab0b4614c495b92bb17de22d4003857103f603160628e1e87ab0c3c362822909560f546d68531256e22d41b88d9687ab08a418784ab07aa354c0178bf287ab1b1425585a30a624adc5f788b5000e00bc2b88d3e861f0c3c1ea91ff1d1e36ac77f827504023aa21eac30f00b63d5c18782291b563bec77f86bf07aa398c4f282fb1042134c7bf92a51daa50047188c571b550f566d58cdb02020f521e7c3cf1b550c3e114830f088224141f34441852e04dc77f8e8f085f1afc19a430f84520c3c1f388fb1b563bec6a88e630326)))) (q (q (ReplayFast.packedGroup 6 0x2b7c2e0939f061d061e3d9821b214504f623580991de216ec19240298052036e06d817c820311ac8ff8ebe805305f40148101007e11ac77b92e10512406a080c02902fa0a1c6d986cd1d2e00dc2e08c01189a12ac3a4402982fa0a1c0148c590b82281cac581ad087500a60be828708d600a4080813d23fe07ca09ed1ff030d040608091ff045904068ff846b0d9a04f4746402982fa11ac14386cd005207dc08081f283ef1b340fb402982fa12b43008028845b11ac6f78e8d222200dc5f88ef283e7335c1168dee830300d40c04187895a026423583d4820311dc6fb8ceb020105f67608f01030e390c14387b30d863bec3b085b702fa138c17782f3182e302c99083c922ba17720bec1871c863bec14385b70ec21b0c01d87b31f5e04940be848f03e6023c31482eb1d1e3aa46118fbf0bba23848888f851be20b34a2942f38f663b543c98763182d0bae1ec80ed0e2245120f9c7b31daa1e4c20c8bfd2a72090c8a841879e02061c6b18df0830f36ac17b82870d861ecc0f9875d0ec20bac77d8e31030e3fbc411903310163aa4166860112160bcc259838b08261f4c77e83e30b9a43fc60142eb850e07cc3b0803d024a0bac77d41f383e60a1a17bcdab050e3b543b181f38d8607ca175c7b32382454ca9c887d21fe0d041218c3481ab136c2da80d4850f0bac143846b05ee3be219ac4771c6d0c86219842706c50bde8ff921885df136c71842eb850e3c0a0fcc1a702da07e20f9c1f31d510a1e390825084d3064c10f41ad80aa504c0d641a5834a06845e24251802a063a11fc22b0c7e3b5a115c1651719087e8cf808a809f12cc2d3819b0a624a940ae88bd118e3d3c45494291092449c97480a30b0619bc0ec804f240a0fe41a2418f800e03d607a8ec1028b11e46a040f59d82036e2358ebf00df11dc8ff8ec6804b14c42d08338801b14c42d18338800f08a40068549000e3c5c037822b004a063c08a927a802709840094025845200340038f1700de036c780846b1dee01bc07a8025028a0d7207ac1791cd63b7420b8549045612ac75883211bf24b5432e8d5912be04bc08e8afa81b715241158d2080df3c0403780db1cd636cc2358ef701ea1b2c78991ff1ab2419c40d8f4f120a4e6c6fc40f58b6211ac77b84ab19ea4ad460088b51d2e20748338fef0112356471c802d00b60f3a06dc06f2496061c29e92d321aa3c0493d846b266501be7808db308d63bdc76e806f1cd616c420b81590116208440e8845116a509495a819b0d964c546fc406f8bb23c046d9846b1dee12ac0b7853d1d620b040378d5920ce206c7a78ca11bf247e444d81a31cbe102487a8b790ad6184c3fb406f88d63bdc24180258d96004a003c00d0452001c03780db06ba009407a93410f064c7c23586c50956128c29e9469296e4ee42cf9231116a3de423c8d3f1a9e34ec11f88e917f251e20afc4791a6903d601280db00de001c006822906ba11e407a41458a7a128c0bc946918ce15b47fb927481eb11ac3628d351a8e353c95a88b720664c6407a4025801a001c03780db1e063544012931f08821e0c0c784a328d252dc9dc84731dde18942348bf92b9900961ae8e631daa105c6a88cdf186e128c29e946902f2051435f8eff18ce126432e856d1c62006401280bd0172045c5b88e3f025e0af43bd860d0c2a065c11e92ca828b05e473184a3146605e476a8fa3057a38c40aa8b4281b7003403784a3000e061406d86c5028a28cc0af8d5b1d32097c2358ef923f20b1c1288eb282bf3e8c17b8c78828b036c362800d00de128c003853d028a4c7c29d8e991d66356c78f8dfa828b036c00386c5045212ac0a28d5b1bf63b7c024821f1d650516006833500dd036e006806f030a128c0038f0314663e8c93182f7057901be003806f12de08a4003806f01b609a4006815f050e47e447d80610d8a2a1c23584c705d60adc25582bf036605148ad4269895639b41348d5a828b0c9c551820d02f62a1c1ce8949128e15243c1843515d20f8c55b86550e06051443a880d0a3e236c48a8a6f0ed61d0c337853515d621fc357901f15ca18e4345428788d612acac28d4f04d316c41cd415f8d8a057c36282eb09562a1c15f83a50b6237740d4c6011ca1062eac281591da5057e6c38d1f092635ba06dc06f000e00340af818b030e14f40d18e5f243a0e2c06d8d5b1d6636d4338846b1df2419c4928823058e488206dc5d9249609a4a5493310e6a036a0c5c15f00de001c0c5846b1df2018481a8504831700342ec806f0d8a0e24114415f80de003411486c50956229c6da93611bf501be0038229001a3c0c0af83e71aa236ac833882300de062c3c18ea9035205ec7318d5119be0a1c35f8eff0c0a092c718815322390a1e0bd8e631aa2419c411901f19be3d9452485f502a638c4022908328660cbc1e781b3203a45020d4cea91d1e0afca2585f51641062e7318d511b563b5420b8159058228dc53e817511c638c408b8a2482bf17641f3816f113614f40d18e5f243a38c40c58dab1daa057c1608409165e2cfc2bc8b46831709a4a5483871f79001e00692d5050e062c114800d05de06a42d483a508d6131c02a85a9007e0f3c00382cb88d6282c6d44007895648c445a8f79201620741ce86c50a922fbc7f78005000e387c9508fbf10b6085c90486ff0ed60b2c91c935c898f) (ReplayFast.packedGroup 6 0x1d6400e410d835e029c00f81bd0a8635b4aba84090dd20432193c7610d82255a137c4ab0b4616020f2d4df1905057e0ab83f12b6503662a18880812712dca5580d9012611e40af81c3002a3564694895902d634ec69f81e51a8e1d9c193894b1aae08ac6aa82411a5e01047d780b5091e1244969814d08121ac4686862522c60d5a120c767040200e418e816308aa231480f88531016223c552821128a60ee4360824105a209ba193c9591a76108c6128d2f07163ebc17fc48f22a1079669f89591a7612dc00a8d59187e10dc96b82ad03ca00b46ab91b30a26096c17f415f896e00546ac8d29095a30fc69a846b1a9e057c1a183271a8d0d0e2358d4f096e00546ac84ad187e0ab469f8671120e356ca608d591aae04dc4a586bd17a5057e25b80151ab234fc3388d291a6a11ac6a784ad187e057c6a388ff120e0d0a0afc4b7002a356469f86710552010c6948d3508d6353c0bb9303091e57d40af8d5507360cb469788bd2c250cb62989428845705ac0d3854320c641dc7e881e500321024048859d09221ac4312810683cb05ac21b82ad012a0c244fb848f299903ce83b8fd1017a035c07983972bd505b620486b082bf124414186250c0a417c91a815f1fea1ac4234854d0f5613cca87832d0de5057e2a1801f004201943cd9077029a08cc20381e48127057c58d8893096e00546ac8d3f02da34ec9768d4f1b1234d43388083288e4e4c6a388e1055a12540498d5682bf057c6c4822b073306e458d422b845611ac26384b725da3a9c77983991636400c16e84ab272219c402e89071dea3be48458307036e3cf21ccc01525dd057e235816d02bd0b560308e2884574bb4ac2416d8552024c25b92ed0db5057e9768e8c81b325bc06c84b7295611e40af8d291a7600dc2358d4f187e12dc00a8d5923d2261c4118d5b203e53046ac8d3b1aae1af42fc8f651a7d057e235816c81b3036425b94ab02be25bc23c822b1a5212b416a8d3508d6353c6a38c3f096e00546ac832791fe1af43608326860353046ad42d588f2351c25b80151ab200344a1422b88f211ac6a780611a8e12dc00a82dd015a3564006889282bf25bc23580d9096e52ac115815f05aa16f41808d2f1a9e34a401a84ad27f230fc25b80151ab2261c1a1c6bd064f356ca608d5686030b540e18549032208ac0e1811d22510b5625b84791a6a34bc6a38d29006a00546ac8987001a253a0afc0d908d612dc0af84791a5e351c6a7906d00c2005416e8821015a35647bf92a51125057e235815f02db4bb46a7415f85ba12dc115846b2012206c454815f0956168c1cc925682bf4bb4ac291ab1de503660af84b7295603640b6846b1b52347c62d832f008a0a9c05a943302e641d4aed86a70c0a26ec30691fd11f2230a0b6c4b702da11e469f8d29095a00546ac8671274a241c35e82d481b312dca55815f060211ac6d48061065e011406c83cd02e60eb2180c4b72956057c0b6815b0b7a11ac23c8d4f00c20b740568193043b022c410884529f607520b6c2a702da08746c3416d82da0c9c7288ddd095a34d401784b7002a39ac338847b11ea0c047344327854e087621b956908d6152425b95f7008a500405a9433072641d4643862282db11ac0b68d352532353a0b6c02f096e087400a82dd1cd6022440e88b5068639b421c94eb050611ec734415f92de057c25b94ab02d90b566ad94f51aad05b616a816d096e41b440e88b5064e34a469f84ad002a4c141f28d590d7a355a193c4b7064e379400a83e508ad0c9e2de81172c3e104c836881f102a206c7a780350092249c03682c721650b5623584c7064e38bc03082d505ba02b46338e070366557421894ea864f15240e1854f08d60a9c25b8035002a0b741f38d4f05aa249412c81b908620c9c6aa898f27d50f9e836881d116a2084422881f102a00d42de846b1eba045c0c98925015a3bdc023834300da574477c416d88f234ba0afc96f02be0f5410e816d02c238e46eb8d2f1c3e19c4256802f08f623d471b8301858e26ea0b6c21d07aa05b4180421d83462c6a0b6c16d054e08741f28e391bae34bc33889bb095a00bca7643e5a0da206c7a78823101626ec16384791a5235641ecd1a324a108761ec906d10423dfc10e848120510876836881d116a206c01a83e508f2356410e86bd256e253a1f2c07f1e2608743388f1512d61c8441c85311e190f66af28d2e87ab12dc00a43a5865e0ad4a008173074632445c790fb07261e1c1f243a3865e0c7a1cdc3a32a3d0e26271817123cd0d763d9818e868b0ff420093f2861f150c73742f784c217e401c90ab10c246ba179d04b09120ce2177c55b0a321562175c03f022601ca143c80b193908b62358ef083ef3bb47fb907483e7016c3bf41879a16022a009c015002505f67cd90ff1f423e54934413d806e47a4832921281b71cb42fc8c288053441c069401381b600a4721817d050e1b340c3828702fa04f40148e97002636246fc40139c863c2436684ad08d625d477b88b71d6240cc0099308827b05f414386cd0052390c09e81878c52061a09ec17d050e00a409e81f3046a04f44d741f38d9a390c3d981ad00aa444481785dd03e6060c9908c6720fa457c60e81f718461d8477884ef1e0907de3d99553256247bc0a141f38f66086c3c98c22835b11ac6f7413d8d9a390c09e91ff026e)) (q (ReplayFast.packedGroup 6 0x3a3466b8ea7006e47a4338820111ea208c40e82c7101622d490485fb07163be441387a523c6124424b867d0c4e170c0a280bd29861fe45488fab036a0c3a05ec7310e6a159405e9533029d05162e58bd70f061deca6182c30c320512069c46b01263a3401b91e9183e208c77c880b20fe0b1c9f3404f8126013c8ff8407048207cc0694101894606c2069c10101a60e6c120804f035a12dc0498013046a11ac19283cb256a22d47bc91ff1bde3a9c83786712a7908d60499585046a3772203c1ad01a609046f3848301250f2e0498de3046a3a32192c0931bea08d477941ad835a0264069804f08d60f2c2d8809323fe0c9475f43cb8126034c25b8013009e47fcac241b18a7a38120d6c1010362013a069c04f0482034c049803b07ee4e140d640d38482013c080809300760fdc1e5840708d6334466a845501a5101e049803b07ee5614049803b05ca13441fb846b19ae09f21e5c09300760fdcac6432787960c22120c4b9009d088e2718c0883e712dc04982e5002656142358455045a07cc76982b302ee3922069cef1064e1252027c101009e281c25b809305ca004c15b846b01a6131c3f640d3896e024c172801308aa372c23d404f8202566c50380d308aa024c12082cb096e177c0498dcb127e4e14111813715a232e4ae9925d0542101c45d86bd0d8233a4676804f1db5101e29884bb116a22cc75b88331e9e449c9528001001215c423b845d1c42498476d42418126115401d805b25ae38ac10c809300764b5c0e1938500d211dc7868df71d2a3b6c7838eaf048210b471b4223895612b46fa4219a17e0aa411141f38b7a1b14203410183e6086423484b70126004c15b8493020211ac263942b0971120e11a86e08203024c2da810123fe120a25cc09323fe562a080c1010125124e049846b23fe3bc2241c46b064907ce04981f3007e12dc235848311da27fa241c4690432034c50985b508f507ce10c81f3140d11ee23b888883e7024c01d84b708d607cc4ff4343a422277a165c2a9217e0a0401d8d85044601ec64992610e7109ce08c827284330b2c1a180930432441c23d88bb23b9086604984b708f622ec10c447b812642fc154839d04450d0e165834308f6024c01d83f708d63a342419585128a124c24ac8bb1da5124e235839d0ece05740af88d51c5d120e04982e509a208aa23dc093059600ec1a183f708d208b21a1c2cb08d2284c1a1809308f611dc45d8eda88f716d41ce876708ee39a474a815d11aa057c71b4343812600ec96b8a13026e0d0c76d8e8b0b6a17e456885d30f263b7c3b08ae28687024c9c284771bee12b42da83430d821c8478a4343a5ba024c01d92d7201611ec8e0834288f73adc2da847989b656d21a1ce371c4e0d0c70d43a382e60e8a1f2d5d502f606e41f2943088d30b2c22ad2d501250b2e165809287b33d3c7c283d8889f378c9218de8888327c448e40a1859e0282137c821108a206c454815b033645fc8ac826e885310dc25c879108521df4227443f8d16071e25688eb203e209445b920d0116071c25d4429887e10dc25c85d30851057e26d831d0232057a21fc4430f4a174c4c8442d824a267a1eac413085a10fc4c542afa5e20abc47a43cb8862546a157c00521b10636395852c812711e44e3847907aa024c1578d29095a06344dc8d1e831b11e40c68d550b5211020c6c45508d2128c23c82af1a5230f461f83d50d02024c0c686c71a7e0f2c6ad446988f234d41578d2901260f5469f85c3273d115e69d931f1a8d115623c8d530b6a110623c83d501260abc694939f1a7d10ee26989c4884b40b423744079a2e057444644058d020b9425b8ef306ba2fc477c4401808e58321eac47907aa35621feca4b0a2e28821fcc2e51f320a5c53743cd8c4a429c6ae84fc879717049cf430182f214f47094127814e005c09342a58a7a05d4437426b89e618946f040d1808205c48c2808f091e03420c2c4a3030a34ac30385cd0a6e41843a6818d0891091684883ab23c652fc4894145a67a2e7a049c0930289063625185750cfa061430385cd1a5611bc3a684f30755024eafa8479031a024c6a984b7295612dc11d846b079a353a11dc4a31f5e08ea0c6c479138e0abc23c95e708f2347c69484ad096e52ac0498d53002a356461f83cb1a6a06346978087103a22d42fd8300831b11e425b94ab0126354c1e58d35002a356469f86711a5212b40c68d55033648344058245000a0a92122c4b7002a356461f896d0601063623c84b72956024c6a983cb1a6a00546ac8d3f0c4a18c4694845b187e170c1fc8d3b0c0a0a0c12286c11ab60eac8f185cb031a42440858424848b12b425d8ae514de1f7c12286211f8209aa1fcc4b7002a356433884ad006e17b460f82c723c6356a1e5c4b7002a356469f86710c4a34a42568c3f079634bc01a88f5058e417c35984970cfa0fe46aa896d1ab605bc2ec853b08de02f44b043f9896e00546ac85cd1332307c6ad43cb896e00546ac8c3f07e20f2c69d43f19a7e19c48f482011046202c152c2a507cf0e2c8a943e58716465a1e6c179214e40d45f294c1003e45a4a388b108247419c08b81228773172c7d5856e8127024c0a243ad880a0072086d3b702190e9e7fb84fd0a8a05221cdc4b70d82063a193c15d064e013a1abc68506590d0e3b38e7c835f04741d3401d9ac2) (q (ReplayFast.packedGroup 6 0xe860ae83a08907020c404439582d20e5223fc85f1ec23b0a027c5db009d004626d811b002111ee2a3899688ef2a940b188e111ca3e1470095ec80231d9c0b1855b117a230441c8e010022033a235d52b29862fd2234c4731d4d036e3b080db0bf24d7c61544679c6e115662b8f0c888711f4783443f8a62238447388a91efe15fc2838b84885b064c4c9441588fa36c2208c0130459101e034840e880b3c9402d83d993b227fa1eacfd5272a03b21e5c4731d190ee6009813c867f127400a430382f209bc18184a3067e1c4c38c9440832f047408c8196873715341b14385986a2e9c76f43358baa1e22192c6732106454c10292ea85eb11cc77842d1ab5a3982167cd1f04db11cc6d4400d801a09b215bc00d13910a2600689e484fb003430f426f801a3b5212cc00d0da109360068f32848b003423f4241801a3ca211ac00d1e5508b60068d50844b003466c4217801a3372107c00d1ddd07ee0068f0283e7003477f41c7801a37c20d8c00d1c6106b60068cda8353003466f4197801a34c20c5c00d1a8506060068e8e82df11f469a414b9b6211f468f413d801a398a09ac00d1b550356783847d1aa5034e0068efa818b34d405ec47d1cd1026e0068ea8812700347218d5080df0444808404f888646e4a69859a801b12dc00a800c805b05cc4da402980764b5a006c00d018a024a006c0930052013c006802d0136034c8ff8093051201bc01f846b098e015425b82e500260adc3628197017a38bc06a881d116a4ad477981bf00f2248c89640d5812600fc23580d4817b11ac3628035010e101441188212066211405e40d3809e00a4006802d0136024c02a846b098e01bcacd80d3096e0b9400982b70d8a04d440e88b5256a11dc71b8f0d24ea2abc49181bf299104d60278029001a00b4049805508d6131c04d806f2b3612dc1728013056e021464792f10116054409a813d286619cc0908129040a456c12c413d896e024c00982b7007e3b5c1608e9b210636940fb8e06826b034c19a40d5991e4bc476983cf0459026e049809b23fe026c014800d005a01bc06a804f005211ac263809300aa12dc1728013056e1b142e184771d2a38dc8f48c01027a00f441184ab0eba40cc78681bf24ea2abc27c8363025201e412d838506fa3e4417a82c7083e249478a858b10010356027800d005200b4069c06f0d8a021c40e88b5256a021c4108845104640cc0a9809300aa170c06a93a308ee275c0c992191e0e4244786409b809e00a4006802d00de11ac36284b71d1a47a42e188231042300481988450956026c77980bd259238ba05ec5c30126015423581530232035487289d7045a064c6d1406f812612dc17280130cea5612016c46b005a37ba014c00d012611ac014802d270a01ba016c9af012500a6049824d1bdd0036027800d095a1b1401493a5005a170c256860124622fbc45980011e9e027c0c990831d5500b6027800d0052170c027800d05ca12b404c84b703022fba014c09305ca12dc00984ad03510036049800d017a00a400680bd1ec2024a006c093001a01bc05e400d817a04d406980bd009e0034016814b23d2206c7a788231016024c02d84771e1a1194893826f1fee002c783853d02f63abc4b8814c82973a4c74a85b10d7a052a016c02d23d2208442281c3013211dc7868edb033609bc0ac922f1e0e52e471b402d895a3a2c7498e9502b2066c2d886bd187612ea006c04f0126134405e80d3026e024c02d8567001a27f401b8c1f08ee3c3478a835b1e4a2cb4783400d8126016c0168037183e11dc6778f0d1db63c542d4800d1e0e11940b785d91e4a12a403183a71e5e083a0a2c7a711f900b60498ca91d163a4c74a800d0b521af47488c4d02de14f4016958125a604948b690ec81a702f40698135a3fe024a069c04f017a024c26880d3026a00dc4fe41358126016c06f84ad0112307c411921908ee202c21c87a508ca119c5578e951d5e13cc27c862b0ce208042f692090ee20b1c1c58a910ffa04d481686f308221ccc1b140d3809e02f4049805b01be13442568085058627f401b91e9183e208c90c847708ca2abc3d2880b1d5e13e433882010bda48247d582c70716401c0dd8410817b1b8405e809309a2051402780d3095a11ac7799585033648344058ea7035a0b1c0498281096e062c153879d1df2179436081fa835b085c1ec881a831756142d8819b08d6024c8ee818b191e206c4108f4f108a449c0ea8047022244ba069c0d32b35051604980bd09a2013cacd80d32b0a11ac753867101260a040a286c1183e10fc0e38fbf006a17d43b194d51c5d0516027846b2b363a9c06995850b8619c466a8cd119ae18c42b98093050200fc25680691df21e940a28ef125e2056c411881b1042407c7a783d9108a3dfc97482c7059e0b441ea88d70f3a352c8ee87672b661a3c29085f503ba19a420a82250fde220c5cb89210f4105162358ea70ce2335c25690910756064c085920d203e05143ae868f0bea198c33481bb11ed051684883ab0216172c3d287f70772189c12240d388d6335c049803f04f902f62358ebf2b3602f4027846b012612b47468ef31d4e00dc8f4896d0ce2080447a88231036208477c82c71016211483f92092b0a0e2c0cd832d1de2454c7178153274502f6049959b09a2013c23580d32b0a024c14784ad010a) (ReplayFast.packedGroup 6 0x1a0c343881b065a293415083c907e908be0ad808503324bc440d88211efe0b0c2a4813716422a0c5438a850f260d5c2e782a083330a3c332878f228506561178ec2828300340a08d4120ce11cc23e881b1d7e3b1c7a78625214e13049cd8491098a53a47624141801a06540cc81411aa630fc117c49b0a7a0a94125867d0931050604c81410886126c1528e7108150506017804501320a0c0a082890111050605a8625214e0504a8c866719c2091a0ccc00d032a011405a85b902b6066461e8c3f1a7e19c4978882310362084447832d108a3dfc6aa822f032606ec0da81d5043e04446a7943320ea351c1b195b3065610ea117c543016a547c27b8d470b9e0e846ad419982b616e42a480b5009204740178473239a14748b2881f104211f440a884500da075412d819303322f941358f0d005a3b6c27b841b0b9e3c520cccef30a86547c27b8ed30b9e106c77c4195801a08bc0ca81991aa60fc469d419981320d9c23e81411e0d0656117800d0b72056c09b81951aae34ec4a591e92a5e32ec40d88211a8e1d847bf81731ab62dac5b1835709c906560ad85b9016a012408e802f239a4594411881f104211f4786888f102a21146748e9519da150c03681d504c609740c98199032a203ca8f88ef1db60bcc1d08258845f003413e822f06ce354c69d8d4f21061b8c8f44367a0ce0a26024881b1e9e449c2398ef31ce23bc2117c631016a15240ad82891a76353c01b91e90962014410f8823103620841178193111e3d3c4228d5520ee4fcc7ac854302e60e2c1638d470ece0e841db8d5b0826173c3d288d71a950a260ad85b9009204740178473239a14748b28cd11d1a335440f88211de62054422854300da07541b6825d032606640ca880f2a3e23bc76982f30836096213ec0990c4a40d40a0804704fa354c7488eab20ce080440d90db1e9e0b1c893905f0d6e4abc782427da14e13b45f280b50b72056ca7392f11046207c410880b111e2054422826b187a34ec6aa8d3f2982150c10092091ab60e2c1d083f51a8d09ae81a8047002e429c312811d005e01b40ea825b2c46199c123d4c1044347eca2d91c2828339c4a5c400d801a0622050c153006a04642dc84db20da48cc123881b103e20842408f4f1c0221147bf92e908ba07540ee855d00120284110400d828209aca55800d041a03d40d8827301a6054c0438821108a527c114881b1e9e0464140827d041e461c7ac8193058e42440fd85c503ba104c20d94eb04dd09f60438821108a208c80f809b0ce2054c08c8281035247fc13e819303aa074c2cf85c5082607ec1d587a509e61ff43ae876f26161dec34786f3092217d45f1427d813619c484881fb01ee3bac2af85f52a0209ba139c15b0b72046404384db048e20844228f7f03ba075423c91750aba0d9c32a8199112900360a081b102a6021c4108845293e08a440f8e011046202c4298181001a09ac2a1827d01a60a2409b81f30bf209cc137817b14890a268ff820f08a6014410f81931312026a13ec153010e20844228f7f103e3804411880b023216e426d815f08ba07740ea91750aba000c007809b06ce06642108609241105060c4826b04fa050407a809b050207cc0d4803d295602d4016826f02b2022c411880b0512034c0ba91530a7a515c8b6838b1c8a48240ff87e08513026c0ac86710b72412c322952e828309f4135803d030247a4411881b10163d3c0a080d3007a454c841838b0326461c107805b0fc207fc904809a828307cc2fc80f50a9216e40ad8cbb2a5e1d743b0826f03f610e40a080b502e64cfc074933101e109f60c4826b23fe083c04d8453096202d413e80d302ea420c8bb89b684fb026c05a867100a212c42dc815b05120abc278821f1046206c41082290326407c447889d108a150ca8f93f304de102455283a12a5e167413e9078873711741c4c0af0a9216e40c881d5078e4f12135c389081e52ac07a822d050600bc0d486050112206c4b98f4f0c4a429c9cd86670cc608a4384826b09e63c6a1c4c40f295603d40428189035208b40c08049023a11cc833820f1046206c40f862510163d3c40a809b28a64e6cb068aaf058e08a412d878f07360c1c1c0866685330a648c0431f816a05c41c49457063e18d41b18e45040a1cba000c4db02ae046489a8001023244da29ac1191fbe3142296cead1db220c4779452b833651b217cc15b082e061c9788823104240cc42282f88a5334bc6aa852782a6021c0cd89eb1041147608e85b92c3d146e8b28f0c8a07034c09785028a3317142dc82348a270214abe81930c7a4cec051451182ca1d9caef808c8a1b01a41684507986235e42a780028a0b4c8c2718a2a8a07138cad881b089f7173c6da44f78a8624249f941ab8b9e06aa27ad4031dbd13c6229808111590b7e26d876717760b7c5d944eb88f2410c55244e989b6499a272c5cf1aa9137e86590a489af11cc71744cf9a8211cc75f44cd9aae11c46a744c783060ab490341e58ea21e34388870f03c912ee77984711e1912e62fc803304ca512225bc47d1d5d0866314821900250ba61f782e887f301a41fc410d85aa0432256cb9d166d0ea600a835c835f06bc1d4417d807e05f21eac4af23290cfe7cd83d4800f0b940034231867e08c2103c34b040d12ae19f913889530cfc38b4495867e1c52249cf550029))))) (q (q (q (ReplayFast.packedGroup 6 0x34016814101a500b6006802d0143062478e8db2805b00b4268800d013202840cc81af0452066c06881dd8bbe16e40d884e30232136c58e82f116fd06be0d79261007602d42a1918502e2473c8a8849122da06d420485911a1a3e74afc8fcc835f06c427181af059607cc26d85b9030204dc0af85f904de0ab45da41af8b720a3c45d826f02be060415482df217d0666006802d09a2028409a4195a266461a050cf1d18b6028401e817d2b2a3d8482a918100b6406c0c68f2105165474090950f205611843d382fc814316e42a78c31032a0284aca8daf2302066c25990cf09da22f4454858e832b30c42a791ff1b5206548b38dae832b0a3c7c6807b1ede35e408c8c3109c6153c26294db2a3a36d43b09175118a230480f8e010a0e0c640ca803f0472365c2fa949c832b35e42dc8d8f02be3684ab881b50b1a18f4235418d9b1e04dc6d880db1b6905f612c8198814330c4271854f01420a040be85cf0f6a06445ac417d9b6236d40be86bb274102866d88137248a304460486bb09f500b6006802d0142090478e8dce814300b40c4802d0142581c09781af0a090286016800d1b6500b6006802d0142050678e8dac814300b478e80a081b71aec06d40a1805a003462c8d1f014236bcb13847309da36a4853814a8143028462d82cf0296429c81a8625298213e400f8017098212447fa8f3d0442199a050cd1f023a04bc2718c311455021e2a187a50b9e46d2016c00d026a08b408e850301a64984137815d0ece2352006c02d001a3b22023c75300dd003600693ad008d01be29e819f2321011e016800d008e01bc2688f091e264b8c7898cf51ec246042608137098a13b424894e71e1e13e42c485cf0d6a4cb416d88fd172901be023802d25b23562023c02d001a011c2688cf31e12056c037820d04b23ac40508e3880df47fc77b805109620a3c7c694db010a3a5c0cc8037076655f2023c02d044e00b431290a7206a33d47848d5909da007c02385b902b6473408e802f103e208440a88ab108a01b4135825b26460634333402d801a00b40a0806f03ba4eb47618e331ec2021c2938ef110363c147a78543032a4aa20eec00d275a00b40a0958100de3b0c3fa8e33011a149c40d8f051e9e150c13e8195a3fe0a3c7c6807b1de212c4289406f805a050404285490b72056c0ca820d04e6388c1408f611c3e38bc33884b109e2087c97882af1c6a064c41082c70a862114183957d0826007c03781dc832b056c2dc8549001a00b4ac091cb10420b5c4228f7f032a388c97c8ec5023215748ba81dd0eba3b2c20987a50b9e1ff20cac02d001a0504ac091cb1042211440f8e0105ae1524271815b0b7202140ca81192466136c2978a3f073629fa0cace1b1c6a150c0ca81371c6e17e45688adf0b9e1aec71d4195810a47fc1478e2f1f1a09a4abe4141805a00340a0820d032a34bc2948273045d06560ca832b02a6021c293847d065a126c29e84990cd60a247388f0c8513390424d8049023a00bc40f881500da096c41088451046407c25e82891ce2167c8478f1103ba17d48d687d10d1d0cb6024811d005e06541958087103e2054036825b10422114411901f08e611f40a98ec319c2338c7838ef12982423c7558f0b0bea19c42e291ad12ee1a3a195c02f009238cc044881b1ce23d3c8938e34832b083413991cd08e6388c6458c89104638bc23e901f1c6e387c14194c10ce2423c71d85f50ec21a3a0a0c02d001a06540a08529045f39c46a941418282149c195847d1e1a39c478341419c360504117432b823a0124ac080871046207c4058815051201b431290a704b6357433186670e121864376867d09fa417473882c71d22514c755422f9c6639c471a4195ab0204bc2a484e3045e388c0ca8d2e845f04641174195ab02472c4108845103e20542a484e302b616e4024811d08e601b40ea847d04b6588c1178c8b032a38da117d1cb1042211440f8e0102b616e404284db246611745818af70a5e0e220cace2f211e53042fa867b1c7505068f48f512735027e7f0808a805b00340a0822f005a33140ca802d198a00f426880b50b72056c1318ebd06724bc4240852f0a62208c40d88211d8a223c7a7884507423b2c2e787a52176166408581930376075404f81130222121a131c54928020e8c269852f13a900b626882811ec209640168263048e4bca131c0b50b724bc4411881b1042223c7a7884505ae098c2fa84bb065613dc56a8a690326191c8c38ef484c74bc416b815b0b7254bc1318ed31db209a427b432b8a86173c0be8b951db60e8478a4263a5e2206c454815b0b721524a978cbb1da6086c29584f484b30a047ab93c70982016402b81290922549a117c00d028213441178e8923d2208c40582591d86126c8a9853d09320e2c750866b26210966744803d016a16e40ad8259026e3b1c2fc952f1d7a05cc90889df094909660ad85b923d220847bf8845103622a47a78823111e32fc66180b50c6247fc75f852b230e3b140c985432a3e3af419c82f32a5e0e84ad9853304b217dc1da88f0845f00f405a808501320664117826302e609f424d9153210614f47388393279a070424c911319620d8471f427d826e3a447838cb91d562b7c329901284c704dc04282c3150a32e4123c49b054908be0428199026e16e40ad822f02e628dc5248a4525e2) (ReplayFast.packedGroup 6 0x6d42a1916d22a202d401e82e5012220ec2488073018214642f390611bb629a406788571a21033e01e9211077a1d0407140c18a861e944138d0d00c501ce0b8803d0122124441d916d016a414c18f914306860af2026c01b0002008c006809905ca0134253875300e605cc13782c1082e0f6453e83452c6a11149f9834b05223ffc88c4073894e0b942a180b5007a467483b916d10de06d490883a3057e0f6407c87411bb64462026c4a705ca034c2dc8073018205cc2f3826f0f26112c27b813b00990306253875305ca01cc0b9826f0582105c5418a7d068a1fccb1a844506ea040a039c05b01be58242a180b520ee45b443781b524220e8c1b182bf1dda162c54140478132034200dc0230bbe000405a800d05ca0264023851900e647fc00d841f156a112c5a7817324222ca43df844c80e7030400386c30d920932023c00d0f66001a011c02312e60004841819302ea02648ce8073001a008c02381fb24f6107c361886b0135011e29b85cb20c2011c827840e80e7000404c802321062c8c084810b08ca25ca011c0730046003404c8001007a05d405a9083233a06d40c480e50b3e171406780eb01d211247298524819f420c0ba853722da02d4067801a81cb454c84180b502ea00f417280e501d603a422490ff04860d0400d8101986a09c460140e5a10605d429b916d016a0b9409480cf089a07ec20f86c3156d033e0948537007a172c22483ab20c249242b580f127da39143bd872f040a3f12039c0230002016c06f803d019e01cc29b8175016a420c8b680e90c9e06d45e240e3952a0b9c55a40cf8252048402d80df0a6e00f40ba80b5210645b4339960906c6093c3168eed04121acc27984248047000404c803d210648a4591400180023c740114087899613245d695210ad9000604380230002003471c8d791ce2138c2a78e330b72333c71d85cf0f4a038c71780cf025e28bc69740cf897a47fc2bd8e3703261afc04f85211585021e000800d1c7235e471a84b31361008e00081b080330b5c9784001810e3c740438023000200640068f090b72046426d815709c636cc01a923320da120440d881f10423d3c7008845019e314448d80091e2e4afc07240878312008e0118f1d0032138c0118001023200342a78087025e28ac61884db1fde2084422927f2a3a3c2a043c0190a9e008c000800d02020774043823881cb150c2e787a516b21664607813b26d62faa043c5b9023223240728da91b6a021c0ca41dd801a006400080230a9e040427191ff03ba08e62dc81191b2e333c919809f1d66064c2e787a528f5077626d85b9119203946da8db10b9e1afc6054101823236b401a8fef1046206c41090331e9e211493f8f0b0202065e77893791d5504063d285cf23fe12f47838b6d09221afc0c9882710ba0b1c3ae90650145039691984810c01008e000801902320034172809909c6034c2dc815709b60704137802302ee026c57b82cd2ab22d247ff936f1fa1008e069813524661204300809a800300640118f0900023c3a052d0e11d75008e00c80231e3a026411480d303360772011c01900460032031cfff26de053a011c0231e0a36bc2dc923309020a72011c0010a4e36b200cc0630032029473880991ab23c3c23991651dee054423e80231e2502960318019020204bc738800d093602640bc853d093219ac0cb8023014a11a469f40a5859a08e40aa8241014a3bcc76c80e504d10296024819b096611cc0528ed3040209a698f83ca8483353c6a380e5263e34ea11cc119047245942398ef284733554a518d4e832f126c29e849902f2065c25b8d3e832f19ac08c82cd032e055411c8d571e1a3b6c024819b09664c7c05282011d2908e617b847d08ad065e57d86bf0a36355a080c0191ce2018c00682e5013204bc08c8a25058205ec51081531a3e09b4011814a803306240808063001a08b404d81791bfe0c0400c8193238e0e2c8cd410184720904006406382023c74080849b1b32018c78785271b6504060c48063a5aa0404738810100c63904006826900a204640cb826b1b5d065e0cd912713c220b46da88452791018e720800d01320b948ff902300c605ec160885708962ea2080c00d04e6128c080857504f2065c1ec4279a3fe41540f9809b0d562cac1668a9682030034139803b001a0b941d485e5020109ce120823884d74de475642699b52149c7794197a3fe065c107809b03f60b3413c4241823204d40a98fef1042211493f81fb0b960eac84887a50326074c209841704de1e0c3fd8613285908e611485270269070620b88be832f172c22491d8820305e498e810123b21c4480c8bad09cd018e8c080631fee45bc1d340c38b924182011c3cd214e018c2509523074d00360068f1d004603d2037c49b0a7a05d405a908322a645b42b681c1072e4f341b0819f00de03b4a1f85d5068100b61538326804700b40068fa3005a003496a8239005a003409781b1045a062404d80490062065c2518179159a06041818201073a0fb4156801915e6255458891c703260e2c24192090186202c57f882f067a0f141dd809d16162c34580847d004508e678e800d805a00349d68134845f102c12342218b92126c02341af8bf254220ccd18117ca130480d84c509f21624248828b2a1e1ad20a0c49129d100b601680f51e3a00b40068d9c805b)) (q (ReplayFast.packedGroup 6 0x401680a505ca383c062817d098a0a3c07c859f00f6361c7288e4f1c22560c288906d18ae396c4118e671016006c99d9452818b0084000802d014a04dc6c38e691c9e0314a8e8e6718ae384401e959705324152062ce6901b639b2016c00101663992010c001014a00b40108e6b0cee127486280c4804300b405980010d02036473282d1050608341728e0f08b6189481a866708c6007c00b802117ca53048fd945b2a5243fc1c0823301de0a9c07c819119fe1e4c5a58b5116ba2d6c5988b610caa237c9aa40d9805a0362080c7610d761a22016c0a5000200b47aa8e6a805b0a04052803f00d2083400082e51c1e02cc3408e65020218c40be8f6f1eda4f1ca8c84e301f2015c39c952b005a55ac1bc819119fe2d445a58b5d16622d7c37e87d706e504060008f612b3103e626d8e1081c71aec2a840d9800239a4000816e81a314f424c40c381863952047c08f048d030e7288e6b26f23982059d3ad014b000409e404da3023fdc02689d109f9028e00a849d0cee460482a84bd0c5617843c096150d3e0f5c15a9567258656a430b406f807a005424e86772302415425e833b0c561784199832f0f02185c34f40678e1e17ac30b406389663d3c45480a30b060b1c3cc91988003124c000404782b6027a00dc63d2ad602e4287401989360cd2006c15d0b72046426d81c080030034000801b00c60064023824705ca112c2e787a50a860d1485d8ee5088a0dd41c087f70eaa0b945a989c5058a02ca023c0010036018c00c8047093e0362023c00d00c6006c00c951d10ae0b942eb40198032011c0004019801a018c0338ed9082e006400d8001048e3c1428e8dae80cf0064006811d00c616b40cd939b105220b440e884503b6105c8338da08033030c03380630036000400682e5058a01bc6aa82e50132066c5288485048e29f420b8d1d00323532037c00d00c6038c76e806f01a23754791815901490346031801b000203441238f0880df018c03780e3801a0b9403182c50202038c76c84171b5e056404588231042223c4228f050b721d9c07c8339259a0edc29781932bb9038e2d6819b020600640718ed6820736b41988da08203018c00d82470001038e0ac808b1fbe27d2033c06701873c7400d406780ce030c6ac40d1839600646df40c38186018c76e800d01a23c240ae80e31b7e006479140e3839602946ea40d18036000404c822e8187018c037cedd001a46049a980c31e1216e43c58f0e80cf000404c80d100c60034071806700de4bc416b8d5480df349c1988d1c80cf00340718001008a006c08080991a7e019c0378d2526f2357a080c00d01c6000402280631a7e0b9404c82cd058229dc0fb8fff05c6294493783ff144a072453e40e380c60034071810102064bc416b8eac8207366c1988d9482030264081815102021a549a99181021236b410f8cfc8213040418a800101320dc2081c099233a040607180c31d55038e000804500c6003416680e30b72040476c81f50d7e040c2968dae8207016c8ff82f91ba50406166819b096614c40519097105103e617284170ece057459d8b4516d22cfa071c063001a006c00082471b5a18042598f048187006c000809900dd008e024802280c7018c000801b0123127c68d4063801a024400080e300c6056c2dc82e5016a05cc83b8a370326087415f40638122038c0ad80c300c635648b28f0e80c7038c048800d02b6022c16b82e50132030c00d800102e6292435f8f0d00c603ae77984731aa9038e00680c30036000417280990296018c16740cf9a3e36bc1828d9681870244067815b0186000401e85b9001a0b9404c80b502e6467490880e301d6150c83b916d032606d407c8ddb212a044404f40eb801a024406180cf02b6022c16b8ef304d63c3a071c17302b6152417280e30a860e8c072c2bf146d038e05a8173242200f41728263026e277c0718ef703963c3a071c15b01160b5c7868e930542098459940cf800200f40488549001a0b9404c80b502e6467490880e3019e150c83b83a322da06d407c8ddb0e820d8c1748627288a19f407240cf8186033c04840e381865652067cdaf039636a2061c0910a92000404c80c1955e2f948c080b502e64674908804d01820d8c0dd90768123006c000800d0186024406740d58c4a130485381410989033e172809901aa018c78481971b59018e05a84c1155e536c248806320b9030e06180911e11030e0488001001a0b9404c80b502e6467490880c30a8641dc1d1916d036a033c07180f91c8a0d8c6ed86730c4e511410480e584aa198a071c1972b29033e82a87270429030e6d68f05096612d2060c03d20aa4604393862d25ca13f41b1854522d9024600d80010132023e29e960500de030c110402384be3d4cb06401b801a0b9404c801b0046000405a808f04de105c04880d1230a124406085191a250246006841701a604d428e822c811f000405a80910c6200341728099004602fc1ce8173019e010406891cf230a023c1fa849107920f0c1de80c116a603a428c85e711162a84080836b15ad033e04c800102e6467405a8091001a0b9401180d30b7204d40ad8a430bbe150c83b83f501f245b40da8a3705ca0ef415f823d14a9024600d840e80e7296c52782ed14a5013601e8121100a444ca08401b8002008c0068099003601340b8919d239e) (q (ReplayFast.packedGroup 6 0x8b40b580131fc6589401d805b091e124406f8e2b25a6543c04985dd27820d8c3168eed0ac21ae443e84a0812741cc0a286b480df006c049800080c7058426d940e80b314c419c40578026062a028d1c92411006e000801b1a0e01bc031805900a2015c0628f0e80af089c06084730145014602c801b00de0004a6384c110be124418584c50d6a167c0288f0f1d8a3c1478886c30ec20bcc5438ae91db21d2c3c683eb05760f7492f816723ea2b2a028c01b00021304248830b0d6a1e64359861d098a167c42f80630966015c77b8f0900a213bc298809c80af12cc00080570036531c260849106161ad443e87990d661874262859f10be01a402c863100c601bc05b805109de117c45088cd0afe14c40cb8ec2816f12cc75f8ef1048a3be430086c311461d8421f82f30d1a2ab454b88850cde0e3a02cc01b00ae018c037800105ca217c1ef807d298e130426294db0922167c91a80eb044e12cc02c84731aa6356c3b080a51a7e14c422985712312232c45e82ef07aa05448b040a598ae34ba02cc4b300020b941ef8d4f1de23be401785310ec2043c94b8ed302a210dc05d92d30bfa3e2202bc063265e02dc031806f0036495425d80a30002217c97980010a62168402b847118ae0ce471b8edb024a3c94026817f13a5015e2d0853100020294092803d1e4a0ce403d8bf700b23b4c0f8805705290316762826b1de5030625983bf1d7d02de031806f0036000492a84cd10be4bcc2608491246a0b941ef80b7024a32ac03d842b13ee0ae41408a2d058502de05b847108cd02de77980a598ae38ba031c06f0036018c016800080c7000403180a51e1e3c4c78485310b4211f49198d591e5a38e2052c063014a02dc051804908fa3c3478380c11d8d02de8c08ff700021304a6394db09220c2c35a887d016d0296000885f298e1314a6d80c5014a35647898f091e2e3cb402d8f35265a1cb42719323026e30543228c12818b000423e8f0d1e0e3c5462b8e37016a05a40a4954f067e07a409640a58002536ca63885f05ca2f9455780c5019e355c6ad80a501b204dc06d8d3a81b30b941ef8394819f000426284c109220b941ef94c717ca460482a830b1fee18ac35a887d1f2647d4a6540c59aa63c1c23f8f0b265a04dc65c872d1f3d030e787813f1e11030684c8eae8147028c6a040b3a7a63e041b740a591a2029439686bb08fa138c6a98d2f0ec2136c60b935f1829029623e8d5a814735541558d3e80df006c000806f1a0e36a4258809917a200046d784ef059e531c260885f1b6a12441858dad0b6e1acc35a85310c3a1e6404ed5c508bd01be04e8d9d1b66006c00080a51b5a01bc2e880a30c4a12f4248904f0d6236d43d586c30b6e1d84611878d0e0e1c3c32f40a38ba236b40a58db11e5a54742718c311b6a4cb4863406f814a02746ce801b000236bc05980a323fe01ba051cdb31b5a16840a59245026e3cb46bc8c3101461a442ed8db481672abc6d980a51b5a02746ce80cf1b5e168462d8c5900023cb48ff9181007e35e46d88ff721261afc7a68d9709d6411c6d040a580c6006a04ec09d059e000400d802d013a052a051c0bf09b6088a04ec0010036217c6d68c5900fa56546d98f61298e0632037c065079a1b748544065955e18948478f6b0cbd018e42f8000809b0494022817f023e0cbc4d98c5301da451400f8c870e220bac2139455145900b606a84c1298e1244a78401b803604d40168189009a03d202bc17f241d0136017808910363d3c4119033203e0124034800101364de4166820f220602741148193081e189463b81fb0d863d9498485f504b6198a016c01b026a06a40c4800105ca0f7c0178069013619c40448823203e202c016840f12e640d47af94c10c4a07ec02681810402514c90482c70716417424b954e809b005c14186630cce17d487f868f04661d8c153826e805b00bc044881f102a208c80f86710352000417283df009201a40d8811b00da103c4b9825b214e1894a6086670cc607ec32c85f50e1246b4347873b0fa210f4514401b8002104409a822d0002006c0d48125007a0b941ef802d03e60a3c6c88e47003e39dc02c8057212a0c240268903058501360d48dfc805b18c4202401b803607cc00082e507be01f200dc0010362006c0c0809b031217e431880010ce20804385826f005a034c62b80e3045210a40fd402d800206242fc82010e1609bc338863106b607ec07b8f48803706a417283df007e40841408e468003000478e80a48003029405980010132006c6c38e65005a39a40108e551ca23984061855721c200dc0b28e4f0462396a016c00102de00046c380b31cca006c72a8e51192e326c016804d1cc2155c87080370a9e059472783a51cb50136052849d0c620b348c084bd009a1614255404d814a127425e859f230213b402d8677016600047328c99192a399c2f084b30a62315c3d98e1100ca022c915804d1046206c41084d909aa028c40588a900c63dfc3398e5b0afe06742ac81ff0ebe0e348c540659cca05440b2806f1cb500b60008d87003639540598e651ca2026473580c30ce21afc30091811e92412c2598e4f1cb6399c01f84f900b6030481340218c4a40d426080650561006e00d8021000202946c38e511a6a393c833820121b60b1c23e8e6905a2417c260401b814a3d540008e6b0042) (ReplayFast.packedGroup 6 0x207c41088151c02211475c8003015e0024058831b00da097405180d302f62c448e381930716074c0ca829e814702fc2a484e28037044c09e400b800a134c09e810304de002c07a9385045a006c069815d01460c7408b80031c02230406290cf0451028e09e826f0036034c00580f50362033409a80a30d52026c0c48201021248244318f7f254a0314114410987160422066c13d0036034c081800b01ea4e14116800509a60bec11482dd0199006e081800b01ea4e14116826f000a134c09e801b026a4a8c411880b024606c404d8201023f0f9c011d2090091006e081800b01ea4e14116820d027a3e8c0d88117025e0c0a005c00b0362008c00d8fa301a5006e011800b0362040c9cb8015027a09bc2a4841705ca06241d4801a8047002c0d8826f000a134c09e8103026a00dc0ac808d104620844478f7f023e034c86782292b7e0e2c0118048823f09bc09a8159006e023441088450206420ca5681931bda08a2005c13d000a134c08c826f001608b418e8155000638044218103082e43bc0e9400b863a055401c825f022e047c0018211106e002c40b806c823f045c4288853106e2064ac880092c19044e91180d302ae0ab40bb8a36818b040c16a80c481ef4e5c08140e58d020202070c2a30ce20122029c117013619c47008815020603d416e8217044a0e2c204920905461ad4005800f0406124403683db003a0da41f480e10316014c10740d7820606a40d680f6819b040caea806124ad0016002822d020611ccafb8905081d00160818015023e04d49c280f50312004c09e813f0116207c70080cd01a6001466781fb00aa026c0458823101645e416395d5075100160819385002604f402a8005001e07fc22e86730361033608f8103002a04d49c280f5002604f409f808b104221140d481ad00aa03940d8811924fe07ec0cb82c70206005409a80350312022c40f8e011046202c0d481ad013619c48558f870546060400781ff0716033418c803f00aa319c9c2802b0f0a456c08980d7058205ec3c1843507c5065e05695d5032648bc11440018002113a0cac00125b5063e00088b8831b000492e418b80020b4a0c2c00118e5060e0008c7082eb00046374171800237920b7c0011bc505b60008d6e82cf00046eb414d800237a20a5c0011bf505260008d28828b00046fb4141800231b2072c055270a00f405a81752bf2201419280e4827f047c081813503524e14009813d035a01540a8815b02a6056406981b104de00f433982c9196a51445358864825b040c9c283b8823f047c0819385002a41bc04d82c7031203d40c094531f0a2384096826f057a434c25180d3154a1f74040412d823e040c00a81810312026c090d06f058e514c7c288e10242034c251894c824300540818189013619c49c280f5213607ec3ee83a8823f0d3408dc1030236453c069411b82064e1407a8013027a09bc7d48189013619c43ee81158452020482241118f4a0d72087c10f160a2f0c2918bb0821f043c58185171771043e28585091615042617f9184820700040e340c1a39a208442280c0820301fc04684af09de1684298881b104222a49c98f7f07aa15fc336866f214a4ecc2ac83fb088247da02cc5a700b103de70682dd23c64bb484580ab104e17bc1839157051a18ba079c0011bb903ae0008df481c700046f740df800237e206dc0011bcd03660008df281ab1784262404b80d206c407a81170095033e0b28a80818b495c9c295c91a9d03062dc8ee681770f1c6b640b7826a16e40ad822d023a4734410884508e60754a49820e809708b40c0820f04be012cb0640a3808204d204cc41f082e1da2047c177251501be01e819880b72f94a6080d529e2178424884bc80af023c24d89e6809300540c4403189fe12240804029856e006a011c4170ece0eda00dc26f0f26112c02d8aba8023350469d8d59026e355c14b842e8003124c00d8f1d0312006c78e80110002470401880290092004400d8001004609bc02b81ad030206c40c2825f02360c74069960d02c6136c486405787be061403780f4804700c4014801b0002015c0c081b10236008c04d405780d203d405b840e8063004400091c1005202ec008801b000206b402b80d3013209bc04d81b109b6046c0188001059a11dc361872103f50266000801b002200a405d81ad0132101c0c192fd0922123c159860505ca414c05140bb803600044ac80f48053000401482e50821028e0d392d3017608f40794057a63e0612014c0010036004405191c100ae00a41ef818500df08ac069826f0ece060404d81b103e601bc2114029805208b2051c001043208b2049c4db06190206361818e80b71d8c3b382348023020413780930036016c00883a9009208a407a81fb09661b0c20c895b0135020600d805b012600440248081045203d4051809a8103006c049805b00220ea4024931f045203d404d818103f612cc12f86c326190046000808102d608ec4ac80b704de08a404d818101a612cc2988671006611cc008820f0362078c3128faf091e12440b6814c816f05ac17283df055a10dc4fb8309012a123c24892d3246a3cf2051d09901a5024e203805a80fb07cc037c5f90301016e00d800100b601bc247809312e605aca03807d0025027611484ef041d024e02d83d880df00040b581150459016e000801b00de)))) (q (q (ReplayFast.packedGroup 6 0x40c079811902ae433c46088c71c022094001906902da02240a68001254e003406d4089811e05dc0978af6810f03ac2d0853102ce01f402d80df002a48b40b640838ec2052a02cc05901e5020678e810280fb4eb4081406d8a6a41b202dc0d909b6059a02cc85f0205014e0a58ccf01bd0146079801901d5013e00c80f28097056c060404982fe10dc153832f2ad2506402781e4807311cc008403583260302019cc67049e02a2015c46d034605a409390d6803f00dc2fc8f452b49006668380190205006e1be8bc5174d00668de801f24020432008c493045a3c7469f8d590066006c6aa822d029230fc61e8d1f0032004469a885f2402435c0d18e0d1aa610cc9f480a4803319c4019802b003635541168149187e30f416e820725da02ac7038d4f086247f422883071a76355c9d6825b006e08042fc8d5304264e4c42540119a7e356468f8671006600ac00d8d55029200646a982fb25e2134c40d93931a9e018481a80112802029200ccd411ab2347c019822d187e30f424d817b003214f40688d5b0cfe19f420f86c3006a34bc8a9824b033e0afc9dc83c1175100d60e180bf02a62262019cd47003635541168033091e127c24e849b1a3e35646a980351a9e12bc02480391a69012600d80591aa900e600d8d550a6205240d190f7015634bc163906d19e234fa01ac01b1aaa052403092ed206a34fc6a08d570ce21afc8228d7d1a6900ce260822c803708b401a8149073205241168e711aa6124c6ac8d41003605240de8e0d0066351c1168c3f187a174419081f8803734d4667801a806b54746ad40338926356469f8671045a05240dc8d931ab602ac6b98d6d05ba05441c58dc11a81006e00d8d1e8057020c69f401b893e06e46b68d49075a02aa009c01b002500a6034812e8047103413d40159e3a005200dd3850205003e02d800b88fa0512004c35f2afd001e0e18005800e0604002813d02060124004938500aa03d400581b1003604d40a98fef104640cc4058023001e09bc20b80290156026c1638187195e038407281fb071642441874029827a040c004938501ea015400581b1000a001c0c0801b026a008c007826f082e3fbc410884502a6064c739402398ce040a007c00509a6001c0c080490012002c0d8813d003604d40a98035002a3fbc40f8e0101360e740118e3d0206002400280070302002c00d8135009206c47f788231016003c8bc82c712f5008e3388103270a03d47f7881f1c02208c405803502a6060401f8055042e08940d481ad1c7a02bc00780b100563d6c8bc820507e60b1c1b195d506ca020407d88872099006e08d931f09c5002e00480070302002c09a94610235002e081800900aa005400284d3027a021400580d3094e0bec11481bf25920074adf400b820600240038181007e015409e801b1046002c04d401b8352022c0ac83cf04dd002e02481030012001c0c0803f00aa202c05a802b03fe0f9c90440098092001c0c08005027a08b404d800900164c7c09a802f0112208c40f882110163804422801b09a605ec01181b11d7202bc00780508047040c84194ad03263ba4114401ba63e04d40d4810302a606c4022824b079e18140309254801700240038181027a034c005815b02ae04d4a3081b08017034c005813d016e040a005c009000a138c0bb800703020acc069813d02064e5c11485df0b4e2cfa004c049013619c400a80070302001409e81ad020609bc004800b01ea006c06984e3272e045200dc13d020600242518023035a06a40038181001608b400d800528d205e429e82a501a2021c633856d036219f423780b9022e172c09790d503c6027457c4023804609ba00dc13d04de03d420b8049002a00140fd844b0ec6006c251874d1575008e0aa82a50361006e02480150051002e15492ed08b10026024826f045a0014269813d020604d40ac92a31046208444788451efe002416e800b03f6137420d95bb01a60e2c1f388d3036208a408b89ca8017040c16e82e504de012411692a31046202c40f802f02b2134c06b822905f6034c29e800b0326420c05681b1003e014c0a7400b845a4a8c410884529fd0026116813d04de040c00a80f50582105c53e86f12521001e09e81030136080400480f5000e06c401c800b026a054c04680491046207c41082751016205442281f322f20b1c0558193003608b402a811901ea040c0e9841f2baa094200dc20d0045002e003800509c604f400381b10016026c00480f5003608b408b825f00920054100820d006601f409b8297025e2bf2019c1b1022e03d402486710206008c40988171ef221148bc82c728d20f9405682290752064c9e481fa8047040c482804a803701240908102800f0024005800509a6006c7d18ba10312026c07a80d30046231407b8229170a001a011cba1031219c407a82010206407c429880b213645e40fd82c720de08b40d781f302221adc31289728037026c0058005027a04d42698103259208a417d80d322a60e2c14380228013026c0058103270a08b401980091016208c00d81b124c2022409a401b8012202c4118103270a08b4005813d003604d40a9900880470804011400982060804005800509a604f400481b124c24b2409a822905f6047c069400982064e14116803305ca0804005800509a604f410b8225022e006c09a8153011a) (q (ReplayFast.packedGroup 6 0x182008c075002101de03b801080a30144008407b80f60042054c12b0021029e0948010814b0a1400840a38522004204ec125002100ee01d8010807b00f4008403f807e004202ac0550021026e1f0838480370d2400d409581760642049c3f9000502467c78002809f1c8c027408f8fc608da03ac05500e901de02a8076811302440094087821a001203cc05308f501b6983801280bb099c001405180aa01e2021c403002b0df4040400d8b0e1634328805a8007000c04793ad0149000e0058003013a02cc00680f2800702542a480a50386169c00a80a300a2004408e8493014e000c0208043010e0384271805d02ae057c04480e48007029404a80150146127c8c28051002211cc03680a5002a028c05790c1027605440c9811d0b4e070c2a4808701c2138c0979217161e23044638e011092022400181d7073e0392028c0150146026c05280f50076035a00ac01500a2004200ac015115202a40c9946d00da034462b808680a311cc025806d0073064c057400d80a2003200ac0150016025200ac015014622f440d809b01ea0d640438039013a4734023c0d3002100e61ac80870136000200ac8bd014a0054053800b012a00e40728091010e485c0ab80c5013900e60058095014a4a94049809d260e021a015c5b9239a011c40f8193102a100402c40138056004c107402b8172001c096840e802700140098038800300ac000400d801a133a088c391000102ee05d8000821b00342084097801a025a084d0d70001041e19b80008207003448c4101801a280a07dc00d169d03e60068da681ef1bc400040f5801a3302079cd7d000103ae280800081cb003475e40e3801a3b2a070c00d25f1037e633800081b74b2400040d9a9ee000206bc65b0001034e1d7800081a318cc00040cf9bd60002066d0f7000103166c48000818347e400040b9920a000205bc00d265102ce6b180008163480400040af91f60002056ce0d000102ae6b98000815341f4000405f80be0002053c00d1d91029600680f4814700346ce409d801a395204dc00d198902560068ec4811f00347614087801a388a041c00d08950206006844c80ff0034223407d801a0b02037c00d058901b60068ebe80cb003414d4063801a0a4a02ac05500010186006829680bb0034744405b8156000202cc0a70001015e054800080a7068c000405180c20002027c38711f100ce0198000809b000402f82490151008e0008277004602aa024c2bf001b00040068049270a013494c86da809b0004172800d295625f4024c00d000900d698b80008043300c0ef80210fa61f2c5fd402183be2ff43ec8c2e801b000400680250042081c9c2801125da0b741f780351f563e2492a403580024e1438e8010801b000400682dd0156068c9d680d4806349d4000402d82b600d2012c00100ba06cc053402180020b640db80aa803f05940179296803b28c451482ed1445003e07c8e6480170004007801d093e002c00f8d93092a003400c80212592112c160891914f90086000800f003a127c24a800d00420b0405d8d728043000400c87dd0016009400f401d80020084005801f05c21f742a181b90032126435681072b86053c00e951f078e00960978a25023a0042010cddf0001007e00087dd00320b42007c019000900361cc800080170b54000c1031eaa0004005805901b1000600580d90386000402b81028017002c040816c8017040c0058021002200bc00780df05ca0f7c0e185490002014429885a1019e053421b804902de05c423980e3005a05140c682650972007c00685db269e551a010c00b001e037c010867102e100860e1805100023cb407184af08a61684298807f2726122c45e88cd06de0f54216814c801f002c2a4810301be00840ba800f0016040c7b080e302ea00042388259028900860058549020603cc0ba8021001f0044239800f01c500860ba800b010a0004081817d001605bc01b815b011a208c80f88530042038c08188211efe05040c18145031a00c4080814b2a3a03aa010c103000200f40b7817507ee41548c0901b031a096c109806f03fe1182005c02101e6008406f8025009a00440058102809b000401e80f3024a01440c2817502de14c42d080b3029a05fc05a9047009a48443279094809b00040bf8125007a02d49279539208e48440d08bc52129009601080f30a92040c012804d0022002e23980e3005a002a026c04d0001009601080df00a200940a6402180fe040c978881b01b6037c0b88ccf0ce2013c03180eb27260084071404f81be19c402992f11046407c2dc815b0002040c0a286bf2776359c0c6814d009e134c17d81ab01d5013ea008001800201f406c400d8106037a000c00100c6013c02d800d031e3d54081400d800200640798167010205b402d800d00d9013e000804f00c7040ca8e814a809f013c0b3808102da16fc3b08062809f013c000405b800200640978167000215cc03e84e309d20142000c07d00020362006c10302a20584945816c8003059c075807d00b6040c043868118ae05b424f800102a2055c0b1809514664a2c079814d1cba0ab4008814b01b61a442fa818d08e60194071400181d6059c0438c5702da01f4271805b242e231480f80010206127c3408e5d02961d84006879302d62d82006c103098e036ca4181708003059c03e84e300b6) (ReplayFast.packedGroup 6 0x138c0008413009229e453f80e1082e289404d80c90fde4fac7134023aab2013a010c0010046008406081c30a9d008e06080ad09c6015402c80df002e00040e18139004629fc54380e105da298405280b327da4f6c391810e804700fc02a8076804328dc06084e3147e0384005805500b2037c00b80010386104c52a851f014a3fdc05993db14821c8c1fe4005801a001406b8db4800b0034002800b1e2100160068e3b018200346ba4001801a00140118cf90042000471d402180420014011801b8182003478580190035008e00994c70009008600280c5000a007c6d48473001a03040098005004635e46d48dad1b6a176c00c8daf0a62316c209805500ae0274034802100b204440fe8249034a168427788cb02a205fc5f38eb7091a3682011c00d0182004c0028da91b6a176c00c8daf1b5a02fc08884e31862489a010c05513ba016200fc053015d006e62b8f10800b04f4002801b0172143200dc0bd000b3d54060800500ae0b1c02a8059002e399464d8e6b00ea011c01f8e111c9e41b4411880b28a63942002c00501a2361a002c0ef0009003e0068e6c800b104c72d8005010e03c4042807d00aa037c00b801b1936003c059401b8182396c078801502ca02149d4401581823992007c0c1004a0154056803d0fc2006c05d86e7041500167aa8004801b030400687b3001e006400a80f70042138c00f83d103c207ac0f7807f01d655ea00fc015001e007c009849f019e07a425f401f8182004c01084e3002a003c00c8023003e30c451f80c11af236b400b816301e600946d0805f0641007e060800f0032008401184e3002a003400f8e3300a2010c11f40518f6603dc07c805106fe4992028c013002e042200fc0c10042138c0078019003e38d40b08950803f16dc0078015001a315c00f8043877a043200fc5310042005407b800f0f6601fc7138765003e03740548e1a804703046738ce318b6315c6454021802a00343d9800f00420ef40834021812e000200ac00f0042123c06680c100260084011800f002a127c24e80030032138c02186c315d2086c00c87b301fa2b0c07390ff0a4221f41f181ed1461010e06080c31b65008e00780130f66006400a806b0042127c006849d01621ec403c807c8043130400940158026003c3d9801520023d5406080d90f25005600787b3003201440a3400f81ae030400a87b3001e002c2f0802102022ad2010c5b7018217142d58e80801f0054006800f01b6003c01080c10f6617840a1806b0e0e400487f83dd079203b45d684e08043003c3d9802310fa123cade400f801e0254021400f8182016c00787b30156178443e83e321fe008202dc00f0f660f740558051a6960aec02d400f81821ecc02883dd01a603043d9806d01c2003c20f8143147a2ad480081cf145101b606084e3158e2acc3e38ac080a303043d980510bc201ae0358abd15761ee455a406b80d62bc43e98ada80d71eec3e38ad880a302540554015801a1ecc05b80f7010601b400a80f907a60e041bf806b0016023c03d80c10f661784028800304fe01c412f85c51c9d023e03d80b5181901ee06084e30f661784082807104ae171400780c71c2d01ae00580c100da0dfc1c080fb0bc2032c37240438182004c3d980d4801b00340898a8c801b004c3d98043001a008a021ca870182004c24e804314fa1f5c3e88a89011e2a2a021c1150f66010c036837f144a2984035807a801b003426141158182004c00b87b30032044c546872510fa008c0588109093a47bc545821b08660f8453e837b0f9a2a22089ca870f6e1ef43e28a8b15124d9453e410d80a626fc07940958182006404a40ff88fa36c407ac473017236a2078c0d71b0d03be28680b9017903961768a8681834eb4072800481372a0c51281d114f9020607f953480df0b1c0604051807a0142036c0f70101005607b801480d300f404e80508083005c0234011807a02740084017802e126c261801710be1bac36f8351068e0c4c18885c90baa1ec439d808100d201540208611007e14f4afd96050952158c037809a80d3005c42f85d506a2172437587b1068e0d54a9a835101021b7c39d80f5192e33dc08e841f16322c4c3de8b148083015401d8610802f005c23e847319d602e46694017802e32141a380550c22016401e800b26a62afc02093db0a2a28aa020c05500b22eac03440178226005c02a803d0c21005e0898069190a0d1c1aa8311062e005c02280ef262654d200bc113190a0d1c1aa8311062e01b4a9a80ef002e010402c819319c231640258c9680db044c034806d02fe338400c834706a6018c07a8c5919ca329c66485a101ba097c53485db19ed01a6642831101e201a462980ed002e53cc02c4069990a0d1c1aa8311022628fc0868069018e3222089cce109b63222086c05501e603c61a38355062e0c4464280f10262043464480c7001e055c67040c7953e031c515410d868e0d5418b8311190a03c40989265191103c607680f12a6a00f2032c04d00c9039642f801281af3c74062800481a7002c2f040d1807605dc86040bb814e029402840778a3e01da054c03f01520042019c055014e00ca00dc34f015a015401e80a700b2014403e8377003604ec25640b3804a02b41b1405780aa015a03ac07718aa0042034c06902650196034806480c701a4031406180d2))) (q (ReplayFast.packedGroup 5 0x36bc2d08a6900820df40324029800e00a400080d7002d00be079800e804b0094420881d20ce02e406b8414804b008c2dc811d00720092011c0d708e6008c0018007007a000405c802e800f124c00340018002094a002c00500e9011e0028046809b0304618404b80021472024c0051a29011606087f48027531c009404380020762020c001156900f60608dac80670304782400d801a3be2017c0c11e0d00b6060800d1e1500ae0068e3a804f030467140258002076a011c0c11de100760068e98802f00346da40098bb6004a003c00d00263c5c00394c71cd5001e0608001014214747844005802e004a000c001000e3d54060801d002e0014004841300560ec4023401d818200040048003082e3c746d08ed7009611cc0c980af1da500260118009005e018400180050002070c209802d004a007401e4025801a008c004802f00c2104c001802701263e641ce802b000a02fc012804106d618ec5ca8a6d00ce2362012c009004600bc0308003000a022401280090006008c0178f9900c2000420e839d0056001405f86810f0247b453987e90e060c8c53a880d0e86245404c402f80663d54017401d86520f5c52a81c5039a01cc040801c807b010c0014033801a18c4000800900460e740158005017e0134031873506520e0c019836b144d00ce0048023009a018c1c18637000100be0118003000a0224012402d9842000a012c049184100260028023001205cc0124009802e0ca4004402581820094002803d0046005c8a280a7001300f402a87e1001200ba012c005007a1b5c19980b502e6009401980e8804700140448023005a10540028089004603d4016404394ca0bb45514041800629c41768ae6805b00b4002402f80aa037c0594023800a008c016c0c100aa016402b8045002e01d46439400804703040028f55011200b401180b905e900b6000802f005a02ba017c001000a00ac017847300825474779404182b657bc26f402b801a00040028103011236d4060800d01c600040218e991e16010408e825f005501060028041009f003467c4043800a0004081832f008a036c0b9833b0062003400b8cf91df211cc0234029801a3c52002c0430172001426b80c1000a0bd4014800508e6002c62b8ef28053000406b8005018235e46d681c309c600a42744043800a11f406b8db101823c1c71b800b08a9008e06080031b5a3c1c78486bf08ea02440378ef0800b035c7aa80048043030408c8e32800b0304271802100aa016402b80170002070c002951518aa012453f8a6101ca0382002c0c1000a138c010804903cd0016010805500b2015c00280170002070c01180c1067a) (q (ReplayFast.packedGroup 3 0x14c40018da908a612bc4ed892f1195000e006800900260004007849318b600c401a810b253e13f4002804700921b74376803f009a186400180a30e6a52f2001c4931b66000c6d8924526e100467ef8042801f0024000800d001e005c01d804f0009003e00680010012013c007801d007e0012007c019003e00b401b808d10422114008800f0b72010a008c00100360044015401f800e00b40ad802e8033064c0064013800e037a006c00700b100260008056800f0154000c001000e11cc006400781ae000401180130a1a012c07f4001800602e40008025003e39a2000c0250052008c003805d0002035c6c380190012) (ReplayFast.packedGroup 2 0x140038003000201140048027008d00260038001000601140ad8c9b008d0016006800b000e000400180051936399c62b8008801b001c0058001000600640138015006616b40238021013d001e00380f28013011c7084005800600642dc80110115000e00580d71b5e124c00c803d1b66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36913 : (runProg 6 (evenMask 217) (s36913,get4 s36913 0) p36913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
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
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h22 h34 h36 h38 h44 h72 h77 h85 h98 h103 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s36913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3316 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z836 1),Z4672,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1585 91),Z5752,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2567 u34 34),Z7140,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3575,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1879 37),Z6150,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,Z7474,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z546 91),Z3859,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1249 u120 120),(R Z4955 u22 22),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2221 u108 108),Z6590,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z7745 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z710,Z4272,Z710,Z710⟩,⟨(R u91 Z1427 91),Z5282,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,Z6913,Z2404,Z2404⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z918,(R (R Z4733 u8 8) u72 72),Z918,Z918⟩,⟨Z1628,(R Z5832 u120 120),Z1628,Z1628⟩,⟨(R Z2619 u55 55),(R Z7223 u85 85),(R Z2619 u55 55),(R Z2619 u55 55)⟩⟩,⟨⟨(R Z323 u8 8),Z3647,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1065 u22 22),(R (R Z4831 u8 8) u72 72),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1939 101),Z6326,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2801 u120 120),(R (R (R Z7568 u34 34) u85 85) u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z593,Z3886,Z593,Z593⟩,⟨Z1329,(R Z5025 u120 120),Z1329,Z1329⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6722,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7784,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u77 Z751 77),(R Z4364 u22 22),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨Z1503,(R Z5441 u22 22),Z1503,Z1503⟩,⟨(R u44 Z2436 44),(R (R Z6982 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3236 u55 55)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3470,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z941 27),(R (R Z4760 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,Z5994,Z1651,Z1651⟩,⟨Z2656,Z7266,Z2656,Z2656⟩⟩,⟨⟨Z462,Z3745,Z462,Z462⟩,⟨(R Z1145 u85 85),(R (R Z4869 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R (R Z2060 u72 72) u100 100) u103 103) u120 120),(R (R Z6454 u34 34) u98 98),(R (R (R (R Z2060 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u100 100) u103 103) u120 120)⟩,⟨Z2873,(R (R Z7644 u34 34) u98 98),Z2873,Z2873⟩⟩,⟨⟨(R u77 Z651 77),(R (R Z4024 u8 8) u72 72),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u27 Z1364 27),(R Z5096 u22 22),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),(R (R Z6819 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3105⟩,⟨⟨Z775,Z4480,Z775,Z775⟩,⟨Z1530,(R (R Z5484 u22 22) u120 120),Z1530,Z1530⟩,⟨(R u44 Z2452 44),Z7008,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1002,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1002,Z1002⟩,⟨Z1811,Z6078,Z1811,Z1811⟩,⟨(R Z2695 u120 120),(R (R Z7444 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z498,Z3810,Z498,Z498⟩,⟨(R u119 Z1194 119),(R (R Z4891 u8 8) u72 72),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6546 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2935 121),Z7697,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z689,Z4104,Z689,Z689⟩,⟨(R u91 Z1392 91),Z5163,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,Z6851,Z2368,Z2368⟩,Z3172⟩,⟨⟨Z806,Z4600,Z806,Z806⟩,⟨Z1548,(R Z5507 u22 22),Z1548,Z1548⟩,⟨(R Z2484 u108 108),Z7074,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z872 65),Z4684,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1592 91),Z5796,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2578,Z7147,Z2578,Z2578⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3596,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1031,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1031,Z1031⟩,⟨(R u37 Z1885 37),(R (R Z6194 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2774 u38 38),(R (R Z7502 u34 34) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z555 91),Z3866,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4962 u22 22) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2226 44),Z6618,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),(R (R Z7756 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z714,(R Z4300 u120 120),Z714,Z714⟩,⟨Z1446,Z5354,Z1446,Z1446⟩,⟨Z2414,Z6937,Z2414,Z2414⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R (R Z4740 u8 8) u72 72),Z924,Z924⟩,⟨Z1636,(R Z5857 u120 120),Z1636,Z1636⟩,⟨Z2630,Z7239,Z2630,Z2630⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3665,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1133,(R (R Z4840 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1959 37),(R (R Z6364 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2805 u120 120),(R (R (R Z7589 u34 34) u85 85) u98 98),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z605,(R (R Z3976 u8 8) u72 72),Z605,Z605⟩,⟨Z1345,Z5033,Z1345,Z1345⟩,⟨(R u44 Z2242 44),(R (R Z6738 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7805,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z755,Z4388,Z755,Z755⟩,⟨Z1510,(R (R Z5460 u22 22) u120 120),Z1510,Z1510⟩,⟨(R u44 Z2440 44),(R (R Z6992 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3475,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,Z6014,Z1655,Z1655⟩,⟨(R u36 Z2661 36),Z7278,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z475,Z3750,Z475,Z475⟩,⟨Z1149,(R (R Z4876 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u121 Z2096 121),(R (R Z6494 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2877,(R (R Z7649 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R (R Z4035 u8 8) u72 72) u120 120),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1379 91),Z5106,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,Z6830,Z2329,Z2329⟩,(R u57 Z3123 57)⟩,⟨⟨Z783,Z4508,Z783,Z783⟩,⟨Z1535,(R (R Z5490 u22 22) u120 120),Z1535,Z1535⟩,⟨Z2463,Z7015,Z2463,Z2463⟩,Z3275⟩⟩,⟨⟨⟨Z141,Z3539,Z141,Z141⟩,⟨Z1011,(R (R Z4792 u8 8) u72 72),Z1011,Z1011⟩,⟨(R Z1815 u100 100),Z6102,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z7449 u34 34) u98 98),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z506,Z3816,Z506,Z506⟩,⟨Z1208,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1208,Z1208⟩,⟨(R Z2168 u98 98),(R (R Z6553 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2940 121),Z7704,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z698 77),Z4116,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1396 27),Z5177,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2377,Z6858,Z2377,Z2377⟩,Z3180⟩,⟨⟨Z813,Z4620,Z813,Z813⟩,⟨Z1553,Z5672,Z1553,Z1553⟩,⟨(R u57 Z2490 57),(R (R Z7118 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z904 u22 22),Z4700,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1603,(R Z5803 u120 120),Z1603,Z1603⟩,⟨(R Z2588 u98 98),(R (R Z7192 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3613,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1035,(R (R Z4814 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1892 101),Z6294,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7525 u34 34) u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5006,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),Z6670,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2978 121),(R (R Z7762 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z723,(R Z4320 u22 22),Z723,Z723⟩,⟨(R Z1470 u13 13),(R Z5408 u120 120),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2421,Z6950,Z2421,Z2421⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,(R (R (R Z4747 u8 8) u72 72) u120 120),Z929,Z929⟩,⟨Z1643,(R Z5870 u120 120),Z1643,Z1643⟩,⟨Z2647,(R (R Z7249 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z408 1),Z3683,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1137,(R (R Z4847 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1971 37),Z6378,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R u119 (R Z2853 u103 103) 119) u120 120),(R (R (R Z7594 u34 34) u85 85) u98 98),(R (R u119 (R Z2853 u103 103) 119) u120 120),(R (R u119 (R Z2853 u103 103) 119) u120 120)⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z3992 u8 8) u22 22) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1351,Z5079,Z1351,Z1351⟩,⟨(R u37 Z2278 37),Z6756,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3089,Z7811,Z3089,Z3089⟩⟩,⟨⟨Z760,Z4424,Z760,Z760⟩,⟨Z1519,(R Z5473 u22 22),Z1519,Z1519⟩,⟨Z2444,(R (R Z6997 u34 34) u98 98),Z2444,Z2444⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z977 91),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨Z2665,(R (R (R Z7413 u34 34) u85 85) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z482,Z3757,Z482,Z482⟩,⟨Z1162,(R (R Z4883 u8 8) u72 72),Z1162,Z1162⟩,⟨Z2112,(R (R Z6533 u34 34) u98 98),Z2112,Z2112⟩,⟨(R Z2884 u55 55),Z7678,(R Z2884 u55 55),(R Z2884 u55 55)⟩⟩,⟨⟨Z671,(R (R Z4048 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1383 91),Z5139,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,(R (R Z6840 u34 34) u98 98),Z2348,Z2348⟩,(R u121 Z3138 121)⟩,⟨⟨Z796,Z4528,Z796,Z796⟩,⟨Z1540,(R Z5494 u22 22),Z1540,Z1540⟩,⟨Z2470,Z7026,Z2470,Z2470⟩,Z3279⟩⟩,⟨⟨⟨Z181,Z3550,Z181,Z181⟩,⟨Z1015,(R (R Z4796 u8 8) u72 72),Z1015,Z1015⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z6131 u34 34) u98 98),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u37 Z2710 37),Z7455,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z510,Z3827,Z510,Z510⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z4903 u8 8) u72 72),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2188,(R (R Z6558 u34 34) u98 98),Z2188,Z2188⟩,⟨(R u121 Z2944 121),(R (R Z7735 u34 34) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 Z702 77),Z4148,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u27 Z1401 27),Z5201,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2381,Z6892,Z2381,Z2381⟩,Z3188⟩,⟨⟨Z822,(R Z4636 u120 120),Z822,Z822⟩,⟨(R u27 Z1560 27),Z5677,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),(R (R Z7129 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,(R Z4720 u120 120),Z911,Z911⟩,⟨Z1621,(R Z5813 u120 120),Z1621,Z1621⟩,⟨(R Z2592 u98 98),Z7199,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z300,Z3619,Z300,Z300⟩,⟨Z1039,(R (R Z4823 u8 8) u72 72),Z1039,Z1039⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R Z6311 u34 34) u98 98),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2797,(R (R Z7530 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u44 Z578 44),Z3881,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1307,Z5011,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6698,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2982 121),Z7770,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z732,(R Z4348 u22 22),Z732,Z732⟩,⟨(R u77 Z1489 77),(R Z5420 u22 22),(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R Z2432 u103 103),(R Z6962 u85 85),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3425,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,(R (R Z4755 u8 8) u72 72),Z933,Z933⟩,⟨Z1647,Z5958,Z1647,Z1647⟩,⟨Z2651,(R (R Z7254 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3696,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1141,(R (R Z4856 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u36 Z2028 36),(R Z6430 u85 85),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u119 (R Z2858 u103 103) 119),(R Z7602 u85 85),(R u119 (R Z2858 u103 103) 119),(R u119 (R Z2858 u103 103) 119)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4008 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1355,(R Z5090 u22 22),Z1355,Z1355⟩,⟨(R u101 Z2307 101),Z6790,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3100⟩,⟨⟨(R u77 Z765 77),Z4460,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R Z1526 u22 22),(R Z5478 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u44 Z2448 44),Z7003,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R (R Z4778 u8 8) u72 72),Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6062 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2677,Z7430,Z2677,Z2677⟩⟩,⟨⟨Z488,Z3783,Z488,Z488⟩,⟨Z1182,(R (R Z4887 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u44 Z2129 44),(R (R Z6537 u34 34) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2931 121),(R (R Z7692 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z685,Z4080,Z685,Z685⟩,⟨(R u91 Z1388 91),Z5158,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),(R (R Z6845 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z801 u8 8),Z4548,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1544,(R (R Z5503 u22 22) u120 120),Z1544,Z1544⟩,⟨Z2477,Z7044,Z2477,Z2477⟩,Z3283⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3568,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1021,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1021,Z1021⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6136,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u101 Z2732 101),Z7462,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3837,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1229,Z4913,Z1229,Z1229⟩,⟨Z2214,(R (R Z6568 u34 34) u98 98),Z2214,Z2214⟩,⟨(R u57 Z2948 57),(R (R Z7740 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 Z706 77),(R Z4240 u120 120),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1423 91),(R Z5214 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,(R (R Z6907 u34 34) u98 98),Z2392,Z2392⟩,Z3195⟩,⟨⟨(R Z827 u72 72),(R Z4659 u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1571 27),Z5724,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2554,(R (R Z7134 u34 34) u98 98),Z2554,Z2554⟩,(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z842 1),Z4676,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1586 91),Z5789,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2568,Z7142,Z2568,Z2568⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3579,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1028,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1028,Z1028⟩,⟨(R u37 Z1880 37),Z6154,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2754,Z7478,Z2754,Z2754⟩⟩,⟨⟨(R u91 Z548 91),Z3860,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4957 u22 22),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2222,Z6598,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R (R Z7747 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z711,Z4280,Z711,Z711⟩,⟨(R u91 Z1428 91),Z5292,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2406,Z6916,Z2406,Z2406⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,(R (R Z4735 u8 8) u72 72),Z920,Z920⟩,⟨Z1631,(R Z5848 u120 120),Z1631,Z1631⟩,⟨(R u119 Z2621 119),(R (R Z7228 u34 34) u98 98),(R u119 Z2621 119),(R u119 Z2621 119)⟩⟩,⟨⟨(R Z324 u8 8),Z3652,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1066 u22 22),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1940 101),Z6332,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2802 u120 120),(R (R (R Z7578 u34 34) u85 85) u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z596,Z3888,Z596,Z596⟩,⟨Z1330,Z5026,Z1330,Z1330⟩,⟨(R u44 Z2239 44),Z6723,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7788,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u77 Z752 77),(R Z4368 u22 22),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨Z1504,(R Z5443 u22 22),Z1504,Z1504⟩,⟨Z2437,Z6983,Z2437,Z2437⟩,(R u119 Z3239 119)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z945 27),(R (R Z4761 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,Z5996,Z1652,Z1652⟩,⟨Z2658,Z7267,Z2658,Z2658⟩⟩,⟨⟨Z465,Z3746,Z465,Z465⟩,⟨(R Z1146 u85 85),(R (R (R Z4872 u8 8) u72 72) u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R Z6455 u34 34) u98 98),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨Z2874,(R (R Z7646 u34 34) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u77 Z654 77),(R (R Z4028 u8 8) u72 72),(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u27 Z1371 27),(R (R Z5098 u22 22) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 (R u77 Z2317 77) 101),Z6821,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z777,Z4488,Z777,Z777⟩,⟨Z1531,(R Z5485 u22 22),Z1531,Z1531⟩,⟨(R u44 Z2453 44),Z7010,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3522,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,(R (R Z4785 u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R Z1812 u100 100) u103 103),Z6082,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z7445 u34 34) u98 98),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z499,Z3811,Z499,Z499⟩,⟨(R Z1195 u85 85),(R (R Z4892 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6548 u34 34) u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),Z7699,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z690,(R Z4108 u120 120),Z690,Z690⟩,⟨(R u91 Z1393 91),Z5172,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2371,Z6853,Z2371,Z2371⟩,Z3173⟩,⟨⟨Z807,(R Z4608 u120 120),Z807,Z807⟩,⟨Z1549,(R Z5508 u22 22),Z1549,Z1549⟩,⟨Z2485,(R (R Z7085 u34 34) u98 98),Z2485,Z2485⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3326,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z878 u85 85),Z4688,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1596 91),(R Z5798 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2580,Z7149,Z2580,Z2580⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3599,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1032,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1032,Z1032⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6196 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7512 u34 34) u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u91 Z557 91),Z3868,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1254,(R Z4963 u22 22),Z1254,Z1254⟩,⟨(R u44 Z2227 44),Z6620,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),(R (R Z7758 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z715,Z4304,Z715,Z715⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨Z2415,Z6938,Z2415,Z2415⟩,Z3204⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3385,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,(R (R Z4742 u8 8) u72 72),Z925,Z925⟩,⟨Z1640,(R Z5858 u120 120),Z1640,Z1640⟩,⟨(R u119 Z2632 119),Z7242,(R u119 Z2632 119),(R u119 Z2632 119)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3666,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1134,(R (R Z4842 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1960 37),Z6366,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2845 119),(R (R (R Z7591 u34 34) u85 85) u98 98),(R u119 Z2845 119),(R u119 Z2845 119)⟩⟩,⟨⟨Z608,(R (R Z3980 u8 8) u72 72),Z608,Z608⟩,⟨Z1347,Z5039,Z1347,Z1347⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6739,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3052,Z7807,Z3052,Z3052⟩⟩,⟨⟨Z757,Z4400,Z757,Z757⟩,⟨Z1512,(R Z5461 u22 22),Z1512,Z1512⟩,⟨(R u44 Z2441 44),(R (R Z6993 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u119 Z3251 119)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z970 91),(R (R Z4765 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1656,Z6016,Z1656,Z1656⟩,⟨Z2662,Z7279,Z2662,Z2662⟩⟩,⟨⟨Z478,Z3752,Z478,Z478⟩,⟨Z1150,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1150,Z1150⟩,⟨(R u121 Z2100 121),(R (R Z6495 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2878,(R (R Z7651 u34 34) u98 98),Z2878,Z2878⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1380 91),Z5118,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,Z6831,Z2341,Z2341⟩,(R u121 Z3132 121)⟩,⟨⟨Z787,Z4512,Z787,Z787⟩,⟨Z1537,(R Z5491 u22 22),Z1537,Z1537⟩,⟨Z2464,Z7022,Z2464,Z2464⟩,Z3276⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3545,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1012,(R (R Z4793 u8 8) u72 72),Z1012,Z1012⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6114,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2700,(R (R Z7450 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z507,Z3817,Z507,Z507⟩,⟨Z1210,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1210,Z1210⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6554 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2941 121),Z7707,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z699 77),(R Z4131 u22 22),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u27 Z1398 27),(R Z5179 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2378,Z6860,Z2378,Z2378⟩,Z3181⟩,⟨⟨Z815,Z4624,Z815,Z815⟩,⟨(R u27 Z1554 27),Z5673,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),Z7119,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z906 u22 22),Z4704,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1606,Z5804,Z1606,Z1606⟩,⟨Z2589,Z7193,Z2589,Z2589⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3614,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1036,(R (R Z4815 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1898 101),(R Z6298 u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2784,(R (R Z7526 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨Z566,Z3876,Z566,Z566⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5008 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6674,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2979 121),(R (R Z7763 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z724,(R Z4324 u22 22),Z724,Z724⟩,⟨(R u77 Z1476 77),Z5409,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2427,Z6951,Z2427,Z2427⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,(R (R Z4748 u8 8) u72 72),Z930,Z930⟩,⟨Z1644,(R Z5871 u120 120),Z1644,Z1644⟩,⟨Z2648,(R (R Z7251 u34 34) u98 98),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z434 65),Z3689,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1138,(R (R Z4850 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u37 Z1973 37),(R (R (R Z6410 u34 34) u85 85) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R u119 (R Z2855 u103 103) 119) u120 120),(R (R (R Z7596 u34 34) u85 85) u98 98),(R (R u119 (R Z2855 u103 103) 119) u120 120),(R (R u119 (R Z2855 u103 103) 119) u120 120)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3996 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1352,Z5082,Z1352,Z1352⟩,⟨(R u37 Z2284 37),Z6761,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3091,Z7812,Z3091,Z3091⟩⟩,⟨⟨(R u77 Z761 77),Z4428,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R Z1521 u22 22),(R Z5474 u22 22),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2445,(R (R Z6998 u34 34) u98 98),Z2445,Z2445⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z979 91),(R (R Z4773 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6046,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u36 Z2666 36),(R Z7414 u85 85),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,⟨(R Z1173 u55 55),(R (R Z4884 u8 8) u72 72),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2117,(R (R Z6534 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u57 Z2916 57),(R (R Z7688 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z682,Z4060,Z682,Z682⟩,⟨(R u91 Z1384 91),Z5140,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2350 u38 38),(R (R Z6842 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z798 u8 8),Z4532,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1541,(R (R Z5495 u22 22) u120 120),Z1541,Z1541⟩,⟨Z2471,Z7027,Z2471,Z2471⟩,Z3280⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3551,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1016,(R (R Z4797 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z6132 u34 34) u98 98),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u37 Z2719 37),Z7456,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z511,Z3828,Z511,Z511⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4906 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2207,(R (R Z6559 u34 34) u98 98),Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R (R Z7736 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u77 Z703 77),(R Z4176 u120 120),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u27 Z1403 27),(R Z5209 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,Z6893,Z2382,Z2382⟩,Z3192⟩,⟨⟨(R Z824 u72 72),Z4640,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1564 27),Z5705,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,(R (R Z7131 u34 34) u98 98),Z2537,Z2537⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z4724,Z913,Z913⟩,⟨Z1622,Z5816,Z1622,Z1622⟩,⟨(R Z2593 u98 98),(R (R Z7205 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z320,Z3620,Z320,Z320⟩,⟨Z1040,(R (R Z4826 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1933 101),(R (R Z6312 u34 34) u98 98),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2798,Z7534,Z2798,Z2798⟩⟩,⟨⟨(R u44 Z580 44),Z3882,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1321,Z5021,Z1321,Z1321⟩,⟨(R u44 Z2235 44),Z6706,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2998,Z7771,Z2998,Z2998⟩⟩,⟨⟨Z733,(R (R Z4355 u22 22) u120 120),Z733,Z733⟩,⟨(R Z1495 u85 85),(R Z5431 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2433 u103 103),(R Z6966 u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3232 u55 55)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z934,(R (R Z4756 u8 8) u72 72),Z934,Z934⟩,⟨Z1648,Z5962,Z1648,Z1648⟩,⟨Z2652,(R (R Z7256 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z447 65),Z3727,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1142 u85 85),(R (R Z4857 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6434 u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2870,(R Z7624 u85 85),Z2870,Z2870⟩⟩,⟨⟨(R u77 Z647 77),(R (R Z4016 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1356,(R Z5091 u22 22),Z1356,Z1356⟩,⟨(R u101 Z2310 101),(R (R Z6796 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u77 Z766 77),Z4464,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1527,(R Z5479 u22 22),Z1527,Z1527⟩,⟨Z2449,Z7004,Z2449,Z2449⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R (R Z4780 u8 8) u72 72) u120 120),Z989,Z989⟩,⟨Z1765,(R (R Z6064 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2682,(R (R Z7434 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z489,Z3784,Z489,Z489⟩,⟨(R u119 Z1183 119),(R (R Z4888 u8 8) u72 72),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u44 Z2130 44),(R (R Z6538 u34 34) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2932 121),(R (R Z7693 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z686,Z4088,Z686,Z686⟩,⟨(R u91 Z1389 91),Z5160,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),(R (R Z6847 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3155⟩,⟨⟨(R Z802 u8 8),Z4552,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1545,(R (R Z5504 u22 22) u120 120),Z1545,Z1545⟩,⟨Z2481,Z7045,Z2481,Z2481⟩,Z3284⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3570,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1022,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1022,Z1022⟩,⟨(R u36 Z1837 36),Z6138,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u101 Z2734 101),Z7463,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z534,Z3839,Z534,Z534⟩,⟨Z1232,(R Z4917 u120 120),Z1232,Z1232⟩,⟨(R Z2217 u108 108),Z6570,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z7742 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 Z707 77),Z4260,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u91 Z1424 91),(R Z5215 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,Z6908,Z2401,Z2401⟩,Z3196⟩,⟨⟨(R Z828 u72 72),(R Z4660 u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1572 27),(R Z5747 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2562 u34 34),(R (R Z7136 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z859 65),(R Z4679 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),Z5790,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2571,Z7144,Z2571,Z2571⟩⟩,⟨⟨Z247,Z3589,Z247,Z247⟩,⟨Z1029,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1029,Z1029⟩,⟨(R u37 Z1881 37),Z6166,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2755,Z7482,Z2755,Z2755⟩⟩,⟨⟨(R u91 Z550 91),Z3861,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4958 u22 22),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2224 44),Z6610,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2955 57),(R (R Z7754 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z712,Z4288,Z712,Z712⟩,⟨(R u91 Z1429 91),(R Z5318 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2409,Z6935,Z2409,Z2409⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R (R (R Z4736 u8 8) u22 22) u72 72),Z921,Z921⟩,⟨Z1634,(R Z5853 u120 120),Z1634,Z1634⟩,⟨(R u119 Z2626 119),Z7234,(R u119 Z2626 119),(R u119 Z2626 119)⟩⟩,⟨⟨Z326,Z3661,Z326,Z326⟩,⟨(R Z1067 u22 22),(R (R Z4836 u8 8) u72 72),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1941 101),Z6338,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2803 u120 120),(R Z7579 u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z602,Z3890,Z602,Z602⟩,⟨Z1331,Z5029,Z1331,Z1331⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6725,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7795,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u77 Z753 77),Z4372,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨Z1506,(R Z5445 u22 22),Z1506,Z1506⟩,⟨Z2438,Z6986,Z2438,Z2438⟩,(R u119 Z3245 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3472,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z954 27),(R (R Z4762 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,Z6006,Z1653,Z1653⟩,⟨(R u36 Z2659 36),Z7269,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z469,Z3747,Z469,Z469⟩,⟨Z1147,(R (R Z4874 u8 8) u72 72),Z1147,Z1147⟩,⟨(R (R (R (R Z2062 u72 72) u100 100) u103 103) u120 120),(R (R Z6456 u34 34) u98 98),(R (R (R (R Z2062 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2062 u72 72) u100 100) u103 103) u120 120)⟩,⟨Z2875,(R (R Z7647 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨(R u77 Z656 77),(R (R Z4032 u8 8) u72 72),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u27 Z1377 27),(R Z5100 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z6825,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z780,(R Z4500 u120 120),Z780,Z780⟩,⟨Z1533,(R Z5487 u22 22),Z1533,Z1533⟩,⟨(R u44 Z2454 44),Z7011,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R (R Z4786 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R Z1813 u100 100) u103 103),Z6086,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2697 u100 100),(R (R Z7447 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z501,Z3813,Z501,Z501⟩,⟨Z1201,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1201,Z1201⟩,⟨(R Z2166 u108 108),(R (R Z6550 u34 34) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2937 121),Z7700,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z691,Z4112,Z691,Z691⟩,⟨Z1394,(R Z5174 u120 120),Z1394,Z1394⟩,⟨Z2374,Z6855,Z2374,Z2374⟩,Z3174⟩,⟨⟨Z809,Z4612,Z809,Z809⟩,⟨Z1551,Z5623,Z1551,Z1551⟩,⟨(R Z2486 u108 108),(R (R (R Z7097 u34 34) u85 85) u98 98),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,Z4692,Z883,Z883⟩,⟨(R u91 Z1597 91),Z5799,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2582,Z7151,Z2582,Z2582⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3602,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1033,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1033,Z1033⟩,⟨(R u101 Z1890 101),Z6198,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7522 u34 34) u98 98),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u91 Z558 91),Z3873,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4964 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6654,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2976 121),(R (R Z7759 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z716,Z4308,Z716,Z716⟩,⟨Z1456,(R Z5404 u120 120),Z1456,Z1456⟩,⟨Z2418,Z6940,Z2418,Z2418⟩,Z3205⟩⟩,⟨⟨⟨Z35,Z3386,Z35,Z35⟩,⟨Z926,(R (R Z4743 u8 8) u72 72),Z926,Z926⟩,⟨Z1641,(R Z5863 u120 120),Z1641,Z1641⟩,⟨(R u119 Z2639 119),Z7244,(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3668,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1135,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1135,Z1135⟩,⟨(R u37 Z1962 37),Z6370,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 Z2847 119),(R (R (R Z7592 u34 34) u85 85) u98 98),(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨Z612,(R (R Z3984 u8 8) u72 72),Z612,Z612⟩,⟨Z1348,(R Z5051 u120 120),Z1348,Z1348⟩,⟨(R u44 Z2246 44),Z6740,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u44 Z3069 44),Z7808,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z758,(R Z4408 u120 120),Z758,Z758⟩,⟨Z1513,(R Z5462 u22 22),Z1513,Z1513⟩,⟨(R u44 Z2442 44),(R (R Z6995 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u119 Z3252 119)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),(R (R Z4766 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1657,Z6018,Z1657,Z1657⟩,⟨(R u36 Z2663 36),Z7282,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z480,Z3754,Z480,Z480⟩,⟨Z1151,(R (R Z4880 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u121 Z2102 121),Z6500,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2879,Z7663,Z2879,Z2879⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R Z4040 u8 8) u72 72),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u91 Z1381 91),Z5127,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,Z6833,Z2342,Z2342⟩,(R u121 Z3136 121)⟩,⟨⟨Z789,Z4520,Z789,Z789⟩,⟨Z1538,(R Z5492 u22 22),Z1538,Z1538⟩,⟨Z2465,Z7023,Z2465,Z2465⟩,Z3277⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3546,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1013,(R (R Z4794 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u36 Z1824 36),(R (R Z6129 u34 34) u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u37 Z2706 37),(R (R Z7452 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z508,Z3823,Z508,Z508⟩,⟨Z1219,(R (R Z4901 u8 8) u72 72),Z1219,Z1219⟩,⟨Z2170,(R (R Z6555 u34 34) u98 98),Z2170,Z2170⟩,⟨(R u121 Z2942 121),Z7719,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z700 77),(R Z4132 u22 22),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u27 Z1399 27),Z5191,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2379,Z6862,Z2379,Z2379⟩,Z3186⟩,⟨⟨Z816,Z4628,Z816,Z816⟩,⟨(R u27 Z1558 27),Z5674,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),Z7120,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z908 u22 22),(R Z4712 u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1618,(R Z5811 u120 120),Z1618,Z1618⟩,⟨(R Z2590 u98 98),Z7194,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3615,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1037,(R (R Z4819 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1899 101),(R (R Z6309 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2788,(R (R Z7527 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨Z570,Z3879,Z570,Z570⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5009,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6678,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2980 121),(R (R Z7765 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z729,(R Z4328 u22 22),Z729,Z729⟩,⟨Z1477,(R Z5412 u120 120),Z1477,Z1477⟩,⟨(R Z2429 u103 103),(R Z6960 u85 85),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,(R (R Z4752 u8 8) u72 72),Z931,Z931⟩,⟨Z1645,Z5872,Z1645,Z1645⟩,⟨Z2649,(R (R Z7252 u34 34) u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3690,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1139,(R (R Z4852 u8 8) u72 72),Z1139,Z1139⟩,⟨(R Z1983 u55 55),(R Z6414 u85 85),(R Z1983 u55 55),(R Z1983 u55 55)⟩,⟨(R (R u119 (R Z2856 u103 103) 119) u120 120),(R Z7597 u85 85),(R (R u119 (R Z2856 u103 103) 119) u120 120),(R (R u119 (R Z2856 u103 103) 119) u120 120)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4000 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1353,(R Z5084 u120 120),Z1353,Z1353⟩,⟨(R u37 Z2290 37),(R (R Z6783 u34 34) u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3096,Z7816,Z3096,Z3096⟩⟩,⟨⟨(R u77 Z763 77),Z4444,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R Z1522 u22 22),(R Z5475 u22 22),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u44 Z2446 44),(R (R Z7000 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),(R (R Z4776 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6050 u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u36 Z2667 36),(R (R Z7424 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z485,Z3778,Z485,Z485⟩,⟨Z1180,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1180,Z1180⟩,⟨(R u44 Z2118 44),(R (R Z6535 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2929 57),(R (R Z7689 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z683,(R Z4063 u22 22),Z683,Z683⟩,⟨(R u91 Z1385 91),(R Z5144 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2351 u38 38),(R (R Z6843 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z799 u8 8),(R Z4540 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1542,(R Z5496 u22 22),Z1542,Z1542⟩,⟨Z2475,Z7028,Z2475,Z2475⟩,Z3281⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3563,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1018,(R (R Z4798 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u36 Z1828 36),Z6134,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u37 Z2720 37),Z7458,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨(R (R Z1227 u8 8) u22 22),Z4908,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2209,(R (R Z6560 u34 34) u98 98),Z2209,Z2209⟩,⟨Z2946,(R (R Z7737 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u77 Z704 77),Z4180,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1421 91),(R Z5211 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z6902,Z2388,Z2388⟩,Z3193⟩,⟨⟨(R Z825 u72 72),Z4644,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1565 27),(R Z5721 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,(R (R Z7132 u34 34) u98 98),Z2541,Z2541⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,Z4728,Z914,Z914⟩,⟨Z1623,(R Z5819 u120 120),Z1623,Z1623⟩,⟨Z2594,Z7207,Z2594,Z2594⟩⟩,⟨⟨(R Z321 u8 8),Z3642,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1041,(R (R Z4827 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1934 101),Z6314,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2799,Z7536,Z2799,Z2799⟩⟩,⟨⟨(R u44 Z583 44),Z3883,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1324,Z5022,Z1324,Z1324⟩,⟨(R u44 Z2236 44),Z6720,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7773,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z744,(R (R Z4356 u22 22) u120 120),Z744,Z744⟩,⟨Z1500,(R Z5432 u22 22),Z1500,Z1500⟩,⟨(R Z2434 u103 103),(R (R Z6972 u34 34) u98 98),(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3233 u55 55)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R (R Z4757 u8 8) u72 72),Z935,Z935⟩,⟨Z1649,(R (R Z5990 u34 34) u98 98),Z1649,Z1649⟩,⟨Z2654,Z7257,Z2654,Z2654⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3742,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R Z1143 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2058 u100 100) u103 103) u120 120),(R Z6438 u85 85),(R (R (R Z2058 u100 100) u103 103) u120 120),(R (R (R Z2058 u100 100) u103 103) u120 120)⟩,⟨Z2871,(R (R Z7633 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u77 Z648 77),(R (R Z4020 u8 8) u72 72),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1357,(R Z5094 u22 22),Z1357,Z1357⟩,⟨(R u101 (R u77 Z2311 77) 101),Z6797,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z768,Z4468,Z768,Z768⟩,⟨Z1528,(R Z5480 u22 22),Z1528,Z1528⟩,⟨Z2450,Z7005,Z2450,Z2450⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R (R Z4781 u8 8) u72 72),Z992,Z992⟩,⟨(R u36 Z1773 36),Z6066,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2688,Z7435,Z2688,Z2688⟩⟩,⟨⟨Z491,Z3787,Z491,Z491⟩,⟨(R u119 Z1184 119),(R (R Z4889 u8 8) u72 72),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2150,(R (R Z6539 u34 34) u98 98),Z2150,Z2150⟩,⟨(R u121 Z2933 121),(R (R Z7694 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z687,Z4092,Z687,Z687⟩,⟨(R u91 Z1390 91),(R Z5161 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),Z6848,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3158⟩,⟨⟨(R Z803 u8 8),Z4592,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1546,(R (R Z5505 u22 22) u120 120),Z1546,Z1546⟩,⟨(R Z2482 u108 108),(R (R Z7072 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3288⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3572,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1025,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1025,Z1025⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6140,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7465,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨(R u91 Z541 91),Z3854,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1238,Z4946,Z1238,Z1238⟩,⟨(R Z2219 u108 108),Z6578,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z7743 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z708,Z4264,Z708,Z708⟩,⟨(R u91 Z1425 91),(R Z5221 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2402,Z6909,Z2402,Z2402⟩,Z3197⟩,⟨⟨(R Z829 u72 72),Z4664,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1580 91),(R Z5748 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2563,Z7137,Z2563,Z2563⟩,(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z866 65),(R Z4680 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),Z5793,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,Z7146,Z2574,Z2574⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3591,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1030,(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),Z1030,Z1030⟩,⟨(R u37 Z1883 37),Z6174,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2764,(R (R (R Z7491 u34 34) u85 85) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z554 91),Z3862,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4959 u22 22),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6612,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2973 121),(R (R Z7755 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z713,Z4296,Z713,Z713⟩,⟨(R u91 Z1430 91),(R Z5320 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,(R (R Z6936 u34 34) u98 98),Z2411,Z2411⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R Z4738 u8 8) u72 72),Z922,Z922⟩,⟨Z1635,Z5854,Z1635,Z1635⟩,⟨(R u119 Z2627 119),(R (R Z7238 u34 34) u98 98),(R u119 Z2627 119),(R u119 Z2627 119)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3663,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1132,(R (R Z4838 u8 8) u72 72),Z1132,Z1132⟩,⟨(R Z1957 u98 98),(R (R Z6362 u34 34) u98 98),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2804,(R (R (R Z7588 u34 34) u85 85) u98 98),Z2804,Z2804⟩⟩,⟨⟨Z603,Z3891,Z603,Z603⟩,⟨Z1344,(R Z5032 u120 120),Z1344,Z1344⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6726,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7803,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u77 Z754 77),Z4380,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨Z1507,(R Z5452 u22 22),Z1507,Z1507⟩,⟨Z2439,Z6988,Z2439,Z2439⟩,(R u119 Z3246 119)⟩⟩,⟨⟨⟨Z88,Z3473,Z88,Z88⟩,⟨(R u91 Z964 91),(R (R Z4763 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1654,Z6010,Z1654,Z1654⟩,⟨Z2660,Z7271,Z2660,Z2660⟩⟩,⟨⟨Z471,Z3749,Z471,Z471⟩,⟨Z1148,(R (R Z4875 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R (R Z6493 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2876,(R (R Z7648 u34 34) u98 98),Z2876,Z2876⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R (R Z4033 u8 8) u72 72) u120 120),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1378 91),(R Z5101 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R (R Z6829 u34 34) u98 98),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z781,Z4504,Z781,Z781⟩,⟨Z1534,(R Z5488 u22 22),Z1534,Z1534⟩,⟨Z2455,Z7013,Z2455,Z2455⟩,Z3274⟩⟩,⟨⟨⟨Z139,Z3525,Z139,Z139⟩,⟨Z1008,(R (R Z4788 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1814 u100 100) u103 103),Z6098,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z7448 u34 34) u98 98),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z504,Z3814,Z504,Z504⟩,⟨Z1206,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1206,Z1206⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6552 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2939 121),Z7702,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z694 u13 13),Z4115,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u27 Z1395 27),Z5175,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2376,Z6857,Z2376,Z2376⟩,Z3178⟩,⟨⟨Z810,Z4616,Z810,Z810⟩,⟨Z1552,Z5625,Z1552,Z1552⟩,⟨(R Z2487 u108 108),(R (R Z7108 u34 34) u98 98),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,(R Z4696 u120 120),Z898,Z898⟩,⟨(R u91 Z1598 91),Z5801,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,Z7191,Z2585,Z2585⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3603,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1034,(R (R Z4813 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1891 101),Z6214,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7523 u34 34) u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z560,Z3874,Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4993,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2229 44),Z6658,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2977 121),(R (R Z7760 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z717,Z4312,Z717,Z717⟩,⟨Z1469,Z5405,Z1469,Z1469⟩,⟨Z2420,(R (R Z6949 u34 34) u98 98),Z2420,Z2420⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R Z4744 u8 8) u72 72),Z927,Z927⟩,⟨Z1642,(R Z5869 u120 120),Z1642,Z1642⟩,⟨Z2644,(R (R Z7248 u34 34) u98 98),Z2644,Z2644⟩⟩,⟨⟨Z406,Z3670,Z406,Z406⟩,⟨Z1136,(R (R Z4846 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1969 37),Z6372,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u119 Z2850 119),(R (R (R Z7593 u34 34) u85 85) u98 98),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z3988 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1350,(R Z5058 u22 22),Z1350,Z1350⟩,⟨Z2276,(R (R Z6754 u34 34) u98 98),Z2276,Z2276⟩,⟨Z3074,Z7809,Z3074,Z3074⟩⟩,⟨⟨Z759,Z4412,Z759,Z759⟩,⟨Z1516,(R Z5463 u22 22),Z1516,Z1516⟩,⟨Z2443,(R (R Z6996 u34 34) u98 98),Z2443,Z2443⟩,(R u119 Z3257 119)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z973 91),(R (R Z4768 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1658,Z6030,Z1658,Z1658⟩,⟨(R u36 Z2664 36),(R (R Z7401 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,⟨Z1160,(R (R Z4882 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u121 Z2106 121),Z6514,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2881 u55 55),Z7674,(R Z2881 u55 55),(R Z2881 u55 55)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R (R Z4044 u8 8) u72 72),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u91 Z1382 91),Z5136,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,(R (R Z6839 u34 34) u98 98),Z2345,Z2345⟩,(R u121 Z3137 121)⟩,⟨⟨Z790,Z4524,Z790,Z790⟩,⟨Z1539,(R Z5493 u22 22),Z1539,Z1539⟩,⟨Z2469,Z7024,Z2469,Z2469⟩,Z3278⟩⟩,⟨⟨⟨Z175,Z3548,Z175,Z175⟩,⟨Z1014,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1014,Z1014⟩,⟨(R u36 Z1825 36),(R (R Z6130 u34 34) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u37 Z2708 37),Z7453,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z509,Z3826,Z509,Z509⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z4902 u8 8) u72 72),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u44 Z2175 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2943 121),(R (R Z7733 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 Z701 77),Z4140,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u27 Z1400 27),Z5199,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2380,(R (R Z6891 u34 34) u98 98),Z2380,Z2380⟩,Z3187⟩,⟨⟨Z819,Z4632,Z819,Z819⟩,⟨(R u27 Z1559 27),Z5675,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),(R (R Z7128 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,(R Z4716 u120 120),Z910,Z910⟩,⟨Z1620,(R Z5812 u120 120),Z1620,Z1620⟩,⟨(R Z2591 u98 98),Z7196,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R Z298 u69 69),Z3616,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1038,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1038,Z1038⟩,⟨(R u101 Z1901 101),(R (R Z6310 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2796,(R (R Z7528 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨Z576,Z3880,Z576,Z576⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5010,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),Z6690,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2981 121),(R (R Z7767 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z731,(R Z4344 u22 22),Z731,Z731⟩,⟨(R u77 Z1483 77),Z5417,(R u77 Z1483 77),(R u77 Z1483 77)⟩,⟨(R Z2430 u103 103),(R (R (R Z6961 u34 34) u85 85) u98 98),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R (R (R Z4753 u8 8) u22 22) u72 72),Z932,Z932⟩,⟨Z1646,Z5919,Z1646,Z1646⟩,⟨(R u36 Z2650 36),(R (R Z7253 u34 34) u98 98),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3694,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1140,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1140,Z1140⟩,⟨Z2011,(R Z6418 u85 85),Z2011,Z2011⟩,⟨(R (R u119 (R Z2857 u103 103) 119) u120 120),(R Z7600 u85 85),(R (R u119 (R Z2857 u103 103) 119) u120 120),(R (R u119 (R Z2857 u103 103) 119) u120 120)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4004 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1354,(R Z5089 u22 22),Z1354,Z1354⟩,⟨(R u101 Z2304 101),Z6784,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3099 u108 108),Z7836,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u77 Z764 77),(R Z4456 u120 120),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R Z1524 u22 22),(R (R Z5477 u22 22) u120 120),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u44 Z2447 44),Z7001,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3508,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z982 91),(R (R Z4777 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6052 u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2675,Z7426,Z2675,Z2675⟩⟩,⟨⟨Z486,Z3780,Z486,Z486⟩,⟨(R u119 Z1181 119),(R (R Z4886 u8 8) u72 72),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2124,(R (R Z6536 u34 34) u98 98),Z2124,Z2124⟩,⟨(R u121 Z2930 121),(R (R Z7691 u34 34) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z684,Z4068,Z684,Z684⟩,⟨(R u91 Z1387 91),Z5146,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2352,(R (R Z6844 u34 34) u98 98),Z2352,Z2352⟩,(R u121 Z3144 121)⟩,⟨⟨Z800,Z4544,Z800,Z800⟩,⟨Z1543,(R Z5500 u22 22),Z1543,Z1543⟩,⟨Z2476,(R (R Z7043 u34 34) u98 98),Z2476,Z2476⟩,Z3282⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3564,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1019,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1019,Z1019⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6135,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7460,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨(R u27 Z524 27),Z3835,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1228,Z4912,Z1228,Z1228⟩,⟨Z2211,(R (R Z6566 u34 34) u98 98),Z2211,Z2211⟩,⟨(R u57 Z2947 57),(R (R Z7738 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z705 77),Z4184,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u91 Z1422 91),(R Z5213 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z6906,Z2389,Z2389⟩,Z3194⟩,⟨⟨Z826,Z4652,Z826,Z826⟩,⟨(R u27 Z1566 27),Z5723,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,(R (R Z7133 u34 34) u98 98),Z2548,Z2548⟩,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z4732,Z916,Z916⟩,⟨Z1626,Z5820,Z1626,Z1626⟩,⟨(R Z2616 u55 55),(R (R (R Z7217 u34 34) u85 85) u98 98),(R Z2616 u55 55),(R Z2616 u55 55)⟩⟩,⟨⟨(R Z322 u8 8),Z3644,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1063 u22 22),(R (R Z4829 u8 8) u72 72),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1935 101),Z6318,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z2800 u120 120),Z7543,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z592,Z3885,Z592,Z592⟩,⟨Z1327,Z5023,Z1327,Z1327⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6721 u34 34) u98 98),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7782,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4360 u22 22),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1501,(R Z5436 u22 22),Z1501,Z1501⟩,⟨Z2435,Z6978,Z2435,Z2435⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,(R (R Z4759 u8 8) u72 72),Z936,Z936⟩,⟨Z1650,(R (R Z5992 u34 34) u98 98),Z1650,Z1650⟩,⟨(R u36 Z2655 36),Z7260,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z459,Z3743,Z459,Z459⟩,⟨(R Z1144 u85 85),(R (R Z4868 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R Z6453 u34 34) u98 98),(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨Z2872,(R (R Z7643 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u77 Z650 77),(R (R Z4023 u8 8) u72 72),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1358,(R Z5095 u22 22),Z1358,Z1358⟩,⟨(R u101 Z2313 101),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z770,Z4472,Z770,Z770⟩,⟨Z1529,(R Z5481 u22 22),Z1529,Z1529⟩,⟨Z2451,Z7006,Z2451,Z2451⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,(R (R Z4783 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1791,Z6070,Z1791,Z1791⟩,⟨(R (R Z2694 u100 100) u120 120),Z7438,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z497,Z3789,Z497,Z497⟩,⟨(R u119 Z1193 119),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2162,(R (R Z6540 u34 34) u98 98),Z2162,Z2162⟩,⟨(R u121 Z2934 121),(R (R Z7696 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z688,Z4096,Z688,Z688⟩,⟨(R u91 Z1391 91),Z5162,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,Z6850,Z2367,Z2367⟩,Z3168⟩,⟨⟨Z804,Z4596,Z804,Z804⟩,⟨Z1547,(R Z5506 u22 22),Z1547,Z1547⟩,⟨(R Z2483 u108 108),Z7073,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3289⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3574,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1026,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1026,Z1026⟩,⟨(R u36 (R Z1841 u34 34) 36),Z6146,(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7467,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨(R u91 Z544 91),Z3858,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1248 u72 72),(R Z4953 u22 22),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2220 u108 108),Z6582,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7744 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z709,Z4268,Z709,Z709⟩,⟨(R u91 Z1426 91),Z5278,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,Z6911,Z2403,Z2403⟩,Z3198⟩,⟨⟨Z830,Z4668,Z830,Z830⟩,⟨(R u91 Z1584 91),Z5750,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2564 u34 34),Z7139,(R Z2564 u34 34),(R Z2564 u34 34)⟩,(R Z3315 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36913 ok36913)
