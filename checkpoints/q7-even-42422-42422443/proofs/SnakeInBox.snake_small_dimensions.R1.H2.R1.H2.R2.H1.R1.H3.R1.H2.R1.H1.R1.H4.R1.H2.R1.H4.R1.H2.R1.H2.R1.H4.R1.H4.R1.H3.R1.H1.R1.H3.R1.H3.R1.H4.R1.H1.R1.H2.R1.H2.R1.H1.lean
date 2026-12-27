import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s36678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 57349) (lf 57349)) (node (lf 88255274414891845003001860) (lf 1117015865977405536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197744817) (lf 8265105231896812109908) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 127554087092256) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 149536802865166) (lf 3260747) (lf 149536802865166) (lf 149536802865166)) (node (lf 128655344107682) (lf 8412471988117571960860) (lf 128655344107682) (lf 128655344107682)) (node (lf 129757137707148) (lf 16577331248) (lf 129757137707148) (lf 129757137707148)) (node (lf 1067481769849749676) (lf 130855172161606) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269787) (lf 878307490654584856) (lf 1269787) (lf 1269787)) (node (lf 97318524526761) (lf 9298194926834138529820) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376104027) (lf 8117360102938608271372) (lf 6376104027) (lf 6376104027)) (lf 16712114389)) (node (node (lf 88521357582479) (lf 1144021519279570988) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416524441) (lf 1117002670294368300) (lf 12416524441) (lf 12416524441)) (node (lf 122609976598687) (lf 87970862596116) (lf 122609976598687) (lf 122609976598687)) (lf 70927023726687))) (node (node (node (lf 2483134469) (lf 3293467) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631073957) (lf 8412417942723020161048) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1728707) (lf 9298276031209849946212) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 990882084149559332) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46732801155093) (lf 3211615) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611185293) (lf 900815593455075356) (lf 11611185293) (lf 11611185293)) (node (lf 14698586323) (lf 16577691740) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696787118) (lf 140753461313646) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1286173) (lf 878307490923020316) (lf 1286173) (lf 1286173)) (node (lf 1466515) (lf 9297933724652820332584) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 9445732841830971326476) (lf 16846119067) (lf 16846119067)) (lf 2023639)) (node (node (lf 8191210140627843072142) (lf 954870335466537012) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389091381) (lf 8264979113515059462196) (lf 8389091381) (lf 8389091381)) (node (lf 6510321697) (lf 127553281785876) (lf 6510321697) (lf 6510321697)) (lf 9445881518900173848766))) (node (node (node (lf 11342651527) (lf 3375413) (lf 11342651527) (lf 11342651527)) (node (lf 57727649128485) (lf 9298023787849274884120) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466154191170060422) (lf 806225706689396750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 1062946276330995760) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 810733705035423890) (lf 3375473) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879702671) (lf 8412553052910864777244) (lf 11879702671) (lf 11879702671)) (node (lf 134155184283858) (lf 1153052358504087662) (lf 134155184283858) (lf 134155184283858)) (lf 1007733)) (node (node (lf 6241394717) (lf 954870333990141982) (lf 6241394717) (lf 6241394717)) (node (lf 93696104730989123072213014) (lf 1117002670025932840) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 121510733455517) (lf 6493992582353198022670) (lf 121510733455517) (lf 121510733455517)) (lf 17114833147)) (node (node (lf 106113677910173) (lf 1135014320964337722) (lf 106113677910173) (lf 106113677910173)) (node (lf 11658900736126495391772) (lf 8265096210403906191418) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 15772459235) (lf 96767358402586) (lf 15772459235) (lf 15772459235)) (lf 8658067521))) (node (node (node (lf 13691486349) (lf 3440961) (lf 13691486349) (lf 13691486349)) (node (lf 128105521160357) (lf 6346391615862070296604) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794255) (lf 1112518860265586708) (lf 1794255) (lf 1794255)) (node (lf 2056427) (lf 1044943972181000260) (lf 2056427) (lf 2056427))) (node (node (lf 14429642887) (lf 3539321) (lf 14429642887) (lf 14429642887)) (node (lf 26941189365801) (lf 8265096193911231774748) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553853078) (lf 7305604284502109274124) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1859763)) (node (node (lf 990879889489084564) (lf 1026927928699289640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1515577) (lf 6862999537914772619308) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 8707754993589701623822) (lf 69825498701911) (lf 69825498701911)) (lf 8389501021)) (node (node (lf 2617548835) (lf 138551888470140) (lf 2617548835) (lf 2617548835)) (node (lf 12953575599) (lf 9298194946625347829824) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644005) (lf 738678304382681120) (lf 134705812644005) (lf 134705812644005)) (lf 1157564759124410560)))) (node (node (node (node (lf 286727) (lf 3457297) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 1117018065000661092) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695649) (lf 9298167936022699835476) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 8191345248612301635616) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3211609) (lf 1812111379) (lf 1812111379)) (node (lf 26941055082509) (lf 9371702679952213475356) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 974916) (lf 5302181903) (lf 5302181903)) (node (lf 1957999) (lf 129757136912476) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897477251082) (lf 1008913529116033048) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864788446912544936) (lf 8412490003615593103390) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087635) (lf 1062926485121695756) (lf 6376087635) (lf 6376087635)) (lf 16980549813)) (node (node (lf 122608365609119) (lf 109964250431534) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341787) (lf 9150539918246993887276) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161194654) (lf 738671707312914452) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 115457138711701987074490430))) (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 6641602569237720039448) (lf 6912598055) (lf 6912598055)) (node (lf 11953940561512599404548) (lf 806229005090111500) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8121032745) (lf 122056797306916) (lf 8121032745) (lf 8121032745))) (node (node (lf 83418980840616371656237074) (lf 3342687) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 130304007577765) (lf 8412499009715336232988) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 15839158380) (lf 14698569875) (lf 14698569875)) (lf 8657952877)) (node (node (lf 51129505521691) (lf 1008913529384468508) (lf 51129505521691) (lf 51129505521691)) (node (lf 3557072917) (lf 7822257249148155150376) (lf 3557072917) (lf 3557072917)) (node (lf 68725987057749) (lf 8781713105571002810380) (lf 68725987057749) (lf 68725987057749)) (lf 141303956283625)) (node (node (lf 2214846493) (lf 1035935128759353396) (lf 2214846493) (lf 2214846493)) (node (lf 4362510381) (lf 9298023803242437673012) (lf 4362510381) (lf 4362510381)) (node (lf 123710025212065) (lf 8560280123490093989908) (lf 123710025212065) (lf 123710025212065)) (lf 8658083965))) (node (node (node (lf 13423018118) (lf 3408183) (lf 13423018118) (lf 13423018118)) (node (lf 10920940896786848227366) (lf 7896161310237346398232) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 647245) (lf 9529876494) (lf 647245) (lf 647245)) (node (lf 1925227) (lf 120958090969136) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519273109) (lf 3539313) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105015240155279) (lf 8265006121918684200988) (lf 105015240155279) (lf 105015240155279)) (node (lf 134155184283796) (lf 9445372553860781031436) (lf 134155184283796) (lf 134155184283796)) (lf 2056437)) (node (node (lf 6241361933) (lf 1035935127282958366) (lf 6241361933) (lf 6241361933)) (node (lf 1515671) (lf 9298113868637915480104) (lf 1515671) (lf 1515671)) (node (lf 123709890928797) (lf 8560027918612425900046) (lf 123709890928797) (lf 123709890928797)) (lf 17114816747)) (node (node (lf 123708011454623) (lf 963877535526600768) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 9150611983537613340730) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 108861986488346) (lf 1876069) (lf 1876069)) (lf 8657838145))) (node (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 15637815465) (lf 7895918118056491204636) (lf 15637815465) (lf 15637815465)) (node (lf 1925339) (lf 12013797408) (lf 1925339) (lf 1925339)) (node (lf 8389501029) (lf 15838576708) (lf 8389501029) (lf 8389501029))) (node (node (lf 1677910037) (lf 3416479) (lf 1677910037) (lf 1677910037)) (node (lf 3288719401) (lf 9371900838335818137628) (lf 3288719401) (lf 3288719401)) (node (lf 5839167513) (lf 8559982881516640485388) (lf 5839167513) (lf 5839167513)) (lf 8389599349)) (node (node (lf 1302559) (lf 1144021519011135528) (lf 1302559) (lf 1302559)) (node (lf 8120639541) (lf 8264952087519248678956) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 129751902421006) (lf 69825364418591) (lf 69825364418591)) (lf 139105067180253)) (node (node (lf 15235063971) (lf 1026937276360065108) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 963886881912307796) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 792721499911225376) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 1157563659344150720)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 1135033563021803622) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231119008) (lf 9150593984532266614870) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266164902) (lf 8707908125872637149216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403094675) (lf 3490139) (lf 10403094675) (lf 10403094675)) (node (lf 59926672416781) (lf 7822194192156302082076) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 135805256138820) (lf 14966972615) (lf 14966972615)) (node (lf 8523735087) (lf 129757271130206) (lf 8523735087) (lf 8523735087))) (node (node (lf 102814874558611) (lf 1135014318682636312) (lf 102814874558611) (lf 102814874558611)) (node (lf 105564995961000) (lf 1026930676807270430) (lf 105564995961000) (lf 105564995961000)) (node (lf 14967087323) (lf 120955675049996) (lf 14967087323) (lf 14967087323)) (lf 9298276040562678857908)) (node (node (lf 122606218076303) (lf 1026927929101942830) (lf 122606218076303) (lf 122606218076303)) (node (lf 16845856923) (lf 9298167914032467279916) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 8117360107336654782484) (lf 1843297) (lf 1843297)) (lf 141304358887647))) (node (node (node (lf 1237127) (lf 3408169) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 9150359763266782461976) (lf 15503532199) (lf 15503532199)) (node (lf 56630687948871) (lf 12013633548) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915977) (lf 140748495257636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 9371729701549977747484) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 17181335680) (lf 6241820741) (lf 6241820741)) (lf 8657952817)) (node (node (lf 1946378253) (lf 1135014318951071772) (lf 1946378253) (lf 1946378253)) (node (lf 134702322458773) (lf 9150422822457658785832) (lf 134702322458773) (lf 134702322458773)) (node (lf 105181121531399715726983244) (lf 81373390077966) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 1153058410315284664)) (node (node (lf 2214830105) (lf 878307492936286266) (lf 2214830105) (lf 2214830105)) (node (lf 8389140525) (lf 8412670159695316156468) (lf 8389140525) (lf 8389140525)) (node (lf 123709958095008) (lf 6051252716781923729434) (lf 123709958095008) (lf 123709958095008)) (lf 70927023808577))) (node (node (node (lf 106507) (lf 3359035) (lf 106507) (lf 106507)) (node (lf 128104447402149) (lf 8265105198911463276568) (lf 128104447402149) (lf 128104447402149)) (node (lf 647179) (lf 1112510063769780238) (lf 647179) (lf 647179)) (node (lf 16040960235) (lf 130853695766576) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 3506547) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 963880281889751068) (lf 16040452263) (lf 16040452263)) (node (lf 5839052823) (lf 666609715228344332) (lf 5839052823) (lf 5839052823)) (lf 2056439)) (node (node (lf 86322065875085) (lf 878296496611885096) (lf 86322065875085) (lf 86322065875085)) (node (lf 1466519) (lf 9150593959243499175976) (lf 1466519) (lf 1466519)) (node (lf 139103053652125) (lf 8191147080333092323342) (lf 139103053652125) (lf 139103053652125)) (lf 16846119099)) (node (node (lf 123708011454617) (lf 1116999922857476160) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523358271) (lf 9298113881832055013440) (lf 8523358271) (lf 8523358271)) (node (lf 57731139018789) (lf 129752707727386) (lf 57731139018789) (lf 57731139018789)) (lf 141304358969569))) (node (node (node (lf 113260302033030) (lf 3342661) (lf 113260302033030) (lf 113260302033030)) (node (lf 12550791341) (lf 9297870667660967264284) (lf 12550791341) (lf 12550791341)) (node (lf 7315497029) (lf 1112511164489383968) (lf 7315497029) (lf 7315497029)) (node (lf 110016824868412175078228012) (lf 1153043558988234820) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 88520954929301) (lf 3441023) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416605737) (lf 9150593952646429409308) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967253) (lf 8117288045344570212364) (lf 8120967253) (lf 8120967253)) (lf 8389566565)) (node (node (lf 52229017165839) (lf 878307491996762156) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639529) (lf 9297996777246626889772) (lf 8120639529) (lf 8120639529)) (node (lf 123710025162959) (lf 9445723835731228196878) (lf 123710025162959) (lf 123710025162959)) (lf 139104664527069)) (node (node (lf 55528894275619) (lf 1144030866671910996) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325151) (lf 1117009269243183188) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 8191147090228696973344) (lf 61029942616135) (lf 61029942616135)) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3162395) (lf 1597587) (lf 1597587)) (node (lf 810742502202319010) (lf 1144052856904466556) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 565315) (lf 9298194964217533874272) (lf 565315) (lf 565315)) (node (lf 66527500755045) (lf 8117360116132747804708) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 3277149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234829) (lf 9150359765465805717532) (lf 7315234829) (lf 7315234829)) (node (lf 14966972559) (lf 16577511494) (lf 14966972559) (lf 14966972559)) (node (lf 140203773452463) (lf 130857453863016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981871590655615122) (lf 878296495806578716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417811) (lf 9298167906335885885470) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 130851279847436) (lf 14967070931) (lf 14967070931)) (lf 974935)) (node (node (lf 7010483411371519295630) (lf 1144021519413788718) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362559517) (lf 9298023799943902789678) (lf 4362559517) (lf 4362559517)) (node (lf 8657838175) (lf 1044916484390289428) (lf 8657838175) (lf 8657838175)) (lf 140203773386943))) (node (node (node (lf 11208351879) (lf 3359023) (lf 11208351879) (lf 11208351879)) (node (lf 15503581351) (lf 8264952076524132401176) (lf 15503581351) (lf 15503581351)) (node (lf 127007486189767) (lf 1112511163147206668) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899561) (lf 9445777891021384646692) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 99516339658901) (lf 3539307) (lf 99516339658901) (lf 99516339658901)) (node (lf 11142328850567662002190) (lf 9371756723147742019612) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 51132995510293) (lf 1112518865231642718) (lf 51132995510293) (lf 51132995510293)) (lf 8657903665)) (node (node (lf 2214830101) (lf 878297595452440606) (lf 2214830101) (lf 2214830101)) (node (lf 9002839869819446395028) (lf 9150449844055423057960) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105181121517887267174711324) (lf 8117261024846317568014) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 8523849851)) (node (node (lf 6509830169) (lf 1008913531397734458) (lf 6509830169) (lf 6509830169)) (node (lf 8389042205) (lf 9371954894725486215220) (lf 8389042205) (lf 8389042205)) (node (lf 6913040483) (lf 8560009910810986151962) (lf 6913040483) (lf 6913040483)) (lf 8658067577))) (node (node (node (lf 3020136461) (lf 3309885) (lf 3020136461) (lf 3020136461)) (node (lf 101716705222821) (lf 9298167903037351002136) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 1153057303823384590) (lf 1679555) (lf 1679555)) (node (lf 16040943843) (lf 8707854091473201627184) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546515) (lf 3408249) (lf 10671546515) (lf 10671546515)) (node (lf 131403384938639) (lf 1117002669220626460) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 8559955859918876213260) (lf 122609976533143) (lf 122609976533143)) (lf 2056419)) (node (node (lf 121506840682645) (lf 878307491728326696) (lf 121506840682645) (lf 121506840682645)) (node (lf 1368215) (lf 9150620980841263448104) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811278492) (lf 1062927584633323534) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8658067565)) (node (node (lf 1008911880453079196) (lf 123158725681248) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228243487) (lf 9150593972437638709312) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425509) (lf 8560280126788628873242) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751809))) (node (node (node (lf 2214715405) (lf 3260743) (lf 2214715405) (lf 2214715405)) (node (lf 15772115119) (lf 7084306414808068325404) (lf 15772115119) (lf 15772115119)) (node (lf 7315496973) (lf 16577232932) (lf 7315496973) (lf 7315496973)) (node (lf 130307497500845) (lf 120959567364166) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715631349909) (lf 878288798956634136) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362477609) (lf 9150611967044938924060) (lf 4362477609) (lf 4362477609)) (node (lf 1549291054145634328) (lf 90169349013516) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 7852564533)) (node (node (lf 88521357615255) (lf 1026927928967725100) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622837) (lf 9298023798844391161900) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 84672327663636) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609606910172)) (node (node (lf 55528894341157) (lf 1135024766928781398) (lf 55528894341157) (lf 55528894341157)) (node (lf 8657575969) (lf 1117015866312949856) (lf 8657575969) (lf 8657575969)) (node (lf 108203214755541699262988326) (lf 1062937480237973536) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293453))))) (node (node (node (node (node (lf 155653) (lf 3260687) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1135030264486920288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744801) (lf 9150548947436481200212) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608413863) (lf 129753110380576) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 149536802865164) (lf 3342667) (lf 149536802865164) (lf 149536802865164)) (node (lf 128655344124066) (lf 8486258964412544385052) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695823) (lf 1112519961656279088) (lf 1695823) (lf 1695823)) (node (lf 1135037413930401964) (lf 140750776959046) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 32437673631771) (lf 109964250251288) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783085) (lf 9298275991627431346204) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869907) (lf 8707655913298387664908) (lf 6241869907) (lf 6241869907)) (lf 16712114357)) (node (node (lf 122606352326807) (lf 878300895061114926) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622825) (lf 1144024268058640428) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 8117288049742616723476) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634747998))) (node (node (node (lf 4630618117) (lf 3326235) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8264852997332330070040) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 9372063007504822370404) (lf 1859779) (lf 1859779)) (node (lf 8121032805) (lf 1062939679261229092) (lf 8121032805) (lf 8121032805))) (node (node (lf 46732801187861) (lf 3244383) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 7822203199355556839452) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 16577708126) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712428351662) (lf 9445732885811436437596) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 18143888236565) (lf 109964250284060) (lf 18143888236565) (lf 18143888236565)) (node (lf 1482805) (lf 8264925063722461151272) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 8707908114877520871436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2039929)) (node (node (lf 8191210140077751713934) (lf 963877534721294388) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3959791645) (lf 9297996781644673400884) (lf 3959791645) (lf 3959791645)) (node (lf 70925010313249) (lf 129752305074196) (lf 70925010313249) (lf 70925010313249)) (lf 9408965512754617893054))) (node (node (node (lf 13490135175) (lf 3391797) (lf 13490135175) (lf 13490135175)) (node (lf 89464347826477860678582308) (lf 963880281621315608) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486466157489704943750) (lf 1112470481350590478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1049465172316979368) (lf 1071953475719954480) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 954848893111279762) (lf 3441009) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040468655) (lf 9150422815860589019164) (lf 16040468655) (lf 16040468655)) (node (lf 120960574963860) (lf 78074720927756) (lf 120960574963860) (lf 120960574963860)) (lf 958563)) (node (node (lf 1946329101) (lf 963877533244899358) (lf 1946329101) (lf 1946329101)) (node (lf 1515699) (lf 7896161319033439420456) (lf 1515699) (lf 1515699)) (node (lf 139103053766813) (lf 738668408778031118) (lf 139103053766813) (lf 139103053766813)) (lf 16980599019)) (node (node (lf 123705863954589) (lf 1144021520219095098) (lf 123705863954589) (lf 123705863954589)) (node (lf 11658900736126495326236) (lf 9298113878533520130106) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 15369789603) (lf 8117360110635189665818) (lf 15369789603) (lf 15369789603)) (lf 8658034785))) (node (node (node (lf 13691617421) (lf 3522881) (lf 13691617421) (lf 13691617421)) (node (lf 15637749925) (lf 6420178592157042720796) (lf 15637749925) (lf 15637749925)) (node (lf 1925327) (lf 1112516661644951578) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 14764703812) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622125) (lf 8412670146501176623132) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 84671790792716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1728691)) (node (node (lf 990879889489084556) (lf 1035935127954047016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543157) (lf 7084360466799689891884) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 120955809267726) (lf 53332690001951) (lf 53332690001951)) (lf 114852675792889672658419804)) (node (node (lf 6644080675) (lf 139651400097918) (lf 6644080675) (lf 6644080675)) (node (lf 12953575583) (lf 9298276011418640646208) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 90170691190816) (lf 134706081079461) (lf 134706081079461)) (lf 9482770506747171569856)))) (node (node (node (node (lf 286739) (lf 3522835) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 1135032463510175844) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197630113) (lf 9298185950421209350228) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394310) (lf 8560280130087163756576) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5570207763) (lf 3227993) (lf 5570207763) (lf 5570207763)) (node (lf 59926672416805) (lf 6420241642551826022428) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 2023492) (lf 7449862223) (lf 7449862223)) (node (lf 7449960551) (lf 130856648556636) (lf 7449960551) (lf 7449960551))) (node (node (lf 85232590957988797898440714) (lf 1026927927625547800) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864788446912544936) (lf 7084360459103108497438) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255168603) (lf 108861046964236) (lf 8255168603) (lf 8255168603)) (lf 16443547861)) (node (node (lf 87421577519247) (lf 954870335063883822) (lf 87421577519247) (lf 87421577519247)) (node (lf 8254873627) (lf 9298113870836938735660) (lf 8254873627) (lf 8254873627)) (node (lf 9371954918371161129118) (lf 90169885884436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358985967))) (node (node (node (lf 1105927) (lf 3227941) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 7822194189957278826520) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 1112473779751305228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835916005) (lf 127554355527716) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840614172431630340) (lf 3514795) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 130304007577741) (lf 8486285986010308657180) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 16577822828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7449976881)) (node (node (lf 15944730714125) (lf 1026927927893983260) (lf 15944730714125) (lf 15944730714125)) (node (lf 64324987297813) (lf 8264979106917989695528) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555767837) (lf 5682263785514463297550) (lf 53332555767837) (lf 53332555767837)) (lf 141303956185273)) (node (node (lf 2214846489) (lf 1116999922052169780) (lf 2214846489) (lf 2214846489)) (node (lf 4362510365) (lf 1008916279774150708) (lf 4362510365) (lf 4362510365)) (node (lf 141302345490593) (lf 8707854076080038838292) (lf 141302345490593) (lf 141302345490593)) (lf 70927023841377))) (node (node (node (lf 13423149190) (lf 3424567) (lf 13423149190) (lf 13423149190)) (node (lf 10920940896786848227364) (lf 8265096191712208519192) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 745549) (lf 12013649934) (lf 745549) (lf 745549)) (node (lf 7449976939) (lf 122057602613296) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3391859) (lf 2080579607) (lf 2080579607)) (node (lf 131404458762415) (lf 8486367050803601473564) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 5682263784414951669772) (lf 1761367) (lf 1761367)) (lf 2007267)) (node (node (lf 88521223397525) (lf 1116999920575774750) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023609) (lf 8265105207707556298792) (lf 2023609) (lf 2023609)) (node (lf 139103322218653) (lf 8707601871202370748430) (lf 139103322218653) (lf 139103322218653)) (lf 17114816731)) (node (node (lf 106113677893785) (lf 1008913531800387648) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 9298194943326812946490) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520101) (lf 120956614574106) (lf 59930162520101) (lf 59930162520101)) (lf 141304359002361))) (node (node (node (lf 3154370575) (lf 3227973) (lf 3154370575) (lf 3154370575)) (node (lf 15637881001) (lf 8264852999531353325596) (lf 15637881001) (lf 15637881001)) (node (lf 1053962173398220994) (lf 10738393120) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7315693613) (lf 15972810820) (lf 7315693613) (lf 7315693613))) (node (node (lf 31338296188949) (lf 3359103) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362477615) (lf 8265105201110486532124) (lf 4362477615) (lf 4362477615)) (node (lf 8120967255) (lf 720652910756888588) (lf 8120967255) (lf 8120967255)) (lf 8121131109)) (node (node (lf 18144022454287) (lf 878297596391964716) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 8412526040109193527340) (lf 4362543145) (lf 4362543145)) (node (lf 105784551419033653416149022) (lf 130851414065166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719085)) (node (node (lf 1368227) (lf 1035944475614822484) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 1008922878186094676) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 7305703374689027883040) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 1144040762276560998) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231053472) (lf 9298167937122211463254) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9076870067985174806694) (lf 8781713116566119088160) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161191059) (lf 3178845) (lf 14161191059) (lf 14161191059)) (node (lf 3020201997) (lf 7895981168451274506268) (lf 3020201997) (lf 3020201997)) (node (lf 16040714439) (lf 129754385449028) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 130856782774366) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102815008776339) (lf 1144021517937393688) (lf 102815008776339) (lf 102815008776339)) (node (lf 105564995944616) (lf 1035937876062027806) (lf 105564995944616) (lf 105564995944616)) (node (lf 14832853203) (lf 122055186694156) (lf 14832853203) (lf 14832853203)) (lf 991351)) (node (node (lf 122608365592731) (lf 1035935128356700206) (lf 122608365592731) (lf 122608365592731)) (node (lf 1126004372998078618) (lf 9371954890327439704108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338141) (lf 9932668948) (lf 6510338141) (lf 6510338141)) (lf 141304358887615))) (node (node (node (lf 1368199) (lf 3424553) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 9297933715856727310360) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504854511682) (lf 9396215820) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835915945) (lf 8707854084876131860516) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516071190675) (lf 3359079) (lf 99516071190675) (lf 99516071190675)) (node (lf 61026184060943) (lf 7084360458003596869660) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820693) (lf 17181892736) (lf 6241820693) (lf 6241820693)) (lf 8657936489)) (node (node (lf 51129237069837) (lf 1144021518205829148) (lf 51129237069837) (lf 51129237069837)) (node (lf 828761849185206420) (lf 9297996775047603634216) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 105180088500219139439820828) (lf 8117234003248553295886) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 1121531563521933496)) (node (node (lf 4362346525) (lf 109964250529850) (lf 4362346525) (lf 4362346525)) (node (lf 8389140509) (lf 9371900851529957670964) (lf 8389140509) (lf 8389140509)) (node (lf 1153045214564941984) (lf 720660607338283034) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 8658083937))) (node (node (node (lf 122891) (lf 3391803) (lf 122891) (lf 122891)) (node (lf 11879653543) (lf 9150548914451132366872) (lf 11879653543) (lf 11879653543)) (node (lf 876635) (lf 1112511163281424398) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 140749300564016) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671562903) (lf 3539315) (lf 10671562903) (lf 10671562903)) (node (lf 12819226767) (lf 1008916278163537948) (lf 12819226767) (lf 12819226767)) (node (lf 103367511432038389123694614) (lf 7305577262904345001996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2023651)) (node (node (lf 121506572230805) (lf 878297596123529256) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564839) (lf 9298167911833444024360) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344076) (lf 8781442890692871716878) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9372081034554964132026)) (node (node (lf 864779649745649816) (lf 1135014321366990912) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4228341807) (lf 9150548936441364922432) (lf 4228341807) (lf 4228341807)) (node (lf 59930162274341) (lf 130852219371546) (lf 59930162274341) (lf 59930162274341)) (lf 141304358969537))) (node (node (node (lf 113261375774854) (lf 3162439) (lf 113261375774854) (lf 113261375774854)) (node (lf 15772016813) (lf 9371657643955939688476) (lf 15772016813) (lf 15772016813)) (node (lf 5167947789) (lf 1112516662047604768) (lf 5167947789) (lf 5167947789)) (node (lf 139104127639725) (lf 1062977062656868420) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893333) (lf 3473791) (lf 10268893333) (lf 10268893333)) (node (lf 3288703017) (lf 9298167905236374257692) (lf 3288703017) (lf 3288703017)) (node (lf 6510256153) (lf 8560009903114404757516) (lf 6510256153) (lf 6510256153)) (lf 8389566549)) (node (node (lf 17044242358287) (lf 109964250415148) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953526453) (lf 7896071249239915102252) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862871) (lf 8707908115977032499214) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345131228)) (node (node (lf 29140078370853) (lf 1008923977362178134) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 1008923977697722454) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 10737975328) (lf 61029808365639) (lf 61029808365639)) (lf 3178765)))) (node (node (node (node (lf 1597603) (lf 3195163) (lf 1597603) (lf 1597603)) (node (lf 1026915284316102818) (lf 6641530511643681980440) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 581699) (lf 9298276029010826690656) (lf 581699) (lf 581699)) (node (lf 57731273498665) (lf 8707655926492527198244) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1220629) (lf 3293533) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 9297933718055750565916) (lf 11879686309) (lf 11879686309)) (node (lf 16040714383) (lf 14764703795) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712696983758) (lf 140753058660456) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 981886983952629915) (lf 878297595318222876) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482931) (lf 9371954882630858309662) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 140746884644876) (lf 16846151899) (lf 16846151899)) (lf 2040055)) (node (node (lf 8191075032088930599054) (lf 878304193998700596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389140539) (lf 954873083842953262) (lf 8389140539) (lf 8389140539)) (node (lf 6510338081) (lf 108861583835156) (lf 6510338081) (lf 6510338081)) (lf 9445881521099734106334))) (node (node (node (lf 13355835527) (lf 3440943) (lf 13355835527) (lf 13355835527)) (node (lf 15503515783) (lf 8264979098121896673304) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 1112516660705427468) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474212521) (lf 11811717168) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108525703317) (lf 3244397) (lf 117108525703317) (lf 117108525703317)) (node (lf 91277957943850287122137102) (lf 900822190524940316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 1112518865902731368) (lf 64327135043605) (lf 64327135043605)) (lf 13577380159482921549872)) (node (node (lf 51129505521685) (lf 878300893987373086) (lf 51129505521685) (lf 51129505521685)) (node (lf 1098977826827436180) (lf 954873083440300072) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 105181121531399715324264476) (lf 9445426598155821203470) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 8389615723)) (node (node (lf 6510092321) (lf 1026927929907249210) (lf 6510092321) (lf 6510092321)) (node (lf 8388976669) (lf 9150611980239078457396) (lf 8388976669) (lf 8388976669)) (node (lf 7181475939) (lf 8707583863400931000346) (lf 7181475939) (lf 7181475939)) (lf 70926889590881))) (node (node (node (lf 81000834017453136196747268) (lf 3326269) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879653541) (lf 9371954879332323426328) (lf 11879653541) (lf 11879653541)) (node (lf 1794253) (lf 12013699092) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 8781695110963702595632) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642899) (lf 3424633) (lf 14429642899) (lf 14429642899)) (node (lf 131404458745999) (lf 1135017067730141212) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951430) (lf 5903651734897633214476) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056403)) (node (node (lf 121506840682637) (lf 954870334661230632) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023591) (lf 7084333445201925619756) (lf 2023591) (lf 2023591)) (node (lf 9298154428528259072156) (lf 1152999578522910734) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8658067549)) (node (node (lf 1008911880453079192) (lf 125357748936804) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341871) (lf 9298167925027583557696) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 8707854079378573721626) (lf 130307497681061) (lf 130307497681061)) (lf 141304224555201))) (node (node (node (lf 3288457229) (lf 3342663) (lf 3288457229) (lf 3288457229)) (node (lf 102266259734690) (lf 900812294920142876) (lf 102266259734690) (lf 102266259734690)) (node (lf 15906611405) (lf 98418102403120) (lf 15906611405) (lf 15906611405)) (node (lf 139104127393965) (lf 122059079008326) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12416393365) (lf 878294296514854936) (lf 12416393365) (lf 12416393365)) (node (lf 4362477609) (lf 9298185919634883772444) (lf 4362477609) (lf 4362477609)) (node (lf 1549304248956272664) (lf 8707601870102859120652) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 7852433461)) (node (node (lf 88521357615247) (lf 1035935128222482476) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526441) (lf 954873083708735532) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612375) (lf 8117261028144852451348) (lf 140202699612375) (lf 140202699612375)) (lf 1139548161054703836)) (node (node (lf 88253503491431971867082756) (lf 1144031966183538774) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862469153) (lf 1035953272043389028) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777123) (lf 108862389141536) (lf 131407277777123) (lf 131407277777123)) (lf 3326221))))) (node (node (node (node (node (lf 286725) (lf 3326223) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608580) (lf 1144037463741677664) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115288670369) (lf 8412724220483030745172) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 130852622024736) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 9150341751067296202780) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 557107) (lf 6375989319) (lf 6375989319)) (node (lf 9298226494919463764140) (lf 122060555403356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 50031738740763) (lf 954870333587488792) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783081) (lf 9372062967922403770396) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255152219) (lf 9395798028) (lf 8255152219) (lf 8255152219)) (lf 16980549861)) (node (node (lf 105014166282383) (lf 878304193596047406) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622809) (lf 8265096202707324796972) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194702) (lf 8560009907512451268628) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 115457138711704186634747966))) (node (node (node (lf 2483200005) (lf 3211553) (lf 2483200005) (lf 2483200005)) (node (lf 3154452519) (lf 9297870665461944008728) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565911115702338) (lf 9372081032898448162936) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047258153) (lf 108862657576996) (lf 7047258153) (lf 7047258153))) (node (node (lf 83417800140907063963435012) (lf 3277151) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218125) (lf 7895990175650529263644) (lf 15906218125) (lf 15906218125)) (node (lf 14698602707) (lf 15570722920) (lf 14698602707) (lf 14698602707)) (node (lf 9372022478413690945710) (lf 9445804944504986124382) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236557) (lf 954870333855924252) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639461) (lf 7896017203845363302440) (lf 3825639461) (lf 3825639461)) (node (lf 1810525) (lf 8781695091172493295628) (lf 1810525) (lf 1810525)) (lf 8658034793)) (node (node (lf 1318945) (lf 1008913530995081268) (lf 1318945) (lf 1318945)) (node (lf 8389091373) (lf 7896071253637961613364) (lf 8389091373) (lf 8389091373)) (node (lf 8657838113) (lf 130851816718356) (lf 8657838113) (lf 8657838113)) (lf 2105473))) (node (node (node (lf 13490266265) (lf 3473717) (lf 13490266265) (lf 13490266265)) (node (lf 10920940892388331929636) (lf 1008916277895102488) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15638012103) (lf 806234502782550030) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129196200) (lf 108863462883376) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 954862087250813074) (lf 3457393) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 97318524477583) (lf 9297996768450533867548) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154714497172) (lf 8559928838321111941132) (lf 134154714497172) (lf 134154714497172)) (lf 111830139851395718072385586)) (node (node (lf 51129237020685) (lf 1008913529518686238) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 8265096200508301541416) (lf 1564857) (lf 1564857)) (node (lf 123709890928845) (lf 90169483231246) (lf 123709890928845) (lf 123709890928845)) (lf 16980599003)) (node (node (lf 106113677910169) (lf 109964250579008) (lf 106113677910169) (lf 106113677910169)) (node (lf 11658900732827557789724) (lf 9298167921729048674362) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 15504007331) (lf 10335322138) (lf 15504007331) (lf 15504007331)) (lf 8658034753))) (node (node (node (lf 112161730035853) (lf 3547567) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416589993) (lf 900806797361922076) (lf 12416589993) (lf 12416589993)) (node (lf 1794243) (lf 1112518860668239898) (lf 1794243) (lf 1794243)) (node (lf 7315742821) (lf 14898937924) (lf 7315742821) (lf 7315742821))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 9150539909450900865052) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272597) (lf 8117261023746805940236) (lf 6510272597) (lf 6510272597)) (lf 9224480056518695862450)) (node (node (lf 990878240020267148) (lf 1116999921246863400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825639465) (lf 900818893063749676) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 122055320911886) (lf 69825498701855) (lf 69825498701855)) (lf 141304224768237)) (node (node (lf 11208532131) (lf 963886881576763476) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 9372062987713613070400) (lf 17114341567) (lf 17114341567)) (node (lf 1099008067021611234) (lf 8117306070738196004896) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 1157564759124213952)))) (node (node (node (node (lf 548883) (lf 3178773) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 1144039662764933220) (lf 125905692565667) (lf 125905692565667)) (node (lf 869299194036617376) (lf 9298276022413756923988) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266394278) (lf 8707854082677108604960) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 82814444134824463330082835) (lf 3277145) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288702989) (lf 6641602571436743295004) (lf 3288702989) (lf 3288702989)) (node (lf 6375989263) (lf 135804450734148) (lf 6375989263) (lf 6375989263)) (node (lf 8523735143) (lf 140752253354076) (lf 8523735143) (lf 8523735143))) (node (node (lf 102815008792731) (lf 1035935126880305176) (lf 102815008792731) (lf 102815008792731)) (node (lf 97318457409704) (lf 7084387480700872769566) (lf 97318457409704) (lf 97318457409704)) (node (lf 6376087579) (lf 8191246158425383026700) (lf 6376087579) (lf 6376087579)) (lf 16443547829)) (node (node (lf 122606218076311) (lf 963877534318641198) (lf 122606218076311) (lf 122606218076311)) (node (lf 11585104751532957909018) (lf 8412724198492798189612) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918370892693662) (lf 792714902841458708) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358985951))) (node (node (node (lf 4764852231) (lf 3309861) (lf 4764852231) (lf 4764852231)) (node (lf 11745435815) (lf 8264916047727113371672) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115943859833552900) (lf 1112477078286237708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608659657) (lf 129753378816036) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83418980840616371454885892) (lf 3162467) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130303739076749) (lf 9150368772665060474908) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 15973376110) (lf 1744981) (lf 1744981)) (lf 8657952873)) (node (node (lf 1946378261) (lf 1035935127148740636) (lf 1946378261) (lf 1946378261)) (node (lf 93091568007182266614972436) (lf 8412553059507934543912) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725987057693) (lf 6051198666989325418510) (lf 68725987057693) (lf 68725987057693)) (lf 1153058410315284712)) (node (node (lf 4362346527) (lf 1135014320561684532) (lf 4362346527) (lf 4362346527)) (node (lf 8389140533) (lf 1035937877538422836) (lf 8389140533) (lf 8389140533)) (node (lf 141302345474209) (lf 9445732846229017837588) (lf 141302345474209) (lf 141302345474209)) (lf 8658083961))) (node (node (node (lf 109962438312070) (lf 3473719) (lf 109962438312070) (lf 109962438312070)) (node (lf 97318121824421) (lf 9150539907251877609496) (lf 97318121824421) (lf 97318121824421)) (node (lf 876621) (lf 9530433550) (lf 876621) (lf 876621)) (node (lf 8255299691) (lf 127555160834096) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838675991) (lf 3424627) (lf 5838675991) (lf 5838675991)) (node (lf 131403519221903) (lf 9298023790048298139676) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151175) (lf 5903624713299868942348) (lf 5839151175) (lf 5839151175)) (lf 2007251)) (node (node (lf 88521223397517) (lf 1135014319085289502) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 9150548923247225389096) (lf 1564851) (lf 1564851)) (node (lf 139103053717709) (lf 96766553096206) (lf 139103053717709) (lf 139103053717709)) (lf 17114816699)) (node (node (lf 123705863938201) (lf 1026927930309902400) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592303) (lf 9298276008120105762874) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971973) (lf 122056126218266) (lf 59930430971973) (lf 59930430971973)) (lf 141304359002337))) (node (node (node (lf 81605370723245044522893318) (lf 3260741) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8560118009301034123428) (lf 8412426952121298173980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 16577200160) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 17180917828) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797333) (lf 3383707) (lf 2214797333) (lf 2214797333)) (node (lf 4362477615) (lf 9371909845535072895004) (lf 4362477615) (lf 4362477615)) (node (lf 6510272537) (lf 7305631306099873546252) (lf 6510272537) (lf 6510272537)) (lf 8121131093)) (node (node (lf 52229017165851) (lf 878300894926897196) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543129) (lf 9297969755648862617644) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664121374) (lf 140747018862606) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224719069)) (node (node (lf 1859747) (lf 1117009268907638868) (lf 1859747) (lf 1859747)) (node (lf 12819226783) (lf 1026937276695609428) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 96767761055776) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 1135043458626453624) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933327044768) (lf 9150611998930776129622) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1908841) (lf 792723698934480932) (lf 1908841) (lf 1908841))) (node (node (lf 10403111059) (lf 3195229) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 8264916049926136627228) (lf 7315234853) (lf 7315234853)) (node (lf 13893165199) (lf 135805658841156) (lf 13893165199) (lf 13893165199)) (node (lf 131407411994799) (lf 140752387571806) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073901723) (lf 878288799225069596) (lf 120409073901723) (lf 120409073901723)) (node (lf 434227) (lf 8265096195010743402526) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 127552744914956) (lf 16846135515) (lf 16846135515)) (lf 1040503)) (node (node (lf 122606218043535) (lf 1116999921649516590) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362559541) (lf 9372062976718496792620) (lf 4362559541) (lf 4362559541)) (node (lf 70925010329693) (lf 990873288056537108) (lf 70925010329693) (lf 70925010329693)) (lf 141304358756543))) (node (node (node (lf 1630343) (lf 3457321) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 8264925054926368129048) (lf 15503515811) (lf 15503515811)) (node (lf 12027664488512300269574) (lf 16577036300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608430249) (lf 8707863092075386617892) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516339626131) (lf 3408231) (lf 99516339626131) (lf 99516339626131)) (node (lf 11142112670088899641358) (lf 900818891990007836) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5704818709) (lf 1112516666074136668) (lf 5704818709) (lf 5704818709)) (lf 7315726385)) (node (node (lf 6241361947) (lf 878294296917508126) (lf 6241361947) (lf 6241361947)) (node (lf 1098979476296319140) (lf 7822284270745919422504) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105181121531399715726983196) (lf 6493947546356924235790) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 1153058410315186360)) (node (node (lf 6509830173) (lf 954870335869190202) (lf 6509830173) (lf 6509830173)) (node (lf 3557138461) (lf 8265105214304626065460) (lf 3557138461) (lf 3557138461)) (node (lf 140752589668512) (lf 87971265249306) (lf 140752589668512) (lf 140752589668512)) (lf 8658083905))) (node (node (node (lf 221195) (lf 3178813) (lf 221195) (lf 221195)) (node (lf 128104984289447) (lf 8412724187497681911832) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291233317385855844362) (lf 1112516660839645198) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16846266603) (lf 8191345257408394657840) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893319) (lf 3252619) (lf 10268893319) (lf 10268893319)) (node (lf 16040583343) (lf 1026930676673052700) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631495) (lf 81373255860236) (lf 122609976631495) (lf 122609976631495)) (lf 2023635)) (node (node (lf 121506572230797) (lf 878300894658461736) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564823) (lf 8486529186987256873000) (lf 1564823) (lf 1564823)) (node (lf 8265136760400524181660) (lf 9530015758) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2072701)) (node (node (lf 1008894837821505688) (lf 1144021520621748288) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228341791) (lf 9298122889031309770816) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 140747824168986) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358772929))) (node (node (node (lf 113261375897743) (lf 3211591) (lf 113261375897743) (lf 113261375897743)) (node (lf 12550774947) (lf 6420223628153316507676) (lf 12550774947) (lf 12550774947)) (node (lf 7315628109) (lf 1112518861070893088) (lf 7315628109) (lf 7315628109)) (node (lf 139104127590605) (lf 1071984262045827140) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805780631) (lf 3539327) (lf 10805780631) (lf 10805780631)) (node (lf 4362477613) (lf 9371954881531346681884) (lf 4362477613) (lf 4362477613)) (node (lf 8120868889) (lf 6493992581253686394892) (lf 8120868889) (lf 8120868889)) (lf 8389566517)) (node (node (lf 52228882915351) (lf 954870334929666092) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416622761) (lf 8265006130714777223212) (lf 12416622761) (lf 12416622761)) (node (lf 123710025162911) (lf 8781713106670514438158) (lf 123710025162911) (lf 123710025162911)) (lf 1153060609606975724)) (node (node (lf 55528357437477) (lf 1026938375871692886) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362477601) (lf 1035945575461994582) (lf 4362477601) (lf 4362477601)) (node (lf 61029808136231) (lf 990879885126303776) (lf 61029808136231) (lf 61029808136231)) (lf 3244301)))) (node (node (node (node (lf 106663500726406) (lf 3244315) (lf 106663500726406) (lf 106663500726406)) (node (lf 1026919682362613922) (lf 7822122132363240767512) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 811075) (lf 9372063005305799114848) (lf 811075) (lf 811075)) (node (lf 8121032807) (lf 8781442902787499622436) (lf 8121032807) (lf 8121032807))) (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686285) (lf 9371720694350722990108) (lf 11879686285) (lf 11879686285)) (node (lf 1071978770998018190) (lf 14765416540) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1144045712696983726) (lf 130857722298476) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981886983818403986) (lf 878300893853155356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1532083) (lf 7084324435803647606824) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 8191345237617185357836) (lf 14967070875) (lf 14967070875)) (lf 2089207)) (node (node (lf 8191210140627843104918) (lf 878307492533633076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3959857197) (lf 1026930677881012270) (lf 3959857197) (lf 3959857197)) (node (lf 70925010329633) (lf 120956211920916) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099734106302))) (node (node (node (lf 13355901063) (lf 3457327) (lf 13355901063) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 8265006119719660945432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 1112518859728715788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835670185) (lf 990888681219326000) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136316053) (lf 3309933) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 7822257242551085383708) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785941) (lf 1112519965414375528) (lf 121510330785941) (lf 121510330785941)) (lf 1657395038999347248)) (node (node (lf 2214830093) (lf 878307491057238046) (lf 2214830093) (lf 2214830093)) (node (lf 466983) (lf 1026930677478359080) (lf 466983) (lf 466983)) (node (lf 123709890978005) (lf 6051252710184853962766) (lf 123709890978005) (lf 123709890978005)) (lf 8389615675)) (node (node (lf 87046201075363972919820312) (lf 1035935129162006586) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 11658630516849915559964) (lf 8265006138411358617658) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 106993846205060452603936802) (lf 90170288537626) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70926889590849))) (node (node (node (lf 112711552966797) (lf 3350935) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104984289445) (lf 9150611964845915668504) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925325) (lf 16577101844) (lf 1925325) (lf 1925325)) (node (lf 1958123) (lf 8781713125362212110384) (lf 1958123) (lf 1958123))) (node (node (lf 10671546503) (lf 3449251) (lf 10671546503) (lf 10671546503)) (node (lf 8781505959783715618958) (lf 1144024266984898588) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108007568553951382) (lf 6493947545257412608012) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056371)) (node (node (lf 121506572181645) (lf 963877533915988008) (lf 121506572181645) (lf 121506572181645)) (node (lf 2023575) (lf 900815594528817196) (lf 2023575) (lf 2023575)) (node (lf 9298167940976408625308) (lf 108861181181966) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8389566573)) (node (node (lf 1008911880453062808) (lf 126457260564582) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341855) (lf 9371954901322555981888) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 9445804907121590779930) (lf 134706081112293) (lf 134706081112293)) (lf 141303956119745))) (node (node (node (lf 3288604687) (lf 3162443) (lf 3288604687) (lf 3288604687)) (node (lf 128654538801314) (lf 7822176177757792567324) (lf 128654538801314) (lf 128654538801314)) (node (lf 14832738445) (lf 135801497747504) (lf 14832738445) (lf 14832738445)) (node (lf 1135037413930598604) (lf 127556637229126) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12416458905) (lf 878297595049787416) (lf 12416458905) (lf 12416458905)) (node (lf 401449) (lf 9371972895929856196636) (lf 401449) (lf 401449)) (node (lf 1549304248956256280) (lf 792710504794947596) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980582645)) (node (node (lf 105014166282395) (lf 1116999921515298860) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526425) (lf 1026930677746794540) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 6493974571253223391252) (lf 122610245099679) (lf 122610245099679)) (lf 1153060609204256988)) (node (node (lf 88255274414894044227608610) (lf 1026943873429831776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268019740704) (lf 1117018065336205412) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608643271) (lf 120957017227296) (lf 128108608643271) (lf 128108608643271)) (lf 3162383))))) (node (node (node (node (node (lf 155655) (lf 3440913) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 1035953271707844708) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197695665) (lf 9150593983432754987092) (lf 141300197695665) (lf 141300197695665)) (node (lf 127008828350631) (lf 140748226822176) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 3178841) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 9297915703657241051164) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 1466436) (lf 7449731143) (lf 7449731143)) (node (lf 1135037413527748780) (lf 127558113624156) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 85232590831888008332066826) (lf 963877532842246168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751766697) (lf 9372080982320913285148) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869851) (lf 990868890010025996) (lf 6241869851) (lf 6241869851)) (lf 16980549845)) (node (node (lf 122606352326799) (lf 878307492130979886) (lf 122606352326799) (lf 122606352326799)) (node (lf 1531963) (lf 8412670155297269645356) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 6493992585651732906004) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 115457138711704186634616894))) (node (node (node (lf 4630683653) (lf 3244321) (lf 4630683653) (lf 4630683653)) (node (lf 6912548903) (lf 8264898033328603856920) (lf 6912548903) (lf 6912548903)) (node (lf 11953868503918561476612) (lf 1112467182681440268) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66527500738601) (lf 120957285662756) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318390243469) (lf 8264925057125391384604) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 16577790056) (lf 14430134419) (lf 14430134419)) (node (lf 7449976937) (lf 8781713156148537688168) (lf 7449976937) (lf 7449976937))) (node (node (lf 2214830107) (lf 963877533110681628) (lf 2214830107) (lf 2214830107)) (node (lf 3825639445) (lf 9297969753449839362088) (lf 3825639445) (lf 3825639445)) (node (lf 68725718605853) (lf 9445777877827245113356) (lf 68725718605853) (lf 68725718605853)) (lf 113643749955258445950943288)) (node (node (lf 18144022470681) (lf 1026927929504596020) (lf 18144022470681) (lf 18144022470681)) (node (lf 8389091357) (lf 8265006135112823734324) (lf 8389091357) (lf 8389091357)) (node (lf 141302345490653) (lf 140747421515796) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841401))) (node (node (node (lf 11275534470) (lf 3359031) (lf 11275534470) (lf 11275534470)) (node (lf 10920940896786378440740) (lf 1117002668952191000) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15570903238) (lf 1112479277443743758) (lf 15570903238) (lf 15570903238)) (node (lf 1117020815994978472) (lf 8781541988576371720240) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 954862087519248530) (lf 3482023) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 131403519221927) (lf 7822284264148849655836) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364884) (lf 8707502790911056789516) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023669)) (node (node (lf 6241361941) (lf 1026927928028200990) (lf 6241361941) (lf 6241361941)) (node (lf 1515687) (lf 9150539916047970631720) (lf 1515687) (lf 1515687)) (node (lf 139103322218709) (lf 8117306060842591354894) (lf 139103322218709) (lf 139103322218709)) (lf 16980598971)) (node (node (lf 123705863954585) (lf 954870336271843392) (lf 123705863954585) (lf 123705863954585)) (node (lf 11658900736126092673052) (lf 8486529196882861523002) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 8634112179769926238370) (lf 990876586591420442) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926620958785))) (node (node (node (lf 112161730035853) (lf 3178821) (lf 112161730035853) (lf 112161730035853)) (node (lf 128105521225897) (lf 7822131141761518780444) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925315) (lf 10737836064) (lf 1925315) (lf 1925315)) (node (lf 68726792478821) (lf 15570108484) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 18143619768341) (lf 3391869) (lf 18143619768341) (lf 18143619768341)) (node (lf 3288719401) (lf 9298113862040845713436) (lf 3288719401) (lf 3288719401)) (node (lf 8120885333) (lf 8191048000041778364428) (lf 8120885333) (lf 8120885333)) (lf 2007157)) (node (node (lf 990879889489035404) (lf 1135014319756378152) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 3825639449) (lf 7822230229749414133804) (lf 3825639449) (lf 3825639449)) (node (lf 52232909938719) (lf 127552879132686) (lf 52232909938719) (lf 52232909938719)) (lf 141304224768221)) (node (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 9372081002112122585152) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 8707601881097975398432) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 1157564758855778496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227925) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1117019164512288870) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620231119024) (lf 9372062998708729348180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076843046387410583718) (lf 8781641058972081029152) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 3342681) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 900814493943431196) (lf 7315267629) (lf 7315267629)) (node (lf 7449731087) (lf 127555362160708) (lf 7449731087) (lf 7449731087)) (node (lf 7449927727) (lf 127558247841886) (lf 7449927727) (lf 7449927727))) (node (node (lf 120407194837147) (lf 1116999920173121560) (lf 120407194837147) (lf 120407194837147)) (node (lf 105564995961004) (lf 9298023791147809767454) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961242) (lf 8560181039900245147660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16443416757)) (node (node (lf 105014032031887) (lf 1008913530592428078) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325083) (lf 9150593961442522431532) (lf 12819325083) (lf 12819325083)) (node (lf 9371950412022486253726) (lf 96766955749396) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358985919))) (node (node (node (lf 1171591) (lf 3375401) (lf 1171591) (lf 1171591)) (node (lf 11342766215) (lf 8412490000317058220056) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 9395658764) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 130852890460196) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83418980840616371656237060) (lf 3391845) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1062946280693858444) (lf 9297942725255005323292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734814781461) (lf 16577839214) (lf 46734814781461) (lf 46734814781461)) (lf 7449944113)) (node (node (lf 51129237069845) (lf 1116999920441557020) (lf 51129237069845) (lf 51129237069845)) (node (lf 101716973625493) (lf 8486340035802906968104) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718556701) (lf 666610814739972110) (lf 68725718556701) (lf 68725718556701)) (lf 9445854497302812360888)) (node (node (lf 6509830175) (lf 1144021519816441908) (lf 6509830175) (lf 6509830175)) (node (lf 4362444829) (lf 8265096207105371308084) (lf 4362444829) (lf 4362444829)) (node (lf 140752589668572) (lf 9445804903823055896596) (lf 140752589668572) (lf 140752589668572)) (lf 70927023808609))) (node (node (node (lf 13423149208) (lf 3522871) (lf 13423149208) (lf 13423149208)) (node (lf 11342766245) (lf 9298113859841822457880) (lf 11342766245) (lf 11342766245)) (node (lf 745551) (lf 16577052686) (lf 745551) (lf 745551)) (node (lf 13355992209000642732130) (lf 129754184122416) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 5838725143) (lf 3473779) (lf 5838725143) (lf 5838725143)) (node (lf 11745419407) (lf 954873082634993692) (lf 11745419407) (lf 11745419407)) (node (lf 6376054855) (lf 6493920523659648335884) (lf 6376054855) (lf 6376054855)) (lf 2007219)) (node (node (lf 121506840682651) (lf 1144021518340046878) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466535) (lf 8412724196293774934056) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 8117360104038119899150) (lf 139103053717661) (lf 139103053717661)) (lf 16846250171)) (node (node (lf 123708011454621) (lf 1035935129564659776) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592287) (lf 954873085050912832) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971941) (lf 127553684439066) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002305))) (node (node (node (lf 95668115988614) (lf 3293509) (lf 95668115988614) (lf 95668115988614)) (node (lf 11745468579) (lf 9150296715071022415900) (lf 11745468579) (lf 11745468579)) (node (lf 6241755205) (lf 1112510064977739808) (lf 6241755205) (lf 6241755205)) (node (lf 68726792429613) (lf 1062970465587003460) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10330428900450345598996) (lf 3408255) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 401455) (lf 8412724189696705167388) (lf 401455) (lf 401455)) (node (lf 8120885273) (lf 87970325725196) (lf 8120885273) (lf 8120885273)) (lf 8121131061)) (node (node (lf 34636831121423) (lf 878304193461829676) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120705081) (lf 7084387488397454164012) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424395685918) (lf 8191345238716696985614) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224653533)) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 1035944475950366804) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8117360113933724549152) (lf 1892455) (lf 1892455)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1144050657881211000) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027619828400288) (lf 9298185957018279116896) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7047274597) (lf 96768029491236) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161240211) (lf 3244381) (lf 14161240211) (lf 14161240211)) (node (lf 59926403915789) (lf 8412490002516081475612) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 13289021510) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485231) (lf 129757942218856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 837756402579759250) (lf 878294296783290396) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 483379) (lf 9298113863140357341214) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 129751768203276) (lf 14832853147) (lf 14832853147)) (lf 974951)) (node (node (lf 122608365592719) (lf 1135014320159031342) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362559533) (lf 8265006131814288850990) (lf 4362559533) (lf 4362559533)) (node (lf 53332690051105) (lf 999880487445495828) (lf 53332690051105) (lf 53332690051105)) (lf 140204578824383))) (node (node (node (lf 10134610055) (lf 3522857) (lf 10134610055) (lf 10134610055)) (node (lf 11745419399) (lf 7084360455804573614104) (lf 11745419399) (lf 11745419399)) (node (lf 12027736546106338197510) (lf 1112510063635562508) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 8707908128071660404772) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136283283) (lf 3424615) (lf 117110136283283) (lf 117110136283283)) (node (lf 11142328850567662002214) (lf 7822230220953321111580) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7852433429) (lf 1112519964609069148) (lf 7852433429) (lf 7852433429)) (lf 8657936433)) (node (node (lf 18143888187405) (lf 878296495940796446) (lf 18143888187405) (lf 18143888187405)) (node (lf 1098979476296319124) (lf 8265006128515753967656) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105181121531399715726917660) (lf 84671925010446) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 2056315)) (node (node (lf 4362346521) (lf 963877535123947578) (lf 4362346521) (lf 4362346521)) (node (lf 8389042221) (lf 9298167918430513791028) (lf 8389042221) (lf 8389042221)) (node (lf 140752589652128) (lf 8117288053041151606810) (lf 140752589652128) (lf 140752589652128)) (lf 70927023611969))) (node (node (node (lf 1155085) (lf 3277117) (lf 1155085) (lf 1155085)) (node (lf 15637749927) (lf 9150593950447406153752) (lf 15637749927) (lf 15637749927)) (node (lf 1695949) (lf 1112518859862933518) (lf 1695949) (lf 1695949)) (node (lf 1941739) (lf 8560280138883256778800) (lf 1941739) (lf 1941739))) (node (node (lf 14429659287) (lf 3375481) (lf 14429659287) (lf 14429659287)) (node (lf 16040452239) (lf 1035937875927810076) (lf 16040452239) (lf 16040452239)) (node (lf 118211661586583) (lf 8117234002149041668108) (lf 118211661586583) (lf 118211661586583)) (lf 2023603)) (node (node (lf 88521223348365) (lf 878304193193394216) (lf 88521223348365) (lf 88521223348365)) (node (lf 2023615) (lf 9150611973642008690728) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344028) (lf 1044913185855406094) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8389615725)) (node (node (lf 8265006124671624773784) (lf 116561655914580) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341883) (lf 9371909865326282195008) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 8191345245313766752282) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751841))) (node (node (node (lf 927837191354310790) (lf 3227975) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12550791331) (lf 6862945485923151052828) (lf 12550791331) (lf 12550791331)) (node (lf 6241755149) (lf 12013830180) (lf 6241755149) (lf 6241755149)) (node (lf 139104127590573) (lf 1153049056546455620) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10805780629) (lf 878287699444989976) (lf 10805780629) (lf 10805780629)) (node (lf 401453) (lf 8486529180390187106332) (lf 401453) (lf 401453)) (node (lf 8120967193) (lf 738667309266403340) (lf 8120967193) (lf 8120967193)) (lf 7852564565)) (node (node (lf 52228882915343) (lf 1008913530458210348) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622745) (lf 8486367059599694495788) (lf 12416622745) (lf 12416622745)) (node (lf 123710025097375) (lf 693635711039127572) (lf 123710025097375) (lf 123710025097375)) (lf 1153060609606975708)) (node (node (lf 55528894308389) (lf 1117010368419266646) (lf 55528894308389) (lf 55528894308389)) (node (lf 8657575985) (lf 1117010368754810966) (lf 8657575985) (lf 8657575985)) (node (lf 108203214782563847118798886) (lf 1044923081460056096) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260685)))) (node (node (node (node (lf 1409392645) (lf 3277083) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049378) (lf 8264843990133075312664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 9150621013826612281444) (lf 1630403) (lf 1630403)) (node (lf 7047274537) (lf 11006410788) (lf 7047274537) (lf 7047274537))) (node (node (lf 46731190542357) (lf 3162463) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 6862972507520915324956) (lf 15906250925) (lf 15906250925)) (node (lf 14430150867) (lf 14764925020) (lf 14430150867) (lf 14430150867)) (node (lf 1076488969238724782) (lf 140753327095916) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983952621714) (lf 878304192388087836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466531) (lf 8486276985408123666472) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 8560280119092047478796) (lf 14698569883) (lf 14698569883)) (lf 2023655)) (node (node (lf 8191210140627843104910) (lf 109964250480692) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3959857181) (lf 7084387492795500675124) (lf 3959857181) (lf 3959857181)) (node (lf 8657838173) (lf 122055723565076) (lf 8657838173) (lf 8657838173)) (lf 9445881521099733975230))) (node (node (node (lf 13356032135) (lf 3522863) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 9150449835259330035736) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 1112519959240359948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 1044931877553078320) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 8264979100320919928860) (lf 12819243183) (lf 12819243183)) (node (lf 134705007206549) (lf 1112519965682810988) (lf 134705007206549) (lf 134705007206549)) (lf 1657395038865129520)) (node (node (lf 51129505521677) (lf 109964250300446) (lf 51129505521677) (lf 51129505521677)) (node (lf 516135) (lf 1035937876733116456) (lf 516135) (lf 516135)) (node (lf 139103053766869) (lf 87970459942926) (lf 139103053766869) (lf 139103053766869)) (lf 8523833403)) (node (node (lf 88521357631641) (lf 1116999922454822970) (lf 88521357631641) (lf 88521357631641)) (node (lf 11658900736126495391788) (lf 9298023806540972556346) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15504023779) (lf 8117306067439661121562) (lf 15504023779) (lf 15504023779)) (lf 8658067553))) (node (node (node (lf 11544002701) (lf 3375425) (lf 11544002701) (lf 11544002701)) (node (lf 12416524453) (lf 6198817663272125448220) (lf 12416524453) (lf 12416524453)) (node (lf 1695939) (lf 990890334245060628) (lf 1695939) (lf 1695939)) (node (lf 1925347) (lf 13288128580) (lf 1925347) (lf 1925347))) (node (node (lf 14429708439) (lf 3473785) (lf 14429708439) (lf 14429708439)) (node (lf 1450033) (lf 7896161312436369653788) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 693631312992616460) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1859795)) (node (node (lf 720662262378037388) (lf 1008913530189774888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9076653869361316282518) (lf 8264925065921484406828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 8117459183229922230286) (lf 1826911) (lf 1826911)) (lf 8389566557)) (node (node (lf 1335331) (lf 136352865214584) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 9150611986836148224064) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132901) (lf 6493992592248802672672) (lf 130307766132901) (lf 130307766132901)) (lf 1157564759124410592))) (node (node (node (lf 3288604685) (lf 3195211) (lf 3288604685) (lf 3288604685)) (node (lf 128655344124076) (lf 8264898035527627112476) (lf 128655344124076) (lf 128655344124076)) (node (lf 15906480269) (lf 12013928496) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930598572) (lf 129755660517446) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 828750302635278484) (lf 878300893584719896) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 532529) (lf 9150620974244193681436) (lf 532529) (lf 532529)) (node (lf 1794139) (lf 96766418878476) (lf 1794139) (lf 1794139)) (lf 16712114405)) (node (node (lf 122606352326811) (lf 1135014320024813612) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711688377) (lf 1035937877001551916) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579599) (lf 720657308803399700) (lf 140202699579599) (lf 140202699579599)) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 1035951072684589152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691323553) (lf 1117019164847833190) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 122056528871456) (lf 131407277777095) (lf 131407277777095)) (lf 3211535))))))
set_option maxRecDepth 524288 in
private def p36678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40aa818c65d0d4140be009821aa00f00440384a4185ae197480341ab961e06ac520502d824e338a7e2c285050e3f14716502b878604247658854a053121c8118e9c9ef3121c6e98f791b49409e24384830eb23f547505025897a403c3724fcf870e0b5c7e7502389063f5280ec4872039408603f8d18a03b407468c501f998601fc69f501d80fe381280dc5a10a653e560698f949f7306447dc501986aa103280bc7110dc93dce3908f72a02b02b4407c8d5101d404e40c88e310cd40460f3821ca01f108c32f846aa01b1984805c65f0dc93e162888f84a01300bc0254f718cb211aa32dc7211ee1196632d86590dc9401e141801300ed401624181871f75400e197835ea0033a042458e7a9fff342c03d8d5c9ffb147408d4ffb83da0a0a7d3c5ab1f4d3fe63cc858a9fef03f412f804e9feb1b2c36c877a9fe71e443504ff18dfa1dea7f7c2a100cd3fb621186e49fd719747f34fe98cba11aa7f3c2a11e593f960f382189fb305347ec80609fc700bc0394fe186fa10327efc5950a6d3f760098fbc9fb703ec1af4fd988b604627bcc451089e3de27ebc0f700913f260f38fc890af22fc42b47fb90ba1fea7eac02f1fa70b5c0394fd191ca22527e7c65d0506006c2354fcd847e011a7e5cef90a6d3f2615082189f8f14443c885a70b153f1616b865d1e593f0e2418fba9f831c1c3ba4fbf81221df27dec65d05053eee01780709f7302447dbc51d02313c8623e8f209f6b116c22b8fb38e421c742c24fb188ba0b3c0f5827c9f5f0d3c370860c9f5b0b34039481f917e207a7d5c1e7055d3ea60f382829f4f1e442c54fa588ba115c2ff869a9f47079c10d4fa1880610241af4f9f88b23e76190831f00393e6e7cd8e8d0b263a527cdc5990b3e3a127ccc41f1d860d7c21f84410456124400e84a709b93e5e13580fb00993bc623d8ef09f2b012c024838101fd3e4e0c0818506bd22f61138ea88b1b229c45e45898b1a11842c44f9188c611a42c34f8f81b61372423c71d07d6211a3cfc71d0f3d3e363a387749f171ce438a87a90d221e127c4c31b01720ddc19b4f8786920d140d14f858b521562441c88308a93e0e1f2840e8e631c6c39844c98e36132239ac71b0e693d661bd804691d73d644754ee38e363b8a7c0c3851dc53dfe47688ea9efb14340bb81069ef7073c2094f798112041a434c8e510d13dde0838f759d961fca264c63d09913dce06f8f71893e137a7b7c7fb10ba21c2428c8ed10a13db60998d769ed708c43074f698bae1b926ccc0a11b313d9e38d86390e5d3d9635b86b11d393cfe38d8f3e9ec70fbc34f4f61817a15527afc14719c93d7638e87410f353d6e18d83730e120cda7acc8ed11ad3d5e7a78248906b231c41a4f5590c2236e46e88da9ea71c143bb4f1180d63c4219dc31b06753d463a087749e9f20d446388de833f0c6c1b983368337066c1aa819e9e9b1c243bb4f4b8e12218e3a087768fdf1fbc4314f498b7e179240bc8dd102d3d1e38d86ff1e860d1c3974f458e361c0c1bc872e9e8716fc307484391d2210a423c74d0f3d1fc63f8884706813d06430883391ba20ca459c8ed11653cfe37e872e918b231c4624f3d8dba0d7a79dc7410dc93ce6071835e9e6f0c7438e874d0dc90cd618d833486730c6c19c4f35916623b44174f338e821e72798c6571e593cbe0ac81dc9e5b079c13e4a319e52029a515ca3109e228aa795c1e504793ca64368811917e20423bec51702310cce18d83328ef31df436487789e4f1c8406b849f09b93c9638d86ff14a52ce6383877a966b2ce459a84f1166d3b4e1e683fd06823b4c42f4b478e362d1a2f6c71f046a171430645e78bce1b2c2f64417896212d46994413882e0d142094f2381220462790c15b00c13c7e3ea83e50f3d3c760ab80609e37101c200835e9e330ab423f8062917722ec435c8d510d53c5e1a9840e9e2b11f40ae80609e270dfc39a488990d223944444f1185763c3e1a0883b11ba212a21fc41f087d3c3638d84c987061cd2261c4c30d9a1322785c6c90db61302784c2a700c520f6463883c9e0f0c8406c8ec296a308c43084a5387061cca526cf07149a294c2728a56969b02f42624b4b870a1cd25a3c3850e652d165a18b4d16a213945a34b4396862d2c2738b44968713ac2788b429e0f2924528ca5109ce292a524c4eb09e22922782c2390b7e1832781c6ff0e593c0603880730096012406f83ed07023b0a77fc2c30d3d3bf61b984109df71fdc77cc8bf11313bde20c85d308513bd620c84710ba600a42144ef38e0a1b92778c65708d53bbe328846a9ddb03dc0604eeb8052106421482031dd321bc416c8a71059146628c86e49dcf0fb41af4ee58a3a11aa771c6fd0e613b8601482410ba207fa76fc2c100e53b760098edb84d2012a76cc38104d93b5e1be841490e7238c4394ed58026012a769c8ed108d3b4612d804a9d9f098c0254ec587e21d0476247fd91c61ff2766c0f506bd3b2e47188189d93206c47287fe9d8f1fd4415c8d510553b1638e85790f9a1e7a058c0b100393b0e38f823106bd3b061f5874d07253afe37b866b1d613af624d80769d77082400e4eb986fa072c07f4eb78e3a1a6475ac2390c250ade3478229056d2d6630b862516b13ace118860c9d63185c2dc85d49d5f035c26e4ead84ce09541af4eab807a110a754c5b90bed) (ReplayFast.packedGroup 6 0x41062f884369ff3096c1894fc781ee3f0e12d80469f5f0ffc7e14fab81ee011a780c8e31e013e9e28688ce9efb0af41af4f779f86011a780c35f058e0c42754c4930879375e24d8fba99cb17642fd85c68fd70b3424d807483e307c43f54b4d88c609f2524c495007601da476c09101851806300823c91d319747de8fab04fd239e2ff843e91cb111402748e384a609941af48dd892a00ec03848d5806a107c81648d3863a3392468c02f1e01233e00f8f76919b0a6c82d48cb892e3e9a463c4971ff122fe02a8f7c917b1c5c45e48b98e1e2d32458c4f714911e1e38b8ea88bf31c5c2fc45f78e2e17da213c419084d10ae20c842a885b1064216442588321092214c41908510e3618b838c89a71c6426947278e261c9a38ac7150f0d1e2638a87888f071c543c147858e2a1e12085c0550215042602a81088867106c2194437883610da083c055020d0cb618a832c80db014c0364435883610d202dc05100b522be0a590409157126c82b487d8932375a432c4971f8d0236432808c907f219441f483790ca20da42ec8dd10f9202e46e880a801f2174007485b90ba216a411c85d1045205642e8814900b2174402484b91ca212a287c8ab0a1d22b646388b09013231c40448a791d2232a44fc8e911cd224647488ae90a723a4429483991da20e242cc8a710b1223645f888c91172354445487791aa21da2dec8e30b79212647188488fd7238c3f5488191c6227a362c8d30d8921fe46886c490fb2334362484d919e1b12327c8b90c9d16f645685bc8a1f2244287445591021152425c87f08a9212643e8454868321341a0480b90960d023f6c84906810236405808c801f1fb400747eb8fd6003a7c0c71b1f013e2e1ed8f8a9ed71c7c7b54f8f894e3e3a799c71d1e653d9e1c18f669e8f18ac7a34f438e3e3d0a78fc71d1e3d3c0e38d8f029e271c6c7894a538e36294a782c71f1e092d4638f8b508887107c2214eab883e3aaa3cdc71d0f351e8e38e87a28f3b1c743ce44ab884212aa399c71b0e651cbe38d872e8e5b1c6c39647a18e3a1e8204cc32101310cde18d83368c1f1c7c3074eb58e3e3ad2309c71f0c25182e38f860a9d671c7c759460d8e3e1832308c71f0c21110620f8440887b107c21e45c78846171a757c7211d5d136e39084da89c71c8427144dd8e421372270c72109c11cae24d872a8daf1b5c7d74f3185463cc2792c6391e49416e160817b00ea118c79650598076125476f48a5917e22927bbc051025602247bb805aa09b005c13a811ca0970a6c79640f986be03e4824c32f0181411e10c870d033d4116249846a88931454224502d83ce0072814c3910dc9409e07e8265008d3f1607b8db704ca094c7c98fc503a5408e2678455086a21fc4728874a03b115c2308554a00b0b141af500185360b040f3827b1e5a118c330839300e93eb624d8fac9f8b3e4c1ff830506be00dc0374be181ee2f827e1c4051e6b00c479a4f7987fe0b2c1884f3580660d7a5f0c0c30022011a5eacf3504852e6623e815b053a019244ac269009d209632e82c304f920663b0853684c309841af472b80720b6403946978e0a1dea228c37306fa0302227c375018110c60c5835e80bb017481184308893144c3724431a00212142438e9280bb4014241844920920174090813d024e04e40a08dd7209635e478a905880bb11248238487209a120c2279057090e41347e2904907ea0b7c209848308a21de45bc8acd13a60bbc03f8b9920961a6434b805d17c211ac218857b17a9114682483f5090614447dd81690322114423e872a889f112422790468e5701fc825444fa04e40a2224c48320b62064241844f089241142438caf195a3a2c7028e9d02820fd435a87611d323f0c0b48197032a1cac2c88537112a239441281bd01ca3f8c6db82cf166b09ac1af472b832a065c82284871d3a1ad474c8cad195e120c17e802f1fc60b3c1af826b0e56011c07d837d09862cd242ac855027a40b242accef026236d240cc48320b6417424384831c0a3a7440c8121024e375c6e94819890e0a3c70283f51f8605a40c8905f203a3c5423e8da51ef22064471885500c60f1c15083291c5d417e2438fc30322374c0b485a70a221d5480e8f1508fa36947bc85530112206425688e300c620341508e2f004a0ca4056484f86822194427505d8906411482dc79120ad3fc63f28ff10fcd416674486b71d19206e472881aa0af0b5c8185055a0aa04d40a08db4a0ab37f40938dcaa0a7005c0624ffb8cbe3fea828c6470c8a16fc309504f8e521fa2228cfc50906413c35b84511ba1413e24184511ba941367b28ea0a097345c35b8d1aa093380c35b8e06a08f39fc35b8e82a08b39fc3558e809baf14740c88dd6a08710842354ec1863a3b02803c9cb13aa1ebc4e84899913222fc4364dd7a00e0462673cdd71a3a04d46734dd7826205246eb504182f63efa3a5c74b0f3d40fe139846a85a70b4c1af5025818a05926dbc02f008d33962ac85550e8e1c1c8124393863a0fa41c94cdb99b604f4093814119c9336e6db8149026a336a6dbccf1026236da5a5c71b16953f3e18e839288a33f3c228503d81ee075281dc2a12073079c14044df8e42137a45bc8dd116d40de0ec81d506fa103a81ac1491d113f161478fc4a0670df4023502b84be03ec02348cb91961b12228c451089e)) (q (ReplayFast.packedGroup 6 0x1e1290ac7090e8e3f3c1a283e71e620cd2909c6c70daa1312908c10d0725483e3288682a41b1d043cf4fdf8a023f7a800c511092e11aa3f5c2c10cba126c7d687eb08d6004c0bd909f1f7923364669000a4171d1c14052098536079c23485170a2a3cb414082bf1f9d481e1538066a3e705348f9406582aa01928ffc835108946a68d48f228bab090c8ff85d4a40b11a43405203829e480628b8554a3ff224441851fd88d215528fdc5a7214947e60ae8066a3ef14740a88f22a3eb132c852514382b6450a8f9c17f03a9429624b90a4a3e3115477c8530a3df052c0bf8f22a3db1c6c320511f8d0e1a043a1911ea3d710d48cf84ed014d47a624c818700e1468684785012341479e3b785ad0ab211a433e51e588160c4a8f1c76f0aa5212e283884a9ee3107c7b851e18c060d7a8efc491087d477628e81a09def11c477b51db8cba3b928ecc6510d4146fe38691bea3af1d1c7e751d5896246d2770c0291dc1474e77481fea3a3007405a821ea39f406c44c8426a38f0a748e351cda17210a28e5d0052393065403851c78582018c039845d002609f228dc51b0cc211aa8e2c49900e1470e01485d30859421e8da8003210d47060a88060a37f085c19a51bd8f221a6a8ddcfbb07da3f8a0cbc499032e3eea7b8c4931ee146d623791b5084d234624a803511a146e623e815500c146de23784b921ae46d644c90bea3670da43934ee1a1b23ba4770515d8112009c8ae9181101a112c7658106a36311c421351af8ab2155438387430dc946b60449168a3571d341f5879ca3530fa408e50d7804e435a8d3c8810ad5469624c81911f75468e1558062a3433be422a4f959f2a01228cfc4e50869467643b881ca3370a74031519981f6030a80dc4b120354646017900511c646428cbc47b0d0146560c5818f11c6464e1af919181f636da8c7c0df09c146360178ede9113109c44484f8966b095c59a50878a0e45a42cb8ecb210d462e16090e6a313122c4245187824a14340b6856b1142228c40d8877020e001c21a500580e24014039518589561b928c1c377066d460625a915d1e52109a8bfc5cd2247448c02d517d902a227216cc2d905b60d7a8bdc4bd224145e60f382a3043545de0178fc285a70b3c169500587da40128bac02f1da145ce25384dea17f165c85f517182a645be048811ca2db083c00e516b868a06728b4c16d22cf14340835041890e4102218c18f08612f561138bd51179459607d8f34a2c707ac1af5161802608728afc7f1105e09228aac4b322a9451620f9144a2bb12d48aa48ed82a623b28adc0f306bd456601f835ea2af0224053515581da029a82fc1e720bd454e23d8771097e156a8a8c1ed0b8d453e88086e4a29b09f4140822d22970f9c16e48e78926239a8a4c47f055a019a8a3c47f054a01928a2c6512089450e23f82ab00c9450640887f6a27f0af4766513d805e01220f8c1f10159440e3819102a27705dc4675139899e449289bc2bd04f944d602591338026444a898c0c10e1e030a897c747072544b60c384991f7544ae24d872b1f263eea894c5ad0ab1449e0f5801ca24b121c2f88432a2473dbc21451218caa447e32986e4a23b0304061870f0669446e341846b0eaa13fc29c511983ce444a88bc089025622fa88ac1ed0bd1444e10c821b0bc60cda888c3230155443e43b8896a21b133c21a510b8026011a884c4490dca19542355107853e1a0285bc487216d441629083910239440e1bc8730a203024c25550ff802e086a87ec323019143ee28a85171f9d43e632b829f04f943de3b486e4a1eb147c3724ead8fd60b34395818503023e4c7568405062143ce16b8f30a1e322d444885d4a1df11ec33e90438ee21da422490430dc9425e0959096a1db19441548680a1d711fc1528062a1af11bc86b48d1887e234421e50e9892a01ca873c29f04d20c32872c4b5084d3f4e24d8fd2a1c700bc0df8185030243864718046a1bf1dac37250dd88f6436e3b7867ca1b3174421450d78972109a7bbc2a91eed43561ba870f066d434e3f487e70e821e8a868c3eb0e9a1e8a7b4c5dd1ed121362ea88ad1099433e3e58776a19b115c2318680a19701c401b835ea193172434050c78ca21a02862cfcf0b921d1c342410b810a042a861c2c11e614306283810a9eef096c1868f7906260b1c7668f76a17f14042994ecd81fa3b3285ec4d901c5423e280908ea17742e421350b78ba242da85cc87310cd42de21485f110ce21cc21b50b58bbe1a02859c2b11e6142c61f38fce914b15ac43cc8a510f142be3838776a15b14442488ef0a1570a9c02f50a984c6011a853c2a103ce098c10d50a58f221612851c49b1fa94286044812f020d427e3a88392a13b0d7c84dc0d901ba007284cc4450095425e0448106a12b00440245093853a2092848c8670a0e2122772c4971dc9423e2c98532a11b3b24036508b806a0072844c45700c1421e4498532a10b3cd402350838542017a840c29d00bd41fe090805ea0fb0b0c1884ce583d2339283dc40b03a541e620581daa0ef052c7915075857e0d7a839c269062141c60f2801ca0df0b0c836c40b062141ae0a2801f00b541a60a588ec919714744655067897210b2832c00b03fd418e3c887e4a0c303d4471505f8536086a82dcecb0a0e416c083505d84b60cd282dc00d1091415e28380890215) (q (ReplayFast.packedGroup 6 0x330c0bb8089117e207440f886b100649fc68588e710523452467c2df250e01ec23c8d651a6e34c46aa88cf02d2076c204908504c62902515c2df250e14fc14081e7145e01ec23c8d371a62351419488cf14562dac9334a2f85be4a1c0908cd51456341451785d319f128be66a8b87145e333c050872916d61fa2519c2df08b60a14907828f250d1fae28b851500ce14fc22d846108d2056c7ea8543170a1fac142827f0586483c5199286970b145c28a80670a7e1184234815902b63f5428884ff03ce4824140828524e520a62e684288fd7037423084690a2e1454033815902b63f542a185410242144427f87eb170a102c16181db20da1a7c3f48169242208fc31987030dfe3ef40ef88291a124a141948e2d1c5236f46a28cf908e244ea684cda31b26362c66a847100523bdc5d8cf6f00b520a64148da31b42364c6c584711dd120a69428027176211c4684882919f1342602d88cf0ff236f441681fa97634a145d88dd108e6233a5d8ccfb1a46342425a85d1176120a601281fb105220b4765886f1dee4a0a774c5cf1dd52e1694382af1b1e28ac5c283291c2d2e161578b6b03b63e1c1998b8496d710241998b6a94571c3437f8a2b170b2da45b384f3145128ae51580a1171213dc5c24a2b945628b23f5c4ff08b6483c14f927281bb1184234851700ce05640ad8fd50a861504090851109fe1fac13782c309c6300c06e828124f20a8c1428ee924e733fc6a68d8f1c9637049398e3a9dd3145c28884ff1442175c2248eab986201ec6254a218b92288466a8d05199f009c6618cf91a26338c68a832902ee02241208107040a20ae415881c982310a4523cee9040928862e4807b1a8a34c46b38021065209046aa820508e620b43fc805a8dc3175c22444e38e421c6c45840dd88d2019c0ac815b0fd6300c140826f05860abc51082130a8203742348ce508920d442898511148e013c271863711610376230846900ce056c7ea87eb18060a0413782c3055e288406e81db04260b5420485e50dc24212526c0db003928863f5826f0586019c0ad846918060a04157854302b229345238a212021300e18f81ed089129360cf833706f21fa2523c5130a2e1194230803511aa3e7404c80db1d561122510c26308c211a40338fd50fd6079c14080dd0a8209bc2a18a2122a2294c5264a41803e11cc02d913b0fea21ac21492870b9a359a510c5130a2211247b5835109c6076c60188b084df09bc60047eb8a2e1454033853fa422486c0ed40678a2a145c230806705ae09bc3f58a410ede49e484f8a4718010d7635a8e6884df11a4230871f0e3a1a92033c51703aa427c137853f0a22145c0ea8f8708d2116c140827f00ce005c18f81e703d607b416182d504da068c88e835d01be0ccc224876d148e1ca4907928714420a3c519c299182128865108ccf00f649ec5198d30999f363c5198a95152613ac54c4a21a512337467a8cfd199e04b42e98a20a51349ec5198cd4a50f345c727807b1ad148be14682931c352fe61438cfa84df145c0ea909f01ba1db4137453f83aa145c288846517f214fc1f482752136068a885c0d9003914fe5fc81d501ba1db429f855681bb145c28884651da6068c1ae80dd01b248bc600453f83aa2fe429f826f83ba145c288845b08ca100c205806103460d7406e80d9003a079c13782af1802291c93c4bf983aa145c234909f22160a025f9cd1508e6399a523c76d0e16155a522c3ed07d23ef2521ca4317e629142758a4697e713bc2768bf894872fcc52184f717ed3b4e1ab83ed18010b9617282251da54a167348dc51a0a11e4467528399be4a06044812d020d49fe016848900d93aae3028eaa977701ec6aa4a2197762bbc27b8a20a4fb39940bb8d5497772be452e809d177549ee1478a970cd22a6a519ca33013a2dae5b5866916d928ce5198669145d49e6234845b0cf946ce37791b2a4ef236c46152758c52187c5ff527388e644ea938c46908c249be38f871d0d35019e22d806698230a5467a4c0388d211843e9869a98033ef47fd831f0891293634c87de916329344588c0109da13a46034c01980613cc60848b189ea22c42778c00a4db18b47a14b3d967a18943148bfc967b2d043118b3c8fd7145428b845b08ca118416b87eb1482427c79088e89483075c90d8a40a4d705a42c352698266141c083526782d2076a2aec02d086d155e2ab845b0ab949961c783910f39498e06e80d3009149863a392109db30124025822d1db1497e77c853aa4bb1e042b6525b88fa466a92cc88110cd495e0c4818311c549560a7877ca4a7133c928c02d0869493e28e817f0b0d493682b80ad24970e8429c52498ec214e2850c5072141491e32b8280a48b12cc847489d913214e242dc85b1139490e411889ca4831fcc02d523f884e2264299523d82f2438291dc0f707fe101488e8f35011e438291cc47d00c148de0bd8fbaa46b111c02752338092012c06988e2a46342247f1522f84de0072916c89710d6435a8d1c47f234548ae0178faca4531b2439846878c7a294a33fc67f08ba1a1a913c2390c1948963a08f1f8ae63c7a119c01d1f3a08cc1af4f419e820ff2773c6dd0da208e477352238e861d14235522187b61e12473c445006a239a90fc7e70fca1bf4529521d8cba412a90dc3df1f9d48660e78410a1d300ec87452178e72) (ReplayFast.packedGroup 6 0x43b2929c47125c1486623792d6831316ac0c450d98f724b0285ec48924a5019e2d68066a16b0dcc90c45bd8052436201ec03d2179107615490b4863310742de408d86320232833c02720cd4b7e15192de8d470f8c35147878c2e1e1a2aec4890ab9499e37792668fc711cc3f151c388e2470a835c47720d5232e0bf88caa0af04bc82b48bd8c3622f28fcc47d23f140e632b9038a2a31f5c7c0465f8cbe4542986c7091f11196e06b865a9f1f1c847c74f678dfe3d9a985c4630d054c2615e82bf1d994bfe28b8d02a13300d484c50ed88f609a42ef822121da086c0f281e90cfe1dbc983801325fd4c1e22286132206190297fd2ff00994c1606981a0a15b107c85653038a2e053c2ac5301838e495297fcf810c8d4bf61f082dca5f714042b5500f81ae135c80752f9896247fa0ebc14b02fa41c41ef81d6a5073f5c07b814b20c23ebc941506981ee41a27b1cf630d354bde0be83ff03b14bd62ee86e4a5e716fc3178eb2a5e316a42aa52ef8122047479183e901ee49ec87052ed81ca02aa80ad0150fe93efe0a98fbea5d7048403051b7827646da830d2eb0092418402552eb806600c476688e3009d4ba62cd84cf090a15aa973d097096a207443591fea5cb05a4971c2b100d94b8625a91c2a5bf098c0f385df04354b761c28730a5b7061459a52d988fa018a80dc46f20354b5e258908ea5ab02cc00e51978cae465a801c03f20054b4e28085369fdb10847f651ad824646b2968c65d04fd455e0919156a59f1c043964eff8cba3bfa966c41b0a02121442451ef8a3a47ba84fc65704f9356623e8d58822b045484f51d3a3a610a2965c49f09b5462628091888d470714672469d8d46118c34e50718122045a01fc41f007e41c2886c48522194876161921ca5931c3c05e91828f0f08a43478786a58f1bac31392c586e21c9a961c6890f094b0637486290e4d4afe1b992bd8e120cd295dc7d906fe3b8a95cc0b901fd4ade05c815ea56b096c10d52b38d221ed439f9220a5630fbc3d047158e721c52955d1031e1a087244fc89f11b1495e92b80469d8f3b1c101433986ea1c3410a8338a4271c0c955480b9016484a957c3e308213d061b58f4104854ab61bc8336a5570de439952a986f21c0c19a485790ae1fda953c443088d4a9623c805aa547107c2108cce9f070dfc3e98f829fb305ec0a68fd900c2004422b8070a4c7012c9318b34a5431c045a341898f2a06242c54ec982ee22fc764927ea53f13245a5804682170e1c08548d391a6047294ec2a100c54a6e1bb8332a5330e3c13d5297805a410294ac45d05014a4e1638ecca523119c00e528f8526016a8e3c29d238d4a3604890770a3e1df4807d1310982030a7fdc60b0c221b647fd900f06a614747e7528b806a10fa944c5bf0c154a16017826504a63e4c037528382fa074a93dc09502f2046293cc375066549d612781e5043149ce04780f3018949c62f185db0dc949ae0e188dca40b116c902526786d20cb2928c31707aa213a2fcc5b90bf140e61519038a42723c438a42ad8bbe11fc15690c6a38f018c22b91c6a413141c0948106a40305042cb850108ea20628ffc4730046109a8f1c4cb24d5477e0f3827aa2b3224c44b8ecb10d6041c0018426a09f109c44c8530a08b037c26e50118bbe19fa7eac51d09aa3e1e04b84aa9eeb061c46e4ef7912e21ac2124ee98a22169c8f14ed38a223bc26b9c03d22b135660aa92009a93231c3094d43a0220aba684d1ff0659340e20f904494370ca450d4ce586fa1042667c0d709bd30060628b87802e08725c2d161008d2de6244925096e312d40564b6f80b61fd443590e496db022445f4b6b8af20fc43d04b6196c2350c6a485cd1a952d865b085d10ba635ca5b0cd590b9e355a5a0c4df23be1372520c4dd116128ae0f2846500660072414d2751682187459f480396fa188c5c047e388e2345a315cf7500b5150e9178d028a7f1db4827426f84de2de45b6839516e109be1378b6f07422d8a137c39b075a2d82033c53f1006019c234846104de1f3c93888290d4109be033853f0eda09bc2a181d884df145c288909f1da609bc16b80d3034514fe7908a410c56200c03385150a2e1f8c29f8a2b24e21c2c4148c008a7f18ac28b85150fc614fc03387e90806290440188e905a203dc9098ecc81a30354068801c948318ac033855703961fa2519cf35003928be61a807b189d200e367831d04de0b5c1618f21144118ae03380f70c551fae16882d506bd18ae40180671e420e14399871b1806145c23484610fd618ac34f869b05863b041408a2f05ae28842244a2f99ca175c1574a219d5631fa3f5c337180611a4510844906420c74137828105861fac1578a2b8ede49e2510c5fb22a1200e03385170d9e1db438086ff0aae49e40ad88030e3611a42308829119f23a476086a090530b4416a8ecc8fd71fac02090109007019c3b687010aae072c367871b08d21184161906d0fca1a7c11887931d991fae232902c8fc73b0490d87e28a7f102c3f440dd84820ca4102406781ba118428b806702b2056c7ea85430242144427f87eb146614fc93c85dd0bc6288229fc0670a86056c23084690a2e14540ac8fd50a7e1fac51982df01ba1b3c36385410242144427f928711d20ac416a8a2b055e233c682880319a9207e2049084900711c40138d1319c6)))) (q (q (ReplayFast.packedGroup 6 0x5ec92a53c9a77e4f240178263009603d49df8f93038e06fc0f293cb043a18b4169823ca7974b2419b87090aad4f26169806ea78f1c2c25184c4a78b107c24a90e911ba06147c9823304724f0e7c78442a78300bc9df93b3008e107c24a935511ba093c9b4818521954efe07e9322a7770f8420753b9805e4d0407b824f04be4ecc7c988dca75b11c421488bb917619c29d5c3f71c0d4e9632584871091455e25a9156a7430f943d0485b90b60f1a9c5c15100bd4e262588e18a4bf0ac434e51f589fe47d2904c4cf169d46ee86b84b90276469692f886ca2df05b4286856c980312b460043c3870e0f0a7d1c2a11f4543c60a8916e859f16e487885f6832f065c655938b190109863bd87e0834f126c38e871f05ae197435241978832069c67f8e4f1bda11c48518e510c96036470b8ef510ce21b477c81971c96122c99a8dc123724804724419788e231fc0178499234a00dc7f18dc105a61a9c7268197008e03ec4438d8e834f069c90490a3271203649c693a11fc60b3c8dd8261271946ee8dd8471005e469401b86ab195a374c1af8b35110e011c07d8da4a7434e3424c8260a71b1aac70242618d5638bc749938d1dea3c548dc88671b4a09846e9538d9c5e3a2c7498ef5113248029c4d0a31f631ad49c440d9805e0a840f380631f62115c22c91bb1f763f8c00e80d927194e7620f8446a71b4e949d693ab008d48260d391a7a14646063558d18a10f064446e504981f641225a7c0ed273d221e04481232301000600093a08e57000c7659208834f345c7018ca9034e23442228e970e5638b42f38029048217449dd8e910b364efc74485b1096246d45a781b1008a2952395c1a7195223442228e97092a46ec46e8e030e561abc74e472b82d232a4017872b2772011c12f939d05e210c474880d91ba24e348ae90871b45069e7018e7f110e38b401490a31d3a121c9dd8e910b36133c9df8e8908de12c428091b5084e22240d391a710cd4efe78a91b91b4637449dec16d22b94eee24c91a51f7637440b4915d1b463c5474491cf88de12c42838129239d221e73f8e03005e4ecc07293bb1d22166c26793b51d1211bc44353bb9952126401b939d1fc64eac16953b99952126c6eb872b237605a4069835f01f6368c8ae8dd1032246e474891b71d114ede74e86af1d2d4ed623e929ca10f3c54939932b1d1212b4090846f210d4ece02490a9088d4ec62e991d2a75f0f8c20653ad845a097c9d253ab86ee3f229d2c35f05424e9204ac0950039065e24c8197006e2cd29d4cf4f0e4d4e9e18d831f04394e967cf8062a747084493c48878962222427c8001110e4e86439910ca73f009c25a8888a5d711f4975539d8932065c01b82f0a71b081c108801d205711640314b2381e6023c06142f184be093c1af4195832a40ac9c642e385e20b8c591539b81a60d7a9ccc01d011e0b4a9cbc0f3011e038a9cac1e7272701cc22f846309320074141806f02270364089539188623efa9c6d2e1033947862228f9723c210fa0cac02f032a4e32815c02f205610c29c7c445083e4da4468537784be4dda9c6d02b06bd400e16d8a48831f054c7df8091018e062c0c79002a6ab12549aa538b8d56428c65753898d563a629c3c2a104d94e062839380a70b00bc20f8f9ca707002c0565381825214ca3bec0d3012a1df29bfc47d00c9098676591ac84a30944130537d812a047a9bdc15526f3145c2ad5377865e08629bac58d0ce115ae0b6850d0ad542fe09d90bea6e702440a880c2a17f12e485f53718a2e046a99ac05526694c5e28e931682270fa4089819ca5ff11f497f51718a2e45c29b7c4b51b154db625a8da4a6d704f40a18d80a6d300bc7ce536784423d6c189536584b20cbc1105363827a05246fe536182ce4c5c0b1535f88e6008c099935d23933bec02d4037806e47229aec507026614da9adcdbd0ba2373a9acc45b08d21a0a9abc03920094d5638f87210076110a9a9c17b02354d460a481431b054d3e24f84c0a69b050c5b7534b80b64d267b78426a68f0b240c2806ea68b442c0275343a1ae404c8504f75a1d20b241628f75092a00ec8858445087e10f4027871f1d5e1b8c7664267880a099c1894c5f896212d462f534181ee36da99fd0d71ede41aa883c657220d4cf670581451b094c4688590e905920b1446e8495083e00bc9708db71f3a03ec8c8931126771c7c221510b84ca09a487482c9058a237424a841f245600bc7ce931108861c7c2f6910aa67300bc99bc4470095442623d9108a617115c98553358a1a2122999c5070a0237328e5c499005e472a998c50d02da0422997c657058209fa76dc02f1db54cb6190831d02394cae06c80d3018120e6417883905754ca624c819100e14c9e02d885707794c960f390b0a647097c02350f58a4243d2990c02f1fad42c614090b104f94c7e0be803f01f113f639284fca63b12640c38074a637006c10c5319893201da98bc091023d4c563868334a6271b2436c85e8a1973e4c86553118e42037c1af51ed8e3e47b288ac657050240e488a510b805e442c471530f8e0a17a2970c0f31b6d4b5e0699004a583034c07f500f81b6403a8e9c02923a54a360a5928c81bb009406e42e586d60b928c0c0272301461e2429186a0b7015482d513b8a1a44ea8f3c47b23cd42de01490b6a2bb048c8ae50ed8552) (ReplayFast.packedGroup 6 0x12c40bf8c050b26367a2c6c02308e64f6c21488710ff6016c090858d0eaa1db49d68b470c96050c3f38c5b18ba36941f893fb91c641f2949c02308e610a443887fb00b604840ee80f7193a32846ce84c3025612d45f68dcb008a1a9c97b831125264fea9f6c02308e610a443887fb00b6102c9f685ad02923a1a9f6c12103ba03dc9dbc1431b414c269509309052e3512984c02308e6198c950856716c210a443887fb0816016ca0a812103ba03dc0a18d30a543102ca0251899d9a3f0a89fcecd1f8641ee01a8446a0df41bc0ee458d8b1a155a837c0d303b1163695087e88acf4fb4a0b941320de174c205826906260a1483982b1004611cc77a886f10ce21c441687fd0ff6016c09085670b5a0afc0ee81d902d21634325848f275a01b400483b9040516366568caf227d159e0118473081609a4189828510e21fec02d812110ce21cc3fe90730562014420c858d231249fc5bc816920f6076407b85ab27f64e949db85671d091636134802308e610642228035009e3f5c9fd864b091e163464e8ca126114fee745933f1b4946267408e790c96123c2c6506f84d2102c1898285004611cc8378e2f091e462471385ad1e5e4fea8c4c64b004611cc0288419267e12c46c591b110ce21248c485071c5247bc6de5417881609a4189907327da008c2398d451dea313c6258285081621c43fd805b02420afc15e8ecd03ba50560a485ad1ac5504e205867184d241f22c6c05110de219c438858d10921fec338852700b5504618e8fbca81f43d408f540d88ae161aa05c02308e6502697c8bb182922ec2797c0f71e5d501e7669084a80b0a6c7fc53ff865e42129f6c40b27d94fe624985ff1dfd4fc62f78efea7db09749dc53c1846e08ca9dcc29b06254ede011847310e21fec02d886700a2106432593a50a4e4eb201dc03b08794ece01185530ab212b4090934a8c9b054c9bc405d8c9a01747274c0188e6008c21491ff0b9230020c7c1e727e10176326805d08e6008c0c78e17052e4ecc6c793f924a54ece0c7864d1c2e00bc02e847300a2106477a88671fa6394432593b31bda44b49f68e4aa767385c14b917f804611cc468cef510e21fec09e805a831f193402e818f053250046c7418f8c9a063c6408c7f277200bc14281e727264ddc16980f3011e23549d9418f80ba19346408c7f277237b409e847300464d2c3268c8118fe4ee46f6805d08e6008c25684b11c924edc468818f088a3704726812522fd4ede32684b11c92320463f93b91bda00bc02e8e45276603ec07993b71c9613842cd84cf230e370404881532722079409e892700394ede07980fb0c9a320463f802f09320b4c039512b8b524faa326d12b0c9a428c9db464d80ba44ac32693c127fe368c02e912b0c9a4f04716940385125006239802326994ffe8968cab195200bc7eb934127fb11147c9c26b04ae3e4c03782d327eb4e5c9e4c4db0d9a127c19a9272a78344b47488cab195211cc01193c127de4ee407280f51d3a368c9e2848b096a439473f886710da133c4398811086a001c0a180a6a48304ac9f09240a2571934017805d22563f4c9fa829108e6008c21488710ff61aac02d93c908521aac717912d27a6219c439802f1fae4d0411f93b10012443474084451f614fd601793c101ee3f4c1488473004610a443887fb0d56016c9e4c1431b4944ae2e9805d05221934896847327924f6c63b8c791c524fd424d912b1f7609ac0b4817b268236f47d38d8aa7eb174c9fa53fba6de362c8ff93f990e21fec9fbc14300b54fd63558e2ea78b00bc9df912d083e4d549b493c4a793017414885cd004611cc9fa91ff10e21fec02d864d278203dc02e814302924f229fac64d278203dc2e684b509624f266d08d9d0c9a4f0407b8c5d18b603d401793c8a71b380c2e98de28c9b0174851864d00fe4e329f9c02f25c24fc61699392a5a711cc0118d8126d62dba32cc469095619622cbc59725a54fbe01793bf22554fb68c493e11c9222bc6e05371829e4dc2924c4b90a0249229f5c1590aad4d4e0a7851726a54fa62429334a7c738bc9f18dbca7cf108c0f4801ca7bb0c6c06253db8ba6173471553d38d563a4a326c05d00fe380a285c64d0a1621229a1c2390c2145a60929168a34f1c142f5505791d61e12330c66104f9065e1b9835e81b317448e9405d832e017485191a71fb237446e086ab1ba501760cb91a700aa3c8402e847120ae237406c8dd727b6141c9ee81350ec21aac71784b122b3227477a40d9a34e040406c505780ba11c40cb91a71e4205a485193db0a0e04d43b084b122b214e202ec197234e3c847278e8908de12c49a1805d1c5a00a4213886d1df204d490c912d1d2101767908e8911ba017482b93d71b454d0e7908e89096211bc0b4818726863a446d193e71c5a00a49e98426a7cf32ac65493b8a7cb226490c53e38c964f862459334a34f33fc8d38d16a1cb009c87253df812613029eec4710832385c7288e451dea4e9443353db9c921aac74553d9a7ae367282bc46f0a0e015420c90d710ce3b2c42490570c920e1c81d53d5805e01ba34cc6990c81490e9ea924321414f5e0ab9082a7ab141c25c812f0a654f4e4368ef9026a486206cc0d90542079c368806308ba42c20c2c495087e2374301818503024f4659a8ecd009d14de3b081350a6d4f3e3e78f32a79b)) (q (ReplayFast.packedGroup 6 0x1fcc3fa886b1dea31e463b91cb281638a471393e3272207ac9f940819b6e03ec988922b00d203e433184730046106402882df1c0a378c9c68c6918da31ac6338dfb0c963bd48e58487275a02044338dff0eae1d744038873274a133c28484330be62172893d127272123468bf829908e6008c468903122ff45fc07c93dd1dea219c43988e71a7e37ec85e855d282e37fa8bfc29927f645fc81893fb853203e4239802327f64f749ffcef510e21fec9b5805aa7f70a6413480f908e6008c9ee8ef510ce21c484c92a18ffa21cc3fd805b0242015c69f8e051bf621549b1848f005a1574048851702321a3c95053dd81f2378a96bc2c725ad4ee619093dca76f38043538e04a73f04dc02d534d8e3e1c6c3225339a6224ce29a2c31b063e086296bc2cb06bd434e161830ca06301e46a24eada5ae01c236bc2c10dad3a9656d866915a938e677187310e02156a0cbc31b032d377616190309b5f21cc3f946d785360c320d3c7d7220503e607c802f1d5a1b5c87481a704c3096c99b41a781f200bc36b806f03023f8c23193470cc6069c205831108163a04471871b27da16b41304cc1805e43a499b41a781f200bc36b806f02f605a4756922b225a069c01184731c7232cc9a6842919823a946ee8867250a14347659341212e36ba7bac40b20e53ab607c82690dae00bc0379073038a011a130c6c70da21c741304e81863a0c7c1414c0582923012529d0d3243e294c36487a28daf0b0407c4577805e4d1c915849526aa43a49a2843f058a1b5c76641a7834e03e49158576859b174c9d641a7834e233407c41a781f23a047d68013059a069ca088eac9d030a6407c802308e644b47ba826926821aa471785d31dea219c43888730ff6016c7498e811b4a133c8868599273e002404e8eea9c73174c2e68e389edf11cc8358f6f20cd4db64368811015d4d3635386a91d354bbe0098048a1231c348c1445588aa3be429c507d84ba4262805c0350881159e2fe865e8787424486b43bf9ae6136422140f9877e03e42b3900b243a0f0a805c6b3243a15dc74d4d6f8b92357e0f3829b2569351e7d78fc29a73096c0f39377057e42121dfc0f90ace0efc69c802308e60a649ed842910e21fec02d81430d66369a69cc29927b6008c239874f885221c43fd93b700b50efe2b380f9004611cc14c93db085221c43fd805b02420efc0988149196232cc6ea8e8d0a2e4a0c83d92ee877f03e4011847305324f6c21488710ff6016c1df86b30242329c652923a877f1acc2b380f90e9e008c239829927b610a443887fb00b604846538ca5026203dc1df8dcf03a629140bc93fa8e9f0f0c2bbc6a90d663a621e1ce9b0d4e3a821dfc013002e03dc0238265223909ce00b80c681f30a6407c83bf0ace0f0c1398d38878750046d340f981f20efc13483c301ee42640238011002a00c43a786a91a8d0f0e01184731abe402a07cc473004603e41df85670cc6015c1348d6f01ee09cc24080470aee004c090805b20fa1fe41f98759058621641e18fbc9adf239c6b7500ba3623bd49b74d6fa802362c6cd8ef510ce21cc2ae90bd0bde50546cf4d47a8163a2a600c29b05010efe12e80f90ace48741df8d3903ce0a6c10c92b504ce3fe418d870d066e0ffc07b86a9195e42121dfd21d04ba0efc60083ff27710efe6a38759004611cc0ac80f717c2011c2568011236221bc43888590ff60efc02d81310d52374a6a3c4730046351c6afc8710ff6016c0a186a91b49351e01191b10d524db269dc15917c1300612e9099004611cc600886710e221cc3fd805b028604c47418da71baa42f48f78e94980309740118473085243942e491ed1962369c07b93ff180134e601184731d1a052402d87f510d612c48d84c5981ee225207cc29901f21a560118473269a34c207cc29901f209cc34a474f82b2030418d80c3097a44c488e834b068a0dcc0ee81d30b5214f42a281a3093a45c4235874f201509ce07b8269008e004400a909902b20304061911d06e6099c18881dd20fa09cc2d4853d0a8a1274235469581f209a484c8c588aef09a407b80470066005400888950186030489884c10636440c36a86df094248ec2f5831103ba074c32093070b5e15dc34a846a98b303dc023802b004611cc69c91b11dea12c46a340f984d203dc02380310066004484c8567004611cc6af8159018612b48d8886f10e221643fd805b01ee0564060831b026203e43ac8d37077f03dc0ac80c1064645c41c3829b077e0fcc7fc40f982b2316469d80f902fa3efa6afc02b004611cca0f8d3990ce21c443987fb00b604c40a48d391abe47bc8868d6ea83f03dc134802308e610a460085c9063647b47d79404a83b050c0a48d32a83710a4a0cc5c920bd505e2f79415892e3bfaa09d0b90ab94c7e28b927b02b2145c83b8091263d4fb638d871d0fcd4c267ce8ecca54305a4036506f9d0e4cfc6d0458d9e6a08ca2b3c56708164a84984858d050a0a5c1878e2b05861a9c717458d804611cc9ed842910e21fec02d93ed0b1a16ac2d68149004611cc21488710ff6016c43388731c4e3a1485e8e79083e00d4837929382863672837c02308e610a443887fb00b603dc023823f2762077c00e8091180b04c46e5458d804611cc9ed842910e21fec02d81210cc6179c205906f03ba076407b858d09864a4c99f81331af2) (q (ReplayFast.packedGroup 6 0xd494b8e7e9a7b0a4c7164d399a5a0a140c7808108e6008c1498d4b03ce48746af825b1aea172410c84290e1a219c8c188731f8600ac01a90411ac1093612c824d06bd34b60c786150b821d3a621c2bf25312ec632e90008e9f0a4c0408e2c880b38cc71a93e525f10f0630a85ad1e1a3a7c3928af8831f10140c783c120de1d3c0c78483031e2ec42028ca518851d3e0c78d6687832ec40c78405078211cc011874f20610f060118473031e2ec481885c9085221bc42c8059050a11ec14983c098870a146538293188638ac07e825b22311d3e2e4874e98bb443485c90e498870a141498e2b04b64eb21e0ce2b04b63fe41f983c09763063c0408e96831f34e4202818f1762310c03c8c411a56378c6fe8293267d310e5d8818f1a72101487680791bc60a4c9694c4180f236025d8c2691a7210146218d2b1762500423982850626102c02c82931c4e4dbc71890d70eb6167c8d24bb188e6008c6208d9d18ba2ec2695c2a9229d31762588d9c98830a148a78c40988734e4239802308f6310c62e8143283931768768269050a0c3418983ff05260af463b8c791d9a4eb2621cd39080a316c62e8c4308e6008c81885c90bae1774214844910e21fec02d812102624b946bc4c43a1da31061498d8a831f34e42028c4108e6008c69890e510e21fec0c78285229e310a620cd39080a11cc01190ed2062172421488710ff63104698814300b60a4c69e4c41880a34e401184732062172421488710ff643b462093f718870a4c6a24c418bba175c23980231882310c696844900b604840988d2b25cb49ec873829f057a0afc133835ea313001c886514f84ba177c9b390109a5b11ec1498d2d0bbe441a69cd4111a720204814c0791c0534e62029029280209a40408285195232ac186831307fe3ebc1498d391c5940a60408da29a730af48c44c45829236aa202d41f080a120c0118473188a34e420290290b9210a443887fb00b6048407b842910de20b46528ca720f608fc12d8e2b040a474c19181df053e030484f808f057e238a814d03108e6008ca048e868dab482c858448380f23802202cd39283e31142398023080a120c2e485dd085221c43fd805b26c609a40908be109821b54371829f276d120e24180791a77502c6fe448384d247b4883826908ba120a5d8cbb1084d120e07b804700260a7c140831d276d1016134941f1a723114239802300ae50942e485d70bba10a443388710ffa21cc3fd805b00f2048484c840518da37ec634885516f211248b884cb2052453a202d0ed04d203dc69d8047097a004400a802b0182447418d834b080a442483981d309064b92a13c6fd0eed50968188d38a29f11ec8a9855b0ed2453aa0fcd39188a507c6b35423853e1a0aa0fd41f2816358aa10cb23018e0c841af541f88e6008ca0f90310b9210a443887fb00b604f469f541fa1da09a407b8159008e004488e829f04cd4bc6288815925e1507602d87f510d64f8c214541b88e6008c9ffc14923923f7e3ad8fdea05312f4814503188f6441a71bc4690ab534e66229411010234e474b4d4781ee351c91d4d3984d20204239802327fe40c403c8d39084e219c4399099195232ac7018e7f01ee3f1c0ac90bd1f5e38da9ffc269010211cc01193ff084e219c438807910e61fec84c8e031d12016c73f8133217a37448f78e90a7ff02042588e88a06309a40408473004601e469c842710ce21cc84c8ca91956380c73f80f702b242f491d8e3783ba16a47484d3984d212b469d80811c05311e0f58282878340e432b81e7070e1a0c10c875506460f02622d031050a311c12d9345188a38dc03c8ca71c023cc407b8d38a0630a14623825b268a311471b8c551e62079c15e82bf26ee0d7c0798d38988f31141498e2a988b38dc96f826905260a14622807905260a146f1826901ee099c189804707fe31dc63c8f34988b311462393b71a7b40c469e4e37852602049ff85c11c6d50563ad853aa7ff4ffc03c9411810235a29ffc269050a02047018ca919564eda9fdc09127e7052c06053e38b92441a21ec445087941ee07b804f20f6011a9eec0f321094ede07b93ad808e3ebc1894f7da10a03cc7be525d8daa1302519c48f0a1a05dc92e45c18536096c9a28d5f03ce08649bb870d0bca1b4c21186d90b8242c413e8091057e28ca040c08101f211cc0118299275a48ac9db813d00b61fd443584290b9a4f6c12d9339280236829d6c299010211cc01193ad027a016c3fa886b0852173403c8d66a75b0a6404080f908e6008c02b8e0118d231b42e6842910e21fec02d812126d621549b180911f7e45c41f493ad04ca238c079825b22394eb66368c6922ca4e442235165809645940275391883e00d4023801d01e603ec8b1418fa83a016a040c081031e4e3613486d6831f4e3403c80f9031e0a64969538d831e0a6434a525f8bde497a950d1030e621bfc10e450985360afc186418f8532063c1348081004611cc09e805b0fea21aca0d418f810209a407c8509005e45dc97080fb18d231b40c7517f86be4b5c18888d187ca1a82284c509243a0202284c509085e0a6404080f908e6008c6af85c90852219c950887090bb09a484c450984d203e484c8dfa810303e42398023053202049ff8299010250046c5408191a248ac14c826901f211cc01184191b6e03ec040813d00b6) (ReplayFast.packedGroup 6 0x205401d84309047208c4544431850a3454160802f00e61264689806f02d233bc445826504a6228c218850d19c532160928e1f05262052615d05b1125206e0178073093234346768cd300de03b440d826504a610c46708089235a207440784fa903700bc88c8046902b41640928d051be6364c01d88151cbe0b04092802f00e61264732806f02d2399c09b881b0896228e26792e910f2449240dc1251cce016c40d87f29117011c8378308903721cc89c45cb92da07dc4bc450b8d4e399a01dd1c7007513ee01281390652029225bc0d709c100ee01d881b024a40243548e6c807700ec045c1251a0900ee40d8125102a387c6c981251be603b414b8479026e016c3fa888b101e1fcc43987f9105a00bc0928c85191201443548329014a02bc0058007001a022404584b70da607ec6e285cb26523994245859b0a16229c46c92c7221a13ec01d8e5e903704948c58e6884070ca41014815902a33440128cf6902b008400f8d888da7050c1948ec700b5049640a812522ea4c44223938d024b471c91581251a32206c40a9341262200bc3698fd6903730ac092881b1113345c3538d14903730ac3f188152622049420c802f04d236dc97080e501f633e461a8c311a2e342c69e8cef0052472c3258ef508be344c433859b099e4fa44448ce3096202448938d108ad7133c0b6856b0a1a049c45088a3103621dc8c48106997306fc7dd4815a38e20546969177005e4d1c0928cb9186a30c47664cb984b645dc1628cb89a5b3f040928cf8902b471c7e08c2b024a1f8c67c825b1a5a0b0440a4d2d99aa33bc01790991a5a4ca44438ce29f83471c7e04815805e43a440a4fc1824a48ac68c8c2b0fc63f048098ef510ce192c8968125083200bc160806f02f6344c9f08ce2a02730ac0928d16a0130b047ba4fc19f8212648c64fc1824a4164696403b892a1114265803a985730ac134910b088e04948d182c10cae3a0461a8fc0985740248c64c29985630a41af5009892a00bc8c593369f2b0b0487c4edb884611642338683261e1a026bdc81b114215b269ecfe3059230d46189190885b21ac216488f88de344240ac06f088e3e5227cc4f9102a223a696ccef19aa342c6898c458b364822523d29b009d15de0938cf2880b16f42e88a46824b0494202934126221b4c2bb4a9383024f12202c125119a02046bd8a93188a34b4092912d05261012696c4730046016c6969348988b050c6224a938aee34f409282691af600bc023802f231a0b040378f75038e06fc549901d0db61b242624d7b8aee462c69ed059088d32e6017806f038a0c42655c40b0b5a0772632c131029235ea219c4cf08653186970919297074c5495e867e96bb18dc3f04b4d99ca011a369c269088d04962bb8081005e4634160845708c61264037904b024a0a14369827f002e07b41c383e9169a09941348045170618ac6308c6516ba11cc09e8dd1234a3a44809933098cb09fc086911c98c302048838e02970700bc04082c1231a118c24c806f024a0a1436981eb169a099482584571a7a0a1413f83e9070e3a0423980230526362c63c8de31c5204dc2188dbd2662207443590c508512d768eb8684969b0a141864125a31a118c160904b005e01bc24c84570aee02042398b4d047e09941298269008a4e4c0ef81ed16ba18ac09280d905823a048258e2d18f20a7c9978685086244ba092c2c11d02412c092462b8bd21c343859052824b020423980231c563a5c7008ca71d1e474c14f932f08624d6c1c381250c564cc25aec2c108c63a04825849908e62d7406c816918f2362c71484311f4e36f25aec49902d211cc7158ca71d1e36848e984311f4e4d6a5a6c02f008e02048c690590aee111c8c58cab005e0b0403784631d02034c9c981eb169a03ec1af83e306212d3616091188aef0b040178b5d268e15dc804825304ca01bc0c08f3d02f601cc23182851f9e09fa369d18d05822d322bbcedb16ba15dc0178fd7225a0204239922b231a0b04231806f1d0205a40bd900916a24a143698cb918ca3e9c6304b5d85822d725bec0f300912d76915808122ea3b6c017807316fa2e0c017807308c645d47408b5d1f812e0e23190e90bce0a1474e8e2d1cfe3a5c13e85d10be217b45fd4b7d96fa43a476d922b20122d443694b81899e2fd25bed0e91db645d404084732456380c8e68da3267208fc74e8e2d1cfe3a5c8ee8e2d01b23a5a5aec29318f11b4e01780730932118c8ba922b053e4cbc7408fc116ba2dfc86886c70da61c6c5c185e917021a4c5be86191979477600490b6a39b11cc011813700b61fd443591a59c5a16f474b44dd8aea13727e0c02f00de0a7c99783e924653cf63688f3c9527118422b901d1f821562530ca9514c2158c549514fa61601c288cc02f00de0c44837c0d3208f0df407f5035823e0592814cad70c3a2b623a7c4bd0126030a1e0d4110e9e063c0409029010211cc0119047078240d4744805b09624d221e0c0f7195632a430a815920f6351c12d82651e5e179c716911d0ba202441e081311ba1411ea008da2a08304c40a48dda9b5712b49784d4b82b24c7a69cd1dd023934b625a84b11b551d3e0c78d2d1a7201e46a5874e9c6b473494b4e339ff2358612d81e7208e357a6a5c25b050a020423980231c06079c90e8d5f04323a742e4870d08520cdc43393bf10e6))))) (q (q (q (ReplayFast.packedGroup 6 0x486c5158118a8771d840a384b915cd50e61bb83370e1a4ad2a1bd16d262908be18d88e2845708bc1155435a432443c8864bf5885e17c42678611096e2fd2a19c4ed16f14c7e07b928c889f013c84a844f263d50c62398428a85f195c151903903ce1a0434185e30bb61b543a38fed0dca147c235542d8e5a3c0c37e867ca857211c34e507b84b641eaa14c2c325a148563a392150ee95096108935c845708ac00e541f8dd6188c39347898d221eb41ed872711d61e223cdc2a12076117403147498e921e6a75ec5d31d795076011814922453c3e11682dc856b3c3c15a4eef89363bba8fec45d23f950461bf8e38840b152c3bc41fd8cae09fa002c205000a07f2a04c75121614fd685e90b91de915ae242856a961f2c3c5ed81ad16312c3e0dd81af161d4fce5db839517b515d62ba918ea7d311bc77bc4b11dee14ea7e5c4711dea0b3443684531f950b3601482cc944b1b2436c85ea835728940d553e58dbe1b2c2604a25835a06dc512521fa43e0c425abc61f16ad49de3118de7a4ee1c9a5aac6290c3a188c5aa4de19bc2379c2e88df8a7c3185c9e44de18b9a173c6f053cb8c663daa9e4c68d27494f169d293b18d123ad29d7c6910c5249dc8ca53ad8d224e963c286bd0d87231447945f78d1e1af446188b711b617dc3618726a5eb4bd433e539f81ee00d42228048a733375c0b492e8a72f0f8c2074f93a1523e4a9cad10f248928c60448027025628c48ff538d897211bc0138147247d3af614b842c85b70b6c75e44a38946128408e536f88e24ec29b6c8b7118549de93b86bca6cf08941738248a6bb0dd495e535b86360dd41af534987c607240d0534784224aa25cfc3b7074a2e7a5d1c39707620ea45d1524388de490a92ec4e524b910b6239842c909b11ec426448788ee121a9a2c1c1275d18162ed8604a35302448d443678df60d9a600c1e718014cf60189396a2e70aa480850d986e24362833c46f20cd036e06d917283e300940f84f999ae63e628d7c469235d406e0b5872b8b4212c42378507203648fc3958892a67302448d480bca2531214894515d82d64572997c14d21014ca60ab9080a63f013c84a911d042203028f0c03523c14c6620d93a4a62f064c1c79316a623098c84c4d3d806a3b3a329c5d71a7918160f486050ca54bee3b7935910994b960ab90aaa5c3118c33e52d382920b2294cc28d2815478e22d845724fe478c5bc528f8a0e164c942c17711494966433887316f1105e92c807b082d2fa65f58be924bb13ac5f8522f8022012a6d4c299245d1b8e6d486e305e1496625a84b119ad491e1f083ed03b530963e28c2497c71eb43da87a917c530963e08c24a4670c141bd93ba885b008c216805aa45711fc87150bf88de42fa904c51702a61552894c4cf0b264be492c92faa0c7443443c92e8909b1dbc894443f806a10fc979804a8e7705fc92a46678b56418a2ddc5bb0cce1cec42651dd88ee4d7287ed0fd078d3ba623d8ee8a3a700bc98c45c5846a171430751cd83ce4e628e5c037031d229624684cf114a2de28e3d3c909c1469604e9266a32b18a48d9519381ae10ec8b9860f008608d400e519186fe1bfc852c7dd0e6140b60e88ce508260f84186436786ce02841964f73851a0a4c70a40bd898602448248da90dc63c2c79a8f73017a03cc1af82f103ca087400e870b1fd93dce26180911b521b8c78591311fda40b26d4c6c724b91b8e37186cf0981347e50f8a3b073e28e260ecd1f1b522f643da8c1c9b531ecc3e48be49a3f1f143e187ad17b9035606980d500e1194e32985c699e714448528f7310c9336603983ed00e104de09b933d19e504de66c8d1f026e36a266cc13b027e33628c6c21b06ea0bc479a8094a31711ec3b7920ea313129c06d8098a30f1c043985177863a40e289ccf1502ae44e28bac31b064203dc9f951398d9e1b8c18d83210982031a7f9c4971fe5449e154825d0bbe088288cc47f1e393b1e0a78ec6a217194423d9000a21300dc02e50e3829a0182132c31d06420992862c0410039422e288855aa0df0c7c18e9246a0b719dc2f5434f869e0d3418f831d04f60a0432e82dc8407009410150138552404a82cc31f063a0a7c923501384b64d12804c47b22893f1620f831f0642422a7e0c45b023d3b1e28b932c9af711dc2398e629a7b1774884488b8282222a40ac471102934b61648efb0a751b862ee86e09a1b2d4494485ed043533b6230855a911f11cc4474ce190e62032669d36d084d33061bb93ca885b10b43fa4c898ede19fa642c16d235a14346bd4b7d899e344a466c191262d22a61b882429147051c445c7610a7500de01b88cd006e00bc1609394824b007c9cf4037806e0494645456f89323b4a243c14520d63bec9224037a45604947358037005e3e7422f918c84cb05ec0388461023d022e24387810b32133c2b74037a38e00da01dc29f265d00de01d803701160992218c1310591099601d9311024a397a01bc037262200bc9a393411f8a238c13290e327e900de24c803723960d148c842c980424a3a045c08b0076049401782c100de4e4c0f591951be63714092802f059201cc24c8e65099e166c8c342c9a62200bc16282c918c209a4471844716f900ee218803b05824a14660481b86522ee240ac4791a0910c68e38125190a33dc6428431058243a440d4431990a) (ReplayFast.packedGroup 6 0x1eb45834c7395a61efc3d48af495a72c0c3e18af28cb319643504acf959e2b6c2948ad298af315c6dc81351c1531be1bb905c98ab0ddc19a825b06ee3e2419a822b18de4d3463980372156315403c8c3a98df0ddc18d840122ca0cda632c06b1989315e0a081271bb12d5e8558b5684571854909822a96af336c08e8b5718a711849ab4a8f95b62aec1d28a8e987318243288493163e1a82610cc210c5218745414c21950a187c57f4bc987c630825acc55b0b6d2d0e25587530dc92c7e38e83e5032d09ee1bb83370d8e0c6c3518f1b03ca50e2115cb5904f62f241158b1f061a085c1bb8b5504162cf461c823b18a64b545a1833698a718a44b04b4384560cc4366827b17922c7c1868217167a2d549648bfb03a246343148b4298731c7c115861506ee065c1ff804301fe2cbe05993e725aa107c3074b1f979209ec01c830318a22d543868f890c5218745418b1f07462cba5e4c27b1792314461c8b5498a30f8438f8239032d30e61158bc904f618541bb831b0e1a0cdc0598c391052010c628861f12ca45b2628ca0f22d930e638f92d71e092f26115803916662f248ef4c2196ae06625fec3e307fe41c466d4bc984f62d64115820b042e282457c8b3d17fa2d6401c8bc91eb60e9c6104c2783964ae213dc22b007209ea5acc22b00722d6413dc305060e081c13d4c1f8c2e188c5ff4bfd80864b5208ac5c90c4604525fdc37701fd2f2e6aa8bc780f237ca5acd41904552cce05c8eb8965b2cb45998ccb026a335a599c12d1ebd2cb60a18c6494ef0ddc18d83370d8e3b340f292b494570cdc3668098900705240a18d948777051c66a422b86ee0cd436586c7253602e495f92a9262a185401c822b032e0f8c1f283ff10060a1451583bb285218321ddc3bb14ee2f1c1d18af694ef29dc3108b2d07462a0253bcbc907462be2515c377066a1b2c94d80b925524c5430a8a2b1706011453b8b1397fa18745fd4a779bc2185c81481a91625200e1bb92a9262a29dc1838045100528ae7598a2b0c1d29de1f28377066a1b2c95493150c2a2d54307860d1457124c6ee422b86ee4a6c05992a9262a00e4515822b15d62d5230dcaff0c362a121ddcb33074a0eec53b862715852cce59983a3150e189c5814b339796186c5994b579a72045a54bcafb15820e9454b4aeb846a2baa515c01b08ce28ac182828294572d5411c878988ce1b5e00d8282822b25943128a0880730ddc1ef811525360cd405c86c70d92065c90d81eb0f121b5c30a8a2b057a2d5c22f801508b211942338f2304fa1a8c0e28307007208f40d08ff31ff52d5e0f583770636309a5aacb5516b22d5c60f4a2ba5360ddc51546d787be045494d8377066a1b1c0cb81eb0f121b5c515c0f708191e261bb831b083e35cc96a46d787be0ddc08a83350d8e065c36481eb057a43e490d86cd253602e495f92a925920c6c6678c390abe47bc7dc851d19ca094c79a908125aa116413c86d70ab628ac2978c5113da1f543c44a2b9456341c09e8df498a314bc29689e69873065c0f580b9063648ec05c837706363cd401b92d5034211947914aeb84764b5201cc1eb00724e4a538c141052a1d847e54a2b878234423c4c6e91456139c4ad89f10f12262a515c9fb131a25743c4c3710f111b5e4f7851f93f2139c50a4279924e2494273892e822b0ddc1ef8a2b081a079c14d81151e7a0af4330411586ee0f7c515840d14e2147c5758215022a1b5c0d0411587be28ac6728c39022a1f6c38e871f06ee079c2068a710a3e0a6ca1c8aeb042a486c90e81910b4e42ac576827918a2010c96a8459123224cc49689310d0619b43468cbe98a31c6c38f8645105230ec2418c54987b32d461d8c53197509e613c830c98730ddc1ef8a2b081a079c14d943906620c6c7f68c279e6a4b5208ac3df14560ddc2068a7121564b241ef8a2b06ee1034538851f022a309c38d872103ce0a6ca1c8aed18723e540d08fb308be4b540218ad324ba2b4261cd2c907be28ac1bb840d14e2147c08a8c270e3a1c6c0f3829b28720cc4672877b0fbd309e80e91fd1f66412c16081a095d7357c2064a719f121c346af451f94e20ddc1ef8a2b081a079c14d82bd2872198428f921a94e30ddc1ef8a2b081a33940cb8f3d0d8e486c19b8f891f7e3c8c14d845b08d21474796920705822bb461c87db26b22bac6288c2d186e309c61e81710ec229c2628cc5718de01e46284c5798ae01e46298c7498af315c629c2990ec22a6a61cd20715da1c743908a7315d52bb65768c2d028230da576c149027a31ba575cc71187201e4629451f86b60cc418d8f2308ca1d4428f8aeb25aa1b9410b823b0cbd28ae07b8a2a95d7119423492d5046e3cb2539ca7315da2bac2b48af495db15942b18aec94e729ac534856114e50b1601c82c500dd50fe3a3921a945707141ef8377066e1b1c0cb8a2b04e251040e5829b210650fc5ddce3b17763412a22ce3b28871aac7355441807201baa1fd2c906ee0cdc36486c70d9a0c6c1ef81d1038a072c515829b206e09c410890832436065c3818f5b1982079c07283231e6a012c11e918d111e50f43ef90d10a3a04640428b4505fa363c25a802701563ca4872543d847a18043049336a31b10ec26f4a2b87be0ddc19b86c90d8e486c38681e7063628ac00c918c945707140e58377066e0f7c36381970d92)) (q (ReplayFast.packedGroup 6 0x1c2438186cd08b604dc115804510763abc15d8b1f1e3631cc41f483b8b0e162c26f83e52721200e1bb80b314551d1660083348a4307145e4422f8a42100415c845906ee142402181d101fe02cca1b804508ae1d14186822f18a21c848f692a68e8b148415c845906ee142402181d101fe02cc96a80390636082c19a86c705763c6a290c2b908b20ddc28481d101fe011422e8457045616dc78a902d14f6120c29042c5874a2a5215cc3770e8a0cd436382790166142401c831b05723c6c02182bb857a07ac948828285731a8c1bb8745066a1b3496492bf255215dc03081370a1208ac15c82bb00d220ec162880307fe011453b9099199e20fc2da908b0b6d29de73b91cb1a4d200e4018278907f29cc2c48d21031e39c241dc27907ca200e07b8ce4858b1ee463a42bb8572142435183770e8a0cd436586cd0d8e4c5495f92a90aee018409b822b06360b1458f819707fe00dc0228521057642649838c730b6a333c24b917f08d2163a162c6a306a60b1467281d105761ee456942bb9ab6063c66442b98d460ddc3a283350d8e4afc954931504f215dc09b82df007224bc5618a6f15f22c0c40183d5155a01ac41d82b904462bac15d868f15fd0ae609b857704f21d149548377262a2be495f8b0310761a8c537806b00722b0c1ea82df163e2c1434882b8907724bc41d883f116e23d43c38f8b15fe2c145758b1e900702cc18183e1045d1d161bb92c9026e15dc13c833110061424021874490072494951892709ce139449790a512511d160f392d484f309ec1bb83370d9a026438687030d8e14242bb929b026e4b2418d8045008603fc1ff8a771d9a0c0c1058f2b231a09e400e457784f6072c05c816102be4a6c224c47d1e1109ee2848039089201142bb8f8901721c3494d82a71e1209ec87f8fc08aef0184855845b21e24a6a224c039089202cc05c9071038a00dc5e4444986ee112407f448389063452290c037198a472c6ab444986ee0cdc38687030d921b343638f5b253604dc01c831b03a20ffc0e281cb08164dc41268ffd0f3e200c757828514e631cc7518d211b5a4cfc7384137845600e41bb831b02421484224857715b21d1494d833704f6191409b86c70e1a0ffc12688028e8b15dc0908039016641c48b8811d038a116c3a24ad98a4241fa2bbc5210242017c224822b0aee074407b8abc845f0ddc0cb822f27820c3255ec12119822cb255dc13d026236ca322c3770c89200e838811721fe4a6a2ecc1e50435112613481210a1200e41bb88030e1a4c5410786370bbe0cdc22483570da21c742ec8abb0ef61f7c3518ce520e242ac55e8ad901f2410256cc14919192af61ad8357186e04d46144abb86ee09a44019315041e1c3419b84490bb202cc090850925922a3c021916c951f116423285548bb30d5c0908509259207440218ce521564b543ed8aed08b211942ad444986ee09a4401870d066e4c542ec820f0a420484964831b151e112418683e1032e08dc96a84591fda15542ad876720592a3e1bb826910061c3419b931501661484090803906ee0c6c18683e1032e03dc5ab48038a420c6c8f688030c824aa410d910303ca3c6a401cc6f0a43048429081d1151e200c07b8cc0951f42ac07b929a900700e411583030a42071440180f71659200e0909371023641c4230845b00ea018440183bb8776051c68843bb8776335a401c18f10051486090803906ee148422d8a8f023a02cc07f4a8f951e0a7466d4a8f8a42117422c8457045611f42bb8a7b860e14241bb831b008603fc84c92d50166082ca1b8335255247b4365864103d645fc309452182424b242908a7b00c2336c2ad84650a4229ec18381210a1208ac96483770636155c288804301fe018496a80b30aee082ca1b91ed255216d455d864094f7048496493790e8b0ddc07f812100720ddc18d80b300c22ff45768a7b032d1486090803906ee1c2495e8f5b055202cc3a29171023a14843bd474582420ddc95e90ab04162a3c15482171eb61c24183822b25920c6c2bb8cdb23da15548fe84650e8a11243ba85c715772bac78d4a8f9eb6142402187db25aa1a8c672845f08ca4a8c1f2858f0b6929ee838811d038a314c5e4476388ba38da284c22b00724b2428486e70e121c0c3868c3b253602e461e91711e2a318c3b18307151d227e5488abd074a2b9a3b1c52514f62b6455d8adb1d4a43643dc873d113e1d8a631c55703a215dc1348646987b142461d929b01721b1c18d923b18ca30ec94d80b90166142438687030e121b1c11580390636318c2008c3c98c7339465a83070c8e0a7467283e517fa31cc6318e76996b017c5fe8a8e98cb30ec94d85090d8e0c6c0e88c3d080216da631c037179241c42bb8c3d07c2319261ec8e322c930ee768837700721424363833101fe0ffc0cb8237197d191666081d101fd14261bb8335007240e41bb83350a120cdc20591030c8a00e47c481c520e242ac1ff80b30456332c3bc8ce906060c1469c8197196a318c61d8133187934e60f2823704364f9c2f24ce986ee0cd401c8cbe99970ddc19a850900723e240e892c923fa3002322c25d0c8e191410b8c6e997f0a6c8ef4c65806e2a8453291cb18c931be628830c8aef31bc2bb8ce898df04c409e8db898ab1c6c38e87de8a1331546728377066a31bc2844cbb8eb61d647374c759606) (q (ReplayFast.packedGroup 6 0x4af47ad82c5167a308430a804303ce2cba162c615042a30847a185bf0c1a30e47a4417586ee05d438482c50fb21cc2162c13702ea19bc3a2874314d209fc13d83e306ae0ae458f803906360e943218fa10f4a0ddc95e870925920b149ea83c915de098c84c873d0d8637fc15d858909be1b6c36f84a5118e1554309877b0bbe1902162c2c514924c4457747a78d22488239ecabf14ca2bd2361c1af09e2299a321c13702ea190c7ad466f83a21f6c20943a584fe1d143a18a6902ea3d6c09b8af1074a1e94321c0f708250e9613f827b0e8a1d0c5348b1f160a00e4561873f05722ab40ba83c9275a0ddc95e91df155a4b24a1282e7150a082e2788a7c82eb082c58f8175026e0e9407b87df0825157e3d58ae6874b082c3a2874314d24b240ba855704fe09ec1f182b9163e04dc1bb80ff08061e9a162c55f096e29ca105c17506ee0b148df87450e8629a413f827b07c60d5c58f813700724b2418d870325520cdc10582110e623e8490990990c8612dc53983a48c870f8c1ab858915a6333c02186df094a352432143a58aae0e947048d1d00fe39521d2cad300862b3a0bac377058a46fc3a2874314d209fc13d83e307920ae458f813700724b240e884130f4a1f741d281751546298c5588aad15521bdc3378a75258a235c7bf8715242e157c2b486890d1a2a945558eaf096e1b7c21d86470c1919be0228aa082eb0ddc96483c9237e0e943378ac114da2bf45718af90de605d4540804515a905d639e83170e2608941b892c511ae21447bf87f10e2a05d41c6466f86ee4b241e491bf074a1bc43378b050d862a241128371258a0ba47ab46c3808a2b72337c6690d223e2c47988c505de1aea1d2cac5160e2abc5738afb16061cfc37b86910f0a23c446d92c5150e011456d42c58e8a1d0c534827f05722c7c09b803914de17241d28a97058a0744209867f0f4a19bc54d866b151519be361866f1517477c2a146c3953a1a447c586690d861aea162d2c9113e155c1628a9f0a522b842788a8b15312b8633781fd1cb12a7e2788a8b16052a5e01c827f0e8a1d0c53482b905de0e92545d1df255129be3a2874314d209fc15c803906ee2a5c8ef9314874b2a7c55783a515151bce37686f3160529a60e592b68e872ccc3a1847d1e2a2c4a532c73f15ea2a9c5708af114fe1bb4348905714bf18a4962474394be0ae41bb92bd0e124c348a4877b0e863f9a52fc27f04f60f8c15c8b1f026e4b2452f841303a2072c88187a794d21e9c3d5cb0309e22bca3d3d1030f562bd45538af10f4e29923d5c4f10a5229bc5828bc90f5615946b8931d1d4529a65708aa315ce2ba43d58a6585de394a52fc745100609fc13d83e306ae0ae409b831b1f422bfc52f9231168a24549648a6706ee29940228b43066a4aa457786cd14de42642738ccf14d12d163a2831b04f60d5c7d08aff057248c4964827f026e451c5a28aa3155e2d5c5b08bfb02d637025fdcdfd096237a25b0c07d1bfa12c46f94b45963e09fc3a2831b04f60d5c7d08aff14be451c01c813705720f8c918806100be115c22d845d168a01140358adb16af35a43b08d62968b2bfc91892c906ee0a84141833525523b543668aef00d61114667858f0b6229cc5a282e71aa10b1655f82c515e5297e30a83770e8a0c6c13d83571f422bfc13f83e3057204dc918921316ae4c54136914714be2aa45368a8105ce01ac6a64a5f8c2a2d845e4862714ea01ac52f4bc994de01ac5564b57863609ec1ab8fa105421d1457f805e9687010c00e820b00bd2c4e7f7929a95ff02e40b0474584f60f8c01c83770e8a11a4613811a95df393456ccd6700fa38023a2c377184e1d1254acaf115de189c53f4745857200e413d83e320e23ea494d427f84f60f8c01c837702421d140e8827f20e203fa3b1cc1f162509fe9648745026e074420987db02421d8c22e837700720ae4030827e8ec70ddc9648039026e0ae43a281d108261f6c13f81210ec641fc8df8a7b24722bfa53dc47f0cf91d8e1bb92c9007204dc15c874503a2104c3ed827f20fe0ddc9648039026e2c7c15c874503a2104c3ed827f25d629ec54a86a10ec52a56090908894f70ddc8df92c9007204dc58f874503a2104c3ed87dd04f60d5c105821114f6010c56980fe8ec72af414283230506077c3b18127026a37bc3558e0e8ec71d8c56c81411b611d8e23885d31dd509fe0908cdb0ec62a5413f8fa9055d2a5686e91bf08f61a0a53bc45719d91d16090827b07c60ae401c92c906ee1d1453b9071152a336c2ab91fd1f524af257fcaff028204d46dd4aff9c1a049c6ed4ad99bca049c6df4ad3866202cc18d92d527ce119423392a316852af655e8df5024e371a55ec141026a36ca54ac03904f60f8c0908a7720e21d1478a905494f72cf43238c5694ef1d145fd45778aee34423a2c27b07c60ae401c80f7024233043a2806108b6046c515c83b1b3a04b46e5483f9b2204b46e1483b828e04d46bc474582422af408b811b002e11a414145778aee01ec0a18d908aef050c69945219b22050c6804509829204d466e42bb88ae116c2c5427b826e0ddc13d42b9826e0ddc1f0827b881a065c363827981ee0cda117c3e3033908ae1f08237032d04de28480430572117401c83770e8a15dc8408279007215dc13d880306ee0ae422b850906361b1c8028521045e) (ReplayFast.packedGroup 6 0x4ea4125409580620252250c4a109812bde1b88369164d2bd61f183e100e92bce1f0830508292bc63a392151f7e3d32575cd8f02b23922574cf250cfd2b8e0d78ae180d634fa123c365048d2b761ef8ac289bb037c26e4adb8c2e2aaa34bc6770d2d2b562a78b3895a70bac1e683fc959f0dec183840e958b103c14f8f8c9587072c7f04ac186f60c1c2064abf86e61032558c3e106061032556c36f07fa3d54a0f4aab8d1e1e1c9b686bc95533d5c86c4aa79ae6110a552c0a3013e23fa551c373081d03c6078803884731a6c11c86a0954337742f64a9f8b8a183c211801c953b194434d4a9b8b46505254cc7650cf92a5e3298eee952b08b43664a8b909a1b848f34a8983024b6a095c1450256372a541c349068a068253fc0d307e23b0a329c51308c2194a53cc3df07c23ef253ac40d1fc23d62539c37306f60872537c467003629b61ef83e1050529a6152902a94cf00540254a658e0e1302531c2710ea529363b2876b1fd929263dc89d092471c2419b48c78112141c25c90d710ce21b476588111df249322bec57d20890ba611282e91151227e05c929a91070f8c0d048518a02122c8f8483f897210642998893112e212443586492192419a020c25b00823b5402782190e1a3e22401c269053a434a3f8c2bf21f11eae14f83128e931b5434147458fa61e72378c0e1267916ee37885ba833b33640ce40ff8b924372068c0d101fd1d0e817822115fe3f0a39ec0230266141c91f473185fa0bfc53c46f386fe1cba36fc3ed21391b361f6939a8d871c0496e466f8f9e103a32cc703255903860708a4c848f1be40fb8d09048d127e24f8b408c8b1d247ae8682889b114c2268593096214c2321c643006600c49e846438092012c12b8ecc8c37151c26045d98c96123c441431f98fe0c7c18e861b053a176230dcc7f20b2321c6548037186203e463480791895186628088a48c1b1e0464245f997c630945f345f7839201c22ecd295233516fe41b88e1258915de2f889dc8abf0c6c1908eec8aaf30c403f8c688a533aac8848c868417082c61a452199aa310469843d58ea63fb21d2c4590d0617aa1adc22704910b1666f8d07025e3342105c20b18d90ae61f183e127a9010612d804084ff07d4715427b80ba4a1a13cccf51a8201e46ef420b80fe32020bac18f179504de12785d8822f05dc9214041a05e012a01cc377026e01041a9840d007203dc127929a80730ddc09b804106a6103413d8377026e01041a9840d04160ddc09b804106a610340e581d12592155c01c8279022e05d45e284f1179905d60ba8377026e01041a9840d0396071401c852f057209fc59842b982ea0ddc09b804106a610340e88039057213c459542b98a5e0ddc09b804106a610340e581c5007209fe17e827f020203dc41f411782ea0e9c18b827906ee04dc0208353081e1e9420681c503a2088c08b8c1b16a6280c58c87130dda0dc41ea82b915d6306431092c511ae237c45987f1106a033c60982c5066a07bc12342c58d9a1c3426f8c17085e17e215cc37106ee4a6c19b81ef0e1a305c31392c711be20d4123411782ea09e409b837700820d4c20680f7007204dc1bb804106a610340e281cb03a24b242ab8a2b0a56045c08d801108c2116c03880610aed09fe6e190710236148422d806084f305d41bb813700820d4c20787a5081a072c0e2822300724b2413c8c0d17862c5c5a4810306e20e8c5c591bf1816189c96388df106a0bf412181ef253641c46e0427986ee04dc0208353081a072c0e892c90aae05d401c8279074e2f0213cc175026e00e496482790a5a0ae213cc3a7165105d61bb813700820d4c20787a5081a072c01c92c902ea09e413f8755058a2b9453e86e9258a237c46282fd0d7e227c33491bf15c50b161bb813700820d4c20681cb03a24b2413f87550aae09e40ba840f0f4a1bcc162822315e229fc52f82fd06e23d5a162c52909e22a1415cc2fd1c9109fe13c817506ee04dc0208353081a072c0e8835b259209fc16292bd1eb6079415c92d504562a8c55384f115590b16964855e84ff0ddc1a9840d03960744964827f0abe072c0e88f5b15d60ae6492892909e224ba13fc37706a6103420787a50396088c13d8b03150e2c041b882e70bed09e61bb813700820d4c206820b8e0609e20bac615242605d41bb813700820d4c20681cb038a074496482b918a25104105827b81ee3d6a105ca950aae0e94162820a82eb0ddc09b804106a610343868278808305d430a921302ea1d143a18a69100609fc09b827b0c2a0ddc1368041008a081c21cc92300390b163138afb155229b4571852900d60b121d2cae516062ab45e48a850a520b161738d4e85730ae430d8af885730ae4540861915050ae6310862715ed09ee0ba87450e8629a413f82b906ee09ec38682c5262909ee13f87450e8629a40ba8c210c2a0ae409b803906ee09ec19a86cb0c1a183c61c88e884f709fc3a2874314d205d459e8c210c2a09ec1f182b9163e0ddc1d283370c8a1b2c306860f092610ec35084690b1e03fc0e884031f362a521d2c3a502ea18543a2880304f60d5c15c8b1f00724b24021833106362b4c9f3801b0b8a17b48c984390cb10e9613f87450e8629a40ba8377257a3d6c15c8709058a0e9430a8207008201145978762874b0ae413f87450e8629a40ba870906ee)))) (q (q (ReplayFast.packedGroup 6 0x3302705c8fb1922256464789d707de48347058df513a1382e21087c3139615cc4e484e7138e186e383861a992323ec39789d7192238245244c9191f632444eb4c8f91f6382c4ac89d708ce006c7408283191e383c3e28964991f323c4eb4e0f8e36119c22c842308be1d1c82194269c171cbc23384230036117c74082831c161c6c31c8e0921de1d1ca134e0b88ce006c14188fb0e5e275c21184211c1627446608ec1108e3cdc9328dc30e0e1f0c4e389cb0ae63782705c72f11f6382c4eb8cc108ce006c1418f311632275c76092651b864d7423287c50f920bb44d58a011c2a3b146ed832920ee3632705c46700360a0c4eb845f130e1ed44cc8ec124ca1a7c3e286331329382623384590c7219f26fac3831dc5379617f89869bb70fdc1fc8de891f72c64233801b11f60dec6ed4dc388ce116422f869f0c5e19f26dfc3df0f1123ee58c88fb14dd36663d68d71a576259247dc01520651cbe4eb872f11f635c41bf837b1b86259a6b8c9d7149235c4648c959191f1f044b348fb8e5e36fc6c48b191c7e323c64889d708ce1164211845f0032410c1fb86b11cea1a6c3a08f4d215e23ec4ac899d138e0e046cc890091f700641bd837d12aa256c47d8d99818a3662597c4e7138d1cbe597872e9bb31d1c7a64b2f93ae362458c8e3f191e32441fb845f08b2108c23390431e7e37644e886b119821f0c73a874113962cbc3cf90af0ae6271c6f0c4e71391376e9dd8dc7081d1cbe4eb872f1492376658c8a6f94de103a6e3c3df0505370e3dc89649b7f17bc6c48b191c7e275c6df83f71b7136fe211841f0c1e36ee1a38f169b73108c20f89cf1ed625626d9c423083e281c7b589609b6315cc26d4dad941e188c5034b2f88ce108c22f841f165d36560e880469b13275c58c86b91c7535c61c1872e9aaf1c743a08fec99fb02846c44cf79ee633f41438cf699931bfc2f44b1985be0c7c22c89d719922c6414f8edb1aae117ca174d5799221ab464a4d27941e1eb45094c65932a1ee44cb4b199992119c22c845f083e49bc6ab8b19191e31945a18d272845356e23384590d060c0c5244d5788ce1164a164d4988b2108c210931b0bd2447a397c46708b23cfc39786ff0cf934e61a186cf0e5d2c6622f93f1083e332416f831f08be119c9378b1918ca349c5a14c6588b2441a58cc9d719920b7c18f846708b2108c22f841f0d0619f45248c651686183c1f2834716321042693c46708b2108c22f90430e823d4a664cc8b199134864eb8f4d25521d046604d1d802a117c18180729a0f33b450087b91405332623384591992508a680c9310f7224ba678c465003206fc81a4ced8f7e1f0c50a4ce993b21efc4f04cc985be0c7c6644cdd934a1edc4d74ccd93021eb44be4cc9999233322d1c5a313953336233801b053e0a02660ccc119971ed43e28a169993116421087471ed2441a662c7b50f822862660c9d50f5a2742524ccc11492274a660c7c50f82285265ac7c5140132c65b58070991b32343dc87c1125e073c4e84c8d926228540e787c513a531d69e4897a95e70dec5794c7388ca117c951858e98df187430f896498cb119c22f869f141e0c04314896298c708c43094a698e1208724ebca6913ae346c703807f00f2394c01b8d6c98bb0e1c9984a6988b2018c14e8a6913ae381c7368e5300ba01f46b64c57a346104a629c32918213146387833a988326741d089b0987b152405d84c2987725843148a08986f0e5c1ca896c985330a44b783b7138130a61ce83a112fd2ff600581fa93af275c7364b1988be119c9378423002a107c99b8f771ed62c625b7c37115f52c6634f83011db5275e4eb8da7083e005458c8615088e3f5a58ccc291a362c648e58e5293af2c647298c291a36107c210809b186e2dbc36484c5096a275c223861523952dbe2398c3b0286008c5b7846700362ff261dc41f1d0600649e6873b1ada3a5461cc02d18b930de58c8e531852346c07c8e9f063e3a34a058cb308b2117c149942f1c6130a658c8e53182711648cd4b19834a11646098d1b1cda3c8478e80611d1a369c58c8c2798323752609ccb1196639b4609801508be01ec6b6923700e247a466c81811baa05a474a8b350a1a4d049738da6984301ec6b64c13984239b422c8d1b1e42438c0308f1d1d1a37540908c131b4d308660f801500f63f4c6b64c1f9d361abc7504c19825a304a60bc9e7181627b2609c46f004e231a606c015253d302e210841f09ee13ac4828ccf13c9300638285e497fb0a148584bfba22e467485e4be788e64eca5e6c4e709ea241a5e5c4b112492f2649089b1074e274a5e1c0350062137a21ec03508792f060a182c8972b145c8044b8f8b523cba5c5c391207115ae2cd856a96c303249ef80c086430c8404b927096af0d1c19b927496a705e49be459588de14042ca904e825704ac7b68d94969311bc8274b4588de46ea581cb03027a050409c8cd6968708e47a1869a968311bc44e9066967b1f643794b33896a3672598cb3117261eb45c74b318f661f0c5ca4b2f86a6183c7b14b2ba5520312594c5e905521792593c0350476183a06bc0d723192c7e32b867c9633381c0a68d1a952b0e0454a4b178e821bf43e5877496270f6c17793ac960f153c8574b0586d2507a581d351199a051c6784b018e8e1dea57ec25f009e3b541bb821895f7) (ReplayFast.packedGroup 6 0xa0a3dbc7b7140a1ec450047b78f8e1edc50b4b4d969a1bf412a83850a96013412589d717aa1b743ba4bd58dfa1c6c7f68b170e8e33741ca89b90f6e270a5a6cb4d1d2a26b44f08bd50992259a5eac04d06c6092c4eb81f71c463abc715863114220bec3548bd49d5f1acc4eb4e95809a323e3e089d6969b01341c282550142092c4eb8e9514922d346474e958846152c74a91a713fa1f1c5044e95969a27f43db8b171419323e3e08a0a809b028412589d70846013474a85eb0bce1c146474e9581422734026838504aa028412589d71d5e274c52486691c463a544ac81f72552267274ac0a11d4a3c32026ceb9014201344eb8a491d86440c74a4ec380364aaa75cc38504aa028412589d71d5f152c4e587b30f86275458b89d09d5713c44e8404d870a0954050824b13ae01342a587050eea272c3a087bd8f662752026c0a10496275c2118015009a29221c2c38501421ef457089d29d4b18f44e24e9593ae006c64789c50c7a08721c2c9d7049632ec1c24db18842107c6d8438595c20e14741c9d701422922710c42303e607d44d68a0b18771c342f54b2b81a615e40d0438595c231ec9548c7b135a0d8c61d8384908318f44f04385935a092c5a68a0b0df2275c4b381f71c46388459583850d8627bc39a84b313c20cb43188841142238fe45986a911792cae2108b2b19fb1c042604b2b922200644f78b2b19f92d362118b4c98f7092c211801518f601367b386ff009a179263dc01b2206087461dc4c913c12d3637f85ea95c3092c3bc42c7884617942f586392635095612a82c68f7b092c65d89d68c0306b45704255814224844eb82550f8a24ba12ac0a11242095412589d70c0224a43db8b1712651806050892104aa454447b8547124a119422c8421083e38e41a484df09d2249a12ac9d708ca116421080191262156c3de892f0d86440c38080f181821312050c9d708ca11645a680a1039e03c41f282550c0216a4a08920d1a01180612a8b4d0142073c163c24b13ae1de465d893084ab2d3405081c9039e0064232811901e20f9422c806103a2275c12a840f06e6030463d812b0b52483212acb4d0142073c00c8465039204640788ec108ce006c1418b4d0142073c00c8465039204640788ec108ce006c181828081e32d34050824b13ae073c22c80610bee119c22f8e3f0d420b0c5dd40a18142095412589d7058e38fa050cb4d01e2072c12589d71a0e1de40ac854f1eb60284500890909ea279a050c7c31356243c05089ec84ab2d341258b1706fe116407881cb13ae119400c82552552461c2a980c5197626b448889ef014302846c942559f0630ec12e8e8281e32d3412589d708ce117c00c82551c7e49bc74a831b06e603c406191311fda18043a091871a0d18064eb824b1c7e3a541b986009d2b275c1258e3f04aa2d3400c80c1018e3a541be87070eea1d04300ce710c02103a12ac46504aa092c22c87790aaa3a8e38384210989180622f8ddc858f117c738837f1bba103a12acb4d1876092c4eb846508b2006c00a8d070e360dfc0308ea31c7e4cb493d8e7106be103c12a82c70c0131ee63d8ea388ca11642ac812b12621efc4944e9593ae006406080c703a21b0c6834b4d88ce006c74a827d0826005418283e116993a562098c3b0c2a347414e8d209d07006c1bf92a094d3006c3828a689d0300540234e7780362092738c46708be23461f088d09cdf26fc3dc89c09c7f39a43548e6a9beb19a44bc4ddb88b201826cac3e104f936263dc897c9a4305d46824ce988ce006c13e4ccf9e422eea648cec1050531f62bc884698f717dc5dd4c3b93ae092c162ce690d66399a08ac115187504ae09582c49633005420f93368e5f072c02345f7802a117c2fb424b8e5e0bf41254a73941a1eb450448fb93561eb44d7433d9492275a026d2dd0c6e0132125c46708b2333c47d867c848b092c19e824491f7333c58c8c7d18f623ec397823f13ae119c22c84230036117c8218a73139a324470a821d1e9a1d048818cc0992307bc0fb8d211339172e2e581f303ea269a539cb1918f631f4209845f08b2108c2339043199e275c537801b06fe0dcc5398c911c29333e58c8c7d18f6362471f8467003610847b48ccf0cee482a667c9d711f6362458c8e3f191e36546678ce89b2b2c646c48e3f13ae18dc6838ccf8e5e08fc58c8413002a3652647c9c50c6e292247dcd891632275c1f988fb191e38fc6678a490f8218dc4f04ccf91f6119c22c867c99974aa44d64c8f85f21cba47dcd891632275c47d83f71c7d23ee58c89d71bea23ec18d8709191e3fb43a08cca991f0fdc63e48fb9632275c47d872f047e323c6fa8b1913ae119c22c842308be376c1fb8c7d1c2a410c648ce3d0842167c6488a650842006420f80c5018e333c0e68a01182e38de27389f2992338f42618c911b1937d6397823f1632275c23384590846108422f80190e361bf477191031f020d0c6479043098203141fb8e3d1b1a3854648c4b306522682647c01b0bbe087247dc3f718f51cbe648872f1bea3b8c881834307062554707839512ad1cbe6fa8c91191e1cbc4eb846708b2108c20f8e3711f63adc340864104e250943e28e55937e0e544d548fb93ae23ec6604e3791f6275c6608c910cee1cbc2ee84670846006c2108e0b9e6e0a026fac8fb12b232444eb8e0b1bea)) (q (ReplayFast.packedGroup 6 0x547d683c1198601ac4a681c90af216d22dcc2c313ae0b3c5018ced08ce117c34f85cb08b2107c7a3867d0b71172e211841f279516e6167841f1e8e282c00a89670c4a16e4318804a8b73013400d8f451d2e08749ed42cf93ae16e41678d0685cf07dc50642cf93ae1ee4173846708b2508c22c919b009a005438b845f00e60f042dc89d718ca0cb42e582cf08ce108c20f872f0c2a1acc3568cc71a5201ac34f894b0c1e15e41ac93488e5f013400a871708be01cc4eb87590ba91c5e2dc89d7065a172c167804d08b2108c00a845f083e3adc50782e7060a0c0c6ad8c6f1b12018c33685d51f5a32c2380c01508be0df475645d5831e345a173c2cf05ce104a2e5c7b9142d16e6167837f05ce0cb420883e507be440c4d783a113850f662e5896112aa07e44a8433d844a089c4c942cf867a187c1ec899d0dea275c4e28c0d099218dc30a863112b227344e7836503ee089c33485b90baa1ac416743d98842108c196861f13aa1c5c79b910313a2275c3dd89cb0e020f6238bc61f05ce440c4e889d70f76272c380846508b21c3c5ac47018c3e0cb44ea80a1138e274436bcdb11bc1028621080bf0a920282173c61f0dae275c17387bf13950b9e196861f0dae27541738db113921c5c12589c7039a1c0238bc6d70c3e0b9c12589c7065a27546d889c9009a119422c801508be0064490855b0a5e1c5c8818b4b038e2674063861500e201840518d3319ae01ec0c78d908e2f271c380c4e912011b5e173832d08ca116436b824b039e156c0e7801903a2030c22c806108ca072408c871b002a2cb449983e51f0636c416f80e3063e438236bc2e7065a1b5c1a683e507be0f544e18703074226ba36bc6d705ce0dfc20746d793ae0cb438083ff05ce0dfc36b92290e891b5e2338e7706061b5c4eb832d0e02119400d801500323b0442391ab02fe209408c83070e5d1c063df8a048d872cb448c43d98c3e2f22173c6c30f72275a15ac3df1545032e090801908ca0464233801b04fa0f7c551840f159e3b041b08969135e253c4898999044a0b9c18a80cb00d60f6415a46c38c3e27444eb86c3065a285c4eb892f1a0e155476083a7137d1b0e0e78d06865b275c19686c287ab119c232835707be0f5237dc42111711bde41a93668d871eb43d48a14865b275c36186f704961c048818717135a1bec7899191065a278238bc7a913ad0cb6264863106591c063d489ee865b01344eb87a9141626b44b38a1106ca07dc34688bd116a12d4421832c8def1ea43d98a028d87187c3b989d68c3f275c30f877f1989187e1f989d71492323c50c89d70846108420f86c31ece1bfc7a389671e6e28443db836b05f6089c4e087170c3e36c496e8317079627e448880cd22bd1b0e64789d714161edc12589ef0dee278460684c90c2a18c44b3910314220dac17d8227135a16e40fb82430baa38fc417424b884200643618701230e092c1bc80f0849710842a48cfc80ef005422f80771312180449f40a18e1e131a04ecaa513420274482404d93ae092c0268cc5009a092c05089d713aa1dce3d489d2870b31ec3de404d95c20e1437e87730e360134090846508b2006471c806106863fb43a3811d0f62050c0968cde8f6335dc0988cd08ee71ec41c2804d024200643b9424b8f620e1402681210032092c3b9c0c70d860302125c0a10ee62aec4e98385009a048412589d718fa32ea3b9c385009a0484125846508b21bf43a08d570ee60d0c71c4abb969a2aea63ec46508b210842ad870109892d361d9804c957701343d883ab13591ede3e087c914051ec688183848f5f1edc80343858142275c1c28a488aab119400c811d18fa04621c2c04d0242092c4eb846500322d342aa831b0e12095408e8d5715761ebc3d887b719ba04ac1c28547122613d44f84cdd8242376a3d7c31b0e12355c050824b13ae27543d789cb0ef2460c2a3890109ea271a55dc24b04aa013405089d70ef20c6c3848d5700320484232811d19ba27543d789cb0a8e030c090845900c203dc55d8ceb024e337a66ec31b0e12355c3d883991385155602681210142275c00c841f0aaa031c060865b19ba151c3e289c909d6272a66ec04d024200640638c938e0e10842604555814233744ce85550986271c49ec4f509ce240495189c88aab275c12580a1009a324c09084590aaa27543d789cb0a8e271c05183b5073e25c44d882710e8e24f46978d7f027a01846684d2f8032119408c8421083e071c93d84df179924f600a845f1aee0e4c093893d00ee35fc69785a902ee365a649cc931d071adc18f45558e821c74090846508b200647f687070aaa3b1408c839f1d8226c266ec9d708421ec466e870709893376570804d0242275c23284590aaa33741fc83ab073235fc4d7899b0b52211a66ec12108ca006466e8ec502323b041cc899b014626d266ec9f1014626ba5a6c04d014227445a683ab13552d3602680a113a2092c12a8399137d0e16384918284ab1c247c6404d809a275c3e28b4d009a0e1412a89d719ba152c3e48a0099bb3a0c5a6c04d070a095412589d7169a152c58b8c7b8f921ed45024b4d969a01344eb87c118f52d365a692a9169a01341c282550496275c741854b0e123d443db4b4d8142275c5a68cdd14913a5679b8395138133765a6804d070a09544eb854b17ab1f2465a47c787d6) (q (ReplayFast.packedGroup 6 0x2c6430a846708b20c0c03186830baa25f2405c12b044a089c405899491830b7c0fa8b190c2a0b3c09592a302ea1f7c0e3871d063e1c045548225044e202c4c784eb1319202e0fa82cf038e102c58c861508ce1164211841f06063adc031868312f61756690866d0ba905d60fa8b190256071c01b82cf0816185400a804b02ea1f54200840705be119c22c801b10164b040698199269247042d38d211a221d842ea867d0d0618b4181823d1181202e0fa8b190256071c16787d5254618543d282df12ba0d641118039155227dc50b894b13561c6439c80cf07ba15a418a8365101525760fa8b190256071c01b82cf0816185400a804b0faa0b7c23384591826348446083030d0625742ea48c188ce108c22f841f0d4223043098a6295530dc45544a63859e1e9435e8a631332299e3478a1294c70b3c3d2873916261a344c948c19186230446d8f7f21b226547c58a1692bb185416787a50cda19a449b898112f20f7439c862d18e922460f786630bd51f9638d89ec8a5f1ca437243db875a0e6c4cd41c7838e2c640fa82cf083e108c18887e11d6e0c4c095861505be0f6c138836b073614bc55489be8a5f089c1cd89bc87b727444e7837121b2089c7ab43b391b620cc86c8249044e283a0e3c2df03ea0b3c58c83130622071c3e8871b063e108c21087290dca119c2328a62838f108c0fa82cf16321ca421087e51e6e0ecc21181f5059e2c6439484211e6e26c400a8bc90742071c4ce43b3859e1ca400a839b075a0ecc4cd891f038f4aa47c48fc282572c640fa846708b2005402383db12b214bc095841d038d14be0fa83db12b20ecc48b412b87b625640fa8b1911220054023804b08b204ac7848061038f227c1d6895482574a8c4ae8037059e119400c8a6701ee16b40e681c70986245c08c895b0a5e2ccc0954a6792b20b3c30a841f02ea33bc6858d17035a133c33489351a2625842bc8b5c87b7224400a8b19008e00dc0fa82cf0c2a1e9420587dd0faa25944b4873907b6299c69085d5162619b44a9830312a1299e16787a508b23c240308063113e0c0c4aa8953236623ac7c543db83ea224416787d512d21ce458c86150f4a0b7c23384590d060c0c1ed8952912300540238b1900964a8c4ae82df063e07d4233845912be2244533867d0c6e2ca2533d2a312ba299c594c4eb12c9299e167846708be1f4c31b863112d225844b1869b144b1a343348e9c91230b3c23384590846108420f87e927da1f9439486370dca19f44b0878d0cd23a442678e7e8df325541d689588def49cc0d045b98a0205c445243178846332213fc29f0bcd07d64b38317141616e40fa827f0c4a38aa13fc1f5062e282c13f8a1512ce07dc90989ac83eb16e418b8a0b12ce119c22c801508be1bdc4bf80630d0a07d43358e2319f63b7c1e046f78b720c5c505827f142a259c37b81f719951bde2dc8317141609fc50a896714ce332c16f86f7105e20c445988910df2108c210863114221e1c75888bd132e1aa4346830313ae28644e987291d291bde30a82448b730c5c82f43db87b64eb21e9c01508be0ac434780731cea0f04692431784fe2854233845908461bfc18b8b2906831a0c2f24317862e09fc50a80150c6e3b3a18bc27f142a1bfc21180150bd218dc025427f92ce0b7c1b8827f062e1e941a08997044a0c441868629080e46fc4d68f5723290d0618b896706e21c8c16f8423083e18a41a083030fc23adc50882271eae259c31487a506e2005439391b30dda26b44f786fb008d0d064b38629062e1e9413f837105be119c22c842312fe1a0c1a083d3074a1b9c57d43d3862e259c22c84670d0625fc1a086290f4a0dc416f931b07a627bc3768afa87a7005437d8fc2862f09fc39184230842275c30f832d13a628641f283170606341c6ad897f07a64c6c38690b51e6e24c41d189c087a7119c2118a25074a3c7c38589f909ce27ba1a0c1ef1c410c5e4cb832d143216e48d589c107a60c5c30f89d307ca1e844b3822513ae0dc438987231a0e2dac2b98629129a27e406786f7068109fe233801b04fe2e7c2dc832d143246ac1414b9f92ce09fc4cb82251416189c5cf427f92ce282c313872305be108c20f827f0f4a4b1c46f88c51816088c1138a110c263adc34487e10d760c0c335897e9817282c4b387230c4e09fc5cfc7a5258e237c41a837105be092213fca0b12ce108c00d841f0c3e0cb44e98a1906063adc320897f043609fa369c0250da52a662af8d46877f0d441df493f828e24fa1eac3e507a90e162c88384858f1bfc1634a7f89e2302a32ac65515310e061c08a7e85d318a4174466f87ca19ba294c529063d2d661d88b9e969b1ed4612474581da1d1259ec023286108163ed82048afb1bf459e44a5894a15f2570c3e5279d0b3e3aa82ce832b4d040ca43c388de0f0a021c04326112aee00f9240954b009c66946d385261b4a202c02908092a8e237923e877f0d241df493f88ea492245ac45d235d222e9a690508f7b11ec97d47bb8252406a395c1290e551ede09d91548f63169c679462b88ea222a2e1c5c30c551ea614d8d608ee73b1c6a54745804e455a397d1752505037614380dc8e2f404c7bb45b9859e005430f89d308ce116400d845f083e16e4341867d06061a7c4f0943d24d916e62dc82cf0586265c30f89d3065a2864026830d053a) (ReplayFast.packedGroup 6 0x40c06584590cfa0e0c0e38527056e1a4472842b7932626443468578838f119c22c867d065a117c350801500e604ac3ee81c70ab2264c5128990838f117c23386a1140a14b44cc410380ee0cb422f84670d42105409584590fc21f7c081867d038e0adc5098999141a0bbc2b4c68f0af10ade3d2845f002a01cc15b8993132215a434686691aea397403e8e12856f1ce415b8a0705de1a442bcc6691cb90ade2ea88f1116e1e1c504861d1625071e19687a5132e284450582ef15b5040e22f846700ee1a8420a812b038e265c0818a10838f01dc3ef87a508be119c3508415002a01cc09581c7069a0f241ea83e30e1a15e415b810314250ade20a82b712920bbc348806b1aa50ade39c85d511e620f417782b68af326644ca899313061a3490b861d11d646ca0e3c37b038e2664206856988ca11642108019083e16ac2d681cf0392136c030891b023224e44c6856919cd071e22f84670d420054039837b082a040c1778a130d22354c035894903921032081c2ef0205032e31c81c680ef01dc00d84670f8d01de09584670846117c20f80cb00ee1a7c118860f0c6a18bc6e1857905de26222bcce4f0cd2276a03bc07721a21e222bac07d00f633ba03bc4150256032c16780770faa1f4c38e845f002a01cc3c68575132a264c30e85791ca235ac17b807d00f625ac70287131a3115e622f801500e604ac2338459084610842bc8c4b1a9a359c37286ab11f235a22bcc37b08be0054039812b0af21aac17b807b12d6241c389840c920f119c22c84230842288468a92f5250d23e62ee867c8e2711640308f1d029a4e8c90d8983074226122bcc37b02563934206812b063e119c22c864304c618ec70b867d07ba26422bbccff00f237b22bac41506f6156622f801500e604ac177852d020627fa296c2ef08ca11647288d4d0d1e01ac4a493450ab224b42968e48882b108c20f8c6280ef032c293807702560c7c1678415138a15ce38e80150032107c2238713166a01142bc857301c5105620f8e450842107c26d89c9099e392a03bc5750a4e105406582cf025615dc6f6845f002a01cc22c8d4d00f233fc03084670846006c22f841f05061d3486892110d3e01dc394c2310c0318d4307457788be005403986010a4e04ac6f681b7036606ec2bb871313b115de3e885790ae623e44a58943122a30f427389408aeb149c20a845f002a01cc095841f130e15dc6f581ad0376241c2ba4577930e149c20a80cb059e04ac3948576920f24e42bc898e8e53262438987d10ae626544c684ef008a23f2389c41f0fd218f4223457788be00540398421083e15d46f884cf09b626322bac1b7035a23f498289388a4f0bbc6f244158196117c00a807302560b3c23384230036108422f8d4d082a1fa42e5869f1ca2149c79b82828a4f107c72287291c9a111c2bb4415883e39140168e3b059e10842c885ab0b5a136c7258e49099e50d4293898d00d62292065c45f002a01cc0958997019610541e9899705de119c22f8d4d00d625342ba87130fd115d620f8e450b5615d44838e4a882b274c177812b0c02253420a8dec920f133c4fc4415836e06ec4888b2b1405032e4cb82ef08be0054039812b06f6032c3ea8d4d00d62534206812b08ca11640e0893100c2156467f81491c91032e1bd899705de117c00a80730256119c20a80cb142a1c4e2e5869f1422040e3478e508197275c4cb82ef0efe1c8c3898d07039e07440e48c8d0aaa2534065806b1382040c69a48c19396263c30089449107305c44184f509e62802441c90914fe243a419c883120e20cc4824883910620cc27689e6910727cc27989e489d713ac44189f309ee27da275c909121e13ac48340df88ca108422f841f09b6137c06f858a8deb30a44b646e98dea1ba44d5488389de13b4500483389d21394484471585ba1c061f390388d2701f46aa461f88b22b0c03045d58d264882241c483036e06e44e54483920206ec48443dd9c76174c72743d38c3e0b3c4e9432d859e0cb450c4341875a274218bca0b139a0eb44d341c788ce116421183170dfe084c1a0412b8256071c20f84230c2a3dac12d939d0c2a277430e861713be0c5c4ed41c7825609a40e34247860e0c1413e41c788ce11640e3867d07ba0f4c14e824687a7117c233841f084604ac7b583dd06021a7c0e384590cfa120c5038991053a0f4a241c41f084604ac7b584590cd228444cb868f1cea0f4c78493da87bb071c23384590cfa018c123827f84fe37d44bf427f8cda19ac50542479a4600dc1e08e7283eb120c6b341c7825607d40e3821304fd071e23384590d06071a0fac2690255071e12d85e682eb1a2490b412b9d0207d416781c7081604ac58c86150f4a0b7c23284230842117c95181750e361f743e987290b0a0c7c38086e50e6e202c1238a0513e625141ee85690e2a23c441982cf0fba0b7c12281ef255226941b283b7049225dc1128303131d091e12385d49017034c44145d588b2250c4a785611626399449c818f0606018c6894247835e37fc2b2856313f505d60e381f5059e2c640ba87df0e3a0b7c18f87010816101c0958615002a2304500880b0baa26544ae8ae312964b04069804b013600e431689ab048e28224aec99505be0c7c20584670036005422f869f141e08f43478f1b1c0a034c0d7894a8bab07d416781c70816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20dc46486bb076e0e84347897d137e09c44ca41c980ee0f6c0cd861503920c5c30b86e907720f564aa8b6f13550c5e09087a50eb2341c196855507ba26b20e4c19b025607244eb83171a0107260e1812b063e0f6c30a819b00ee00543d281c90bc2011c1ea8245106e23842ea89ad236628522eac6e916de26ac49783a1075a26fc56e89d087ab0e9448b83d5158509e60119122839304ac70b41c387b618540cd80770256119c22c84230036005420f867d043a190413c85d5062e350c3d281c91c3618e402381c30c0118e60958077237238643b0861792ce26b450a8af70dde2bea0e4c46708b219f4095807704f207246a146018fc23adc64845dda8263bd22eac12b00ee09e423384590cfa01846a142798036087423384590cfa09e22bcc07705fa259a2b9c2fd05de254a2b4c2fd122d15660b4912887bb0e7c7608e6e87b7107c03b8015266d0e9637c8966870731bc4b18629141d0d0e03b8e80862f275c1e98f7b1a0d09fe21185e91e3217920cdc077033609b637f80150096011c31b8b46833701dc095846708b2006c33e821d033609b4157827984fe0f6470d426d8256066c03b801b043a385c0e4c12b00ee119c22c867d002a011c0e183171c9e07240fb8669135907263348966833701dc23384590cfa04ac00a80cb0336350c02381c388b20184233801b15860d446e3419b80ee006c10e846708b219f413f83d91c59040e233801508be006420f8239153e1a6a065c2fd05fe256203bc0770206066c1ed826d0196084c33489a7074209c44dd40cb80ee070c1f0837b04da0f6c0cd8103059e04ac22c806304fe032c13c87df059e119400c840d0cda073c0e881c90b5a030408c86c284f309fc1f082cf08b2108c210841f1d6e1f543b0840d0cda25ec4be86f50c3a3cdc76085e10e16480c74341c387b6066c08182790cda070a13cc3db020601dc138838284db0d0c1ed819b0cc6040c03b822d0256119c211801508be09b4157827f074a032c2f3863b0d8e09ac0248a9500e209e41f08ecd081909e621184670cc60abc13f83a50d8e0b3c3f0827907de3b3213cc663055e070c147829504f109b61ed819b0cc6040c03b812b08b20054031827104da179c31d804907060d461f0861e84db11640318077025609c4030834307b6040c167822d08ce108c210801508be0e0c1bd83e1081a187c9a2826d1e42073c78e804900e2130c31e856925f90d0e1ed819b0cc6040c03b822d0256108c18e83430d9e09b42f5827f055e0e0c22c8061069a0d0c1a88421002a107c206861f039e012426f863d09d50f6e0cd83db07b9149e2118c3a87bb119c211827f042a1c341d243db8636066c33180770256116400a821127464d1c1578f1d1e2a47040308aff00920f6c1f08abe87b7040c16780770fc21fa41f785730b61066e095810308ce11640cd867d019615642938077059e1f8429683dd07de0b3c00a845f07b64c4c3c5863b1e1e498c038452786360c741c143db8842005420f8f69088e3b620cdc3dd00ee08b409583db033609b21edc55907ba040c03b812b08b20dd41c1827100c6150c0e1c971075a25b20cdcca90ab20f7408180770256116429382af00c209c40cd81c325520e0e1ed8c408387117c00a807100ee08b409583dd02060b3c2ac852d0fc20fbc1af8f0f0f2200642108015083e136c0718045113e0f6c4e2419b825601dc1ee85271952040c16785590a5a00541f692630c7a1f843f4857308b20abc03081c30b6205541c1819a8ab30f7408182cf00ee08b4095846708b2108c210801508be0dec1f0826d0ab232a427b806100c6187c9a2840d009201c47908f1d039e18f431d92fd09864e8c2b4c7df24de1e2c80b455980ee08b4095837b04da0f8408182cf08ce119422c8421002a006433e86831c12177431d80490c3e10345618fd703a209c408e884d165a1314951892924ba249a2a1cda917f2150a1eec45908ce0f74109868300c604ac27b452d8e361c743f0452788b2018c27bc383250d0f7623384590cfa04ac1c1929d250d0ade504890b09de27d20e3cdad0c2e1874504410380ee040c09581c705fe274c4f08f83142a0dec022891102564eec3ea84f71405040e03b845f08ce040c11682b6838f040c03b822d08ce117c0e382b78d36149c4f041c793c201dc095831f08be119c081926f0d1211649ce86150c7618f433e8a0b142a1bac15b87a51c9e0f746f3827f1c2e0da40e342b787de275c6838db1056d149e211841f0c010ade116801500320f4c579837b03a2072479c410380ee04ac23384590846107c75a8a1102061a3450c83ef1e1e0adc33e852700ba5114720452782561aac1c1c05d1cd10ade20f89e10c76111a081c0770846107c75a8a110256040c0658a150c3a0e0c15b8e5a8707040c03b822d02560bdc17f897f13a6084c1bd826d056f18ec4f0410380ee08b4095846708b2005422f867d02060bdc17f897f13a609c41bd92fd138201c49a2893100c20e7c15781c7842226b2081c0770846107c75a8a111416185c23384590cfa04ac7218e5d1cb6174c1318e1c80ef04ac233845f00ee1a8420a81030196071c4cb8a111416286417786910c2e210472d41c788ce116408180cb0cfa0e0c22f80770d42105409581c70a4e0adc50989990ad2283215bc12b08be119c03b86a1082a) (ReplayFast.packedGroup 6 0xadc0e1862906e21bb406b824715f601dc0cd82fd063e0adc0e180d7044e0cf412386ed084607bc95f930f05fa035450381f71351089e0e184f10336070c376807705fa0c7c15b80d7048e297c46f88c5106a235c7bf83710c5208fc2118a05067e0d041a1834d13fe089c346824311221aea1a6c4230842107c38f8eb50dca263c39b8b1286871a2435e43418846108420f91ed0c821b9439b87470f4e26e44c783d725863ad219fc19b03861bb403b82fd063e0adc06b824706e218a4382870913fa269413ec1f715f5091e3d687c31409035e314823f095a10843e78d5713ae1c143848a690f8627f44d281f713b238ac320888309ce035c4f941c3856e066c17e831f047e01dc00a81c30f9e2b846ab87050e1229a408a8a09135607dc7158e170d323eb44ca8d4500d6252c3518e8083870adc500819b05fa0c7c11f80770846108450b87b313ae070c38f833d0c2a09f41238ef30c8d0cf6211841f0206182a13ec19b05fa0c7c15b8a01142e1ecc4eb8077047e070c38f8423084218543168a09048e1b943b6870914d226ac0fb8e270962387a123c423083e1cdc3a38b13137e26541eb93c48387285c18f807708ce1164211845f0d360e0c507868d1ca232bc74c8e6b149a190474e8705010217ac7848d188337066c0e1827d08ce006c123432d8d22299a15bd2bb00ed09fe00a8fd684fb0dec3d28a6e8387066c0e1895f00ee1f0c6b841c3838625a41f2819b0f4a0054023826d83a233920e1c19b1b3201da0cdc07713ae1f6c3ec819b0386257c2788964838701dc4eb87db06f609a40e1871f0462105431a8e71081a0dec256801508be09b403890cb038a07049dc8c87151e317a136c0150092190c30f8a208387070c03b89d70fb21f6c256801508be09b403881c5110509b64eb81c3080601dc3e7845f08ce1a6c134801b1e1e09f4134840300ee1f3c22f84670d363c3c3ed87d9095a116400d82830e8e486c90186970c7e011444141c380ee275c3e7845f08ce1a6c134801b0386095c97e8ce91b8e2b020e1c37b002a117c66c840c833701dc4eb87d90f9e1164211801508be107c081860b0336102c20081c315820c14031807303ea096c0e38edb1801070e20f84230206182c4b4838312c61a3474c419b80ee275c3ec87cf0336107c21181030c16275c0e181c704da39347d88e9684db01dc6538ca51499070e03b84230e0a179413f85e90cee1d948bb8a4d038609265178c808387119c00d845f246e42c20cdc41f084601dc3e781030c161f64210819b0706071c1bd87050bca09fc2f48765041649c41a6840c8337005422f8aef19b210347f0817586f63a02095c2f9037637ba06ac371044e18842df824880ef05d406a80770256108400a80471172066c7278077002a011c06a83770385066e03b801503364a8c023419b8cc6066c1e980d508ce108c00d842104da1f8415b870d042e382a136c0d5242618540cd83d302ea01dc00a804b04da18c4196896713f2274c50589ef14220dac2728227140609243e8882f143222cc34688bc865b01dc13680d52426005402586310636066c1e9852d0846108438186e50e6e18540ba87a50cd225844e689f513d2281c1b584e5044e27f412487d1105e28347bf83d1062f1a343c242b7856e0c5c334851e862f19a44f742b7884228244fa82b709ce22e44f44217842e149a167c9c7036624920e4c905036e271a0cdc0d500ee066c06a8373025610341aa80390685070e23384590cfa46fc341419b802a011c07a803882eb01dc0958015019615e417e82f70ae625441f0827112ae0e9c18b856881ab035417e807701aa15e40ba83a1076e25444ab82710ae505d617e895481ab01dc095801501aa259c4aa817507720e841ee417580ee0e9406ac19b01aa28544d58341033603541ed81c313be18b45078a15059e1e944d583650c2a01dc0958467002a117c20f8175142e1a6c39c868d1c8e0ecc47880470f064a8c26789f682eb066c06a81c9135607cc4be83db0386277c3168365142a07bc30a83e502560b3c3d28077002a0ecc46180470d7e187c33182ae81ab01dc00a80d501ca011a06ac3db0c2a04ac0cd81c3065a175437492c511be20d41b88077002a092411380d5009618b44e783ad135103561ed861506e204ac0cd81c3065a175437492c511be20d4124822306b6180446b8f7f13ae0c7c03b846708be1f540e8837d02ea18b434d833d06a24bf410580d505a505d619f8223083e278c0ba888a86b70f6c30a812b0336070c19685d50dd24b1446f883506e2240c316835b121918061ed812b0336070c19685d50dd2275c03b80150fd21f7c38e83e5008e185496288df106a0dc4095831f00ee005422f837d0492088c1af80d50c02185e316804a8c03088c1b8833d1bce1a2497e45d58256066c1ed81c3065a0dc430a89ad13c2465431688df142220d41ad432d8f4a292468382cf065a0f946d889f907aa13bc48843d583a23b5a0e4c1c307b618540cd8077025607244b389ad142a27843168a11044e22a44188837108623848d987a51492341c20981d1191a469448841c987b618540cd8077059e1ba43d283d500ee04ac00a81c907720e841d283dd922e255c1ef83179586011a0e4c2cf0f4a066c37481c903860f6c30a8b6f06ca0b3c3d2861513be18b450782270486)) (q (ReplayFast.packedGroup 6 0x31a403b8d57013e23dc06f84ed124d0456232845f0e423ecc6388561124d027e04f8059013a120c0ee8c6900ee2bb42118421022909b604f8059013a120c0ee8c6900ee108c210892915da045608a86e4813f016404e848303ba31a403b89d7013e272c1368d5718f509b6494805903ba00648988b02813f275c3e48059013a077424180771926240449080190186271c295809f1b05091e75589c68363016465a89ca82eb1f0c4e840d58e361c743d7409d813a006403b8465220a4cb402c842308424a8c06a87091e9a4fb437240d580ee324c06a8077192601640ba81b1075607164e384e5139106c64d184e5134106a6138897482eb272c1d589a4825706ec17f8dec81af27242b089d4813b01dc04e80f72546324c59680d5924e24942728928813b0274022805900ee336c4908929122e0be40dd812b1bd2324c5e5409d8036005400c809d19b610e204ec01b002a006407b8b2d08710166233801b14da016403b8015013a1f6c1ea8f59081d027602c801514ea116406b806101aa01dc00a845f02ea279c4928a8f035227c404e81c518e601c4173409d8032030c7ad809d1b3a052466a41a981ae05d454780d5124a016403b87cf241a103c81b817f036228aa0bac175035209fa0d8c01908a106a603b80d7002a006420f80f70182011c95f8263088d05d67518076822b119400c87470ece047466d405980ee05d4200840b0fb2116406b806100b22b0468e81a91a7e33bc5e383c1239619dc08a41a988b2035c030807702ea1f3c3ed87d90816100402c8ac11a3a0c0c0d481b5067d06a622f84670d422814500895f131e18a43488d212396346202cc2df00ee05d43ed831f08161f3c22c80d700c20354232801508be107c123892913ce25dc383805904da06c40d48909056e2512136c423084230b41d186e50e8e26e2123c2df00ee05d43ed831f0816116406b8061048e246419f8cef053209b219fc0d501ae24940ba840b00ee1f6c3e78465002a117c20f81b9035e23dc48a82b78cb6161476f880a84db31b45268e02848f119422c845f003206d4677885518da4dac469936282eb05d44eb8247056e1ecc3d68a00848f05d416f831f00ee091c3838d5713ae28143e192bb142d091e0ba82df063e275c06a807713ce1ecc3e189f113da089637e8d5682eb035c06a807702ea08144f8892507ca155412389a1287e0e7c4da420580ee070e210861a82eb275c3d68077038605d43bc41c381aa01dc2a381c282eb0b7c18f80d500ee119c22c842308be05d42a387e5208505d616f831f08b2035c03080d500ee119400c817513da24948a88e0f018604745964175992601da06bc07708420064136833f05be089418f81750a96081406b8c5706ae42d46728a65018905d619f82df044a0c7c0ba826d00ee035400a89e70a9e0cb43bc8c5706ae3d64208422582ea01dc06a842104490cfe0ba826d00ee03542108413044b1f6c11289e682eb09b403b8341069a0d0c0ba84130f9e244c4c081b905ee37b20bac2df063e0d440ba8343069a09b403b87cf149a244c0dc8c6c82eb01dc136833f05be0c7c1a88357069a05d4208435788ce119422c842308be0d5c1ef83e320864d821a8c34300ee03541ad835108020f943bc854f13e10d6e1a6817486a30d0c136807701aa108420887cf044a27c21a1c0770842089406a834104da01dc233801b06864984140434d86821644136807701aa0cb41a6846700363654672434184da01dc06a834106a20df49868ab106b61e943e787d9065a15cc1b289f0865b02ec196436592b626844c593af13d90d6e1a8807704da0cfc06a84650d4633941ef83e526c2153c1a189f086a309b4740834186f62b045588dbe867f01dc21083411e2a29942c8807701aa0cfa1a1c77f0b22119422f83428683164406a8077065a0cfe19f8341069b1f6460b43439282162c0d785651bfd0d063d989d6867f09b403b80d513e21f3c4eb8c570f862c5c4f6426d84da01da196c70703350b9e4a087b30aca275c6898d65081601ec725426d8396073c21092bb11060896383854f0981070e95d89ec833710842a784c6820703cc01c40d580ee4aec06a40d780ee1f6c0e7854b040a315c0b340d5820618540cd82fd00ee03543ed831f0386035c17389ab06ca0894122826d121d09161b38845106a0912112c423083e0d4c1e483e11ce20f8c1f289950c26252c112832d00d620e412142e7833601dc06a823f095a005412383550072011a123cf5b0fb6006485a8efd03a2030a06bc07701aa1f6c4eb87ad0fb6035c1f2922504da2f320e1c7db13ae108c0f792bf0386091c38285eb1aae19dc47d81f31999070e0f78423135607dc0f98a0912fa1c1482d410383360bf403b80d50fb60c7c4eb857d020607bc95f81c30e0a091c4d581f71411091e0f792bf0fb6275c3d68247244a0b9c0fb84e713e90b9e27389a2848f0b9c47d41c383de108c6ab85e911f607dc539410380ee066c11f82fd01aa1f6c18f857d044e275c0e18102844f108c2108383022a1c7c19e87051e75040e03b87db0afa0c7c4eb84591c5629a46ab8a1702060cf4693868d1cb63c2469280771aae040c65e87db009a005422f8081031e3a9c66c85f71a3a3bf46a441c3847e18a43d68e2b14d2355c06bc4f51226139c95189fa81ab066c17e8077063e) (q (ReplayFast.packedGroup 6 0x7144e5421780ee016456a81c48257085c09589a483532b5415b412b835209fc4eb812b00ee116404e806100b21d1c9308ff1128a06b4163427f867e05d210bc7c9037601dc22c809d00c2275c09582170e821dec13f82c7072a01dc22c809d00c2275c095874115aa1f2c15b89be858f116404e806300c2119c760827105fe47040a68fe7053a35f41948dde84ff01dc16383cf079624ec930899a842f01dc10b8246844b0ff456983d11331085e4eb812b044a085a095c33f0255089603b809d0376015c211841f0e6e1d1c1ab822506c60e5417f89c307fa217c7bf87a70f0a2614344868d1d6a26f2112c1bb135e0bfc19388f31012020a10bc07708b20274031806108ca005422f877b0dfa085c4d58a17072a26fc930827100e2162c4a5899500d61594175829d1aa1085e03b86fd08b202741b2806083530e544dc409d813a0b7c02c807708ca0c7c0ba89d7025606a47f88747042e08944e589b9072a26941cc892926c24c340ed422580ee027416f831f02ea275c02c812b03523fc43a3805900ee037c649883304fe07141cc8395044a13944d0930d12490896493930d1345085e03b809d05be0c7c0ba89d700b204ac21181a91fe21d1c39b87e70dfa107c10b89d513620f5c112861516264e949e489870d120d0a112c9d508460cf42f289cf27c2273210bc09d03520b7c18f817513ae016409580771fe21d1c112821704ff037c64989b709ca26d210bc399072a0e5c04e81a905be0c7c0ba89d700b204ac03b8ff10e6e1d1c11281bb06ae085c48e827f11fe0db41fe885f1efe0d464d783278846107c3d3878513061a243468eb5135109fe0df8df31a7633ba10bc09d03520b7c18f817513ae0164095807727da3fc43a3822503760d5c3f38379255207bc13f930d1232509410b8917062224ac366862504463d0213fc1a900ee091e06f8c931065089603b82df063e05d44eb80590fce1bf44e589b9072a26941cc8929261a0d4406f88328353027416f831f02ea275c02c8077002a117c3e58d570e0a1c2411281a9140226944fe836f160a235c47088b30fde0ea41ca8977137209c40398311131e2b4c3c381a5090627fc1c088c08353089403b809d05be0c7c6ab87090e0a05d44eb812b0e822ce43e581bb04fe091c4f689a113d22ab41e683cb0752262c0d489b484ff08940dd8077013a0b7c18f8d570e1205d44eb812b0e822ce4232845f003209fc193858706e2059c95180c486e3119422f858700b24a8c0ed4327844a06ec13f845f013a0b7c18f817513ae01dc02c93ed02561d0459c832703b603dc67883eb21a20b0c77f831104623b32193c07705be0c7c6ab870900b2119400c816726c2031493980fb07d63c04868427f844a01dc04e82df063e355c384870502ea275c02c812b0e822ce43e584650032031c0ec811916063b046da892f1256247c1c48aac848f01dc04e82df063e355c38487050dce05d44eb805927da04ac3a08b390f96005400c83f1048e1e8c3448fad04fe031c1b88b030a4224bc495891d064e49da1b8c0770e820fc43d182df063e016422f81dd05863bfc1c0831084ff0b7c18f8015003209fc0df80c5247a059213fc6f702cd091e1128077013a0b7c18f8d570e1205d44eb812b0e822ce43e580190b06091c930827f02ce031404f8e5484ff00640df817f2049091e00c80c7048e2c0c0bf8b2c848f24bc2738926844b01dc04e82df063e05d44eb805902561d0459c87cb048e272a0bac05900ee0b9c11281748257016403b93ed1499027602c80770256275c9f6809d149a0c7c6438c9d253230c204ec12b13ae016404e89cb00ee09fc3a087cb1672091a13fc4670256275c02c809d04fe0abc22f87e706e2032c2e5869b09ee098c7d84371850a0dc204ec09d050a0bfc1b8ccff020238ea19fc2ff063d0b1e03b87050dfa1c244d389ab05fe2ab2080d40b1c91027602c812b13ae4fb403b846700360bfc18f8a4d013a1c2419f409d85fe016409589d727da01dc18f8a4d0202069404e801b186e0dc437e82c71602087c1be896e86e30bfc02c89d727da01dc18f8c37149a006c3f38d570e0a087c1b3837d12f20dc41e78aac86fb0ea42a1866b134d0dc64b79261126d0d9e4d583a912f90d96196809e86b71bb44d0435787a20f2c4e14351817e066a1a0c395137d09fe13f807708ce006c19fcb01050109fe02c897100ee006c38287090ed627344ce821f0a8636a40fc828f19e904ae02c812b02eb2f540ba89ca82571e9402c80770dfa218c173410184fe040402c80770256355c173c38518f6272a095c31f18d232741fd85a2820309fc03b84230842040418e833e820304042ab831e820301644eb93ed013a09fc173834102c6040403b84670846006c2108d570dca1cdc14180590846107c09589d513620f5c1c6885311de1e141a6c6890d1a0d0e75a89ce8683016403b8423084200544e58a010e360bfc18f86e50e8e26e41ca8397134a25dc9869425008d0b9e13f805900ee1c8c0d889d705ce31a46ab87e6867f1d1c10586e485f30a3c70141b18e461f0c0d842e780ee027402c8483065a1c8c04f42b79106027e60b92a3013d09fe03b87090dfa1c1c04e801902ce031460b92a3013e09b650084e513ed027e2788e36813b01dc04e809f0e0e1bf4441409f84da016404e848303ba) (ReplayFast.packedGroup 6 0x4ae42f8f7f10c2236c04e83d101aa0dbc04f87a50e4e1b0418b40df81ae027406a836f003201dc3e687a505fe037c09588e10fde0ff40d981b712664c34489412b81aa027c00c80770f9a187404e836f0f4a1c9c37681c313e1037e03b809d00321f341e783cd06ae253c4cc926104e224cc1d7898081af035404f809d003201dc3e687a501ae26bc30e82ff072a270c06f83cf129e49841d5893281bf46cc47087ef072a270c1b783fd075606b44999261129d035e04e82ff013a0f4406b80df01aa1bbc04e836f013e1e94346861d1bcd037e04e80d506de027c00c80770f9a1e944cd861d01be0d44360872711c21fbc1fe81b3035a2474930893a81bf0dbc47888f511b61fbc39383fd0dda06cc0db89a1123a30f447f40d7813a0f4406a809f00321e9439f8395064e0dbc47888f511b61fbc1ca83fd073206dc30e891d11fe1c9c61e835a81ab027400c80770fae03544d58341013a006403b87d701aa1f3450b809f0d1a0bfc22f84670bde1a6c3d284230842005418e874706ce09c4039899501ae1b9438281c71556282206bcc83192a0a7414f83c1187d035600c80770f9a1f5c50b809f0d1a027417f845f08ce17bc34d87a500b2108c210831b0e1203544df87470dca0d2c6419405257903561e8873f0f0a23d43f780df06d62594a12839712f9027e04e801900ee1f343eb87a50846107c04f8a17141e0bfc1e8833d01ae1cdc3a389bf072a277c4d5863512ca0dac06a80df87fa0e640db892f261a243a06bc01900ee1f5c04f8a0f0e3e108c21080d713560c6c38486e481af006403b87d7013e283c38f809d084610841918395137e0c7437280d704e20d9a06bc09f003201dc3eb87051412027417f8a0f0f9a285c02c846708be1a844ca84150d2229a4188896503ee387206ac85f1efe4acc3c293b11329027e04e801900ee1f343d2809f01ae035406f8115025605d44d7895507a2066c4d392c7155a235c0d981ad1efe247449d835124c21cfc4cd419b802a185a0bac71f0256045404e836f00ee1e9421184210dde0e540ba8705063e293437285eb0e8e07bc57d895682eb1e948d988d9108604ac06f8115013a006403b805908b2006c10e817500c60c4c1ec92671c2a33d41d483ab267e24642a58e1882eb045404e87a5236623843f7839511be20d4377836f02ea09c44ab827d137505d600d871f013a006403b87cd0f4a016423384590846117c20f86a106220894309831f035a088c5268d43050601849308935128e07dc121412b81be027400c80770f9a119c22f84150c6a1a84095899f075225ca095c09d04e2267c1ca89b2822b0bfc04e40df813a0bfc00c80770f9a027438f87090846108418d86e50e8e0d5c1b787a501be235c4708f7f0fde0ff438f87090846108418d86e50e8e0d5c39b841f036606dc0d68115261a244c3d38785276223f208ac737126623dc48a87a706ee034c773891a8143028437d88f681e3016403b82cf261a072206fc0770e3e1c24211842106361b943b3809d06de1e9400a941f0e4e1bb478589e90c5a18bc02540d5813e02741b7801900ee1f343d28a1305fe0f4406a89a901be0ff443088db0e4e1bb40e189ea81af027c04e836f003201dc3e687a5067a284c17f83d101aa26a438480d711c21fbc1fe80df836606dc496930d1219035e3d28423283e1c9c50386ed0bca27ac3b78c9281ab0dbc8d988e107560e543f7892d137a0ff493081ad1291027e04e801900ee1f3421186150c4618a419e8db312c61c142f285e90cee08544bd83a91351027602c87a500ee00643e689d5013a1f5c4e880d70846108406a86e50ece24f404f40d580b2006403b87cd13aa1f5c4e887a50e0e1c1438489c7139a267458288d711be22cc7bf88ad01aa26c406f89cf0f0e261c138897103f23afa06fc7a500b2006403b87d713a21c244ce8705139a0da431186e701be032c13e895881bf01dc00c87cd067a016431a89c481af0c6c18e899d13620da437780d511e2236c52f87270c2a18746dc40d58e7e0f5c211841f0f4e1e141a68986813b016400c80770f9a2754233845f0e3e49bc4e7868d192a027465b805900ee12c404fcc93138d027602c801900ee1c844e487d713a2151c597401980ee027404f89d70ece1db400c8059084610849f686e5190e0c7c16f852900ba3c84625807d18d1027e00c81751d0632a200cc019013a016403b846708b2108c22f876f13ae06c406a89d1208634e418f8ea50195006613f809d00b201dc211842113ae1db43b380d7067e355c37280190a9e027c06f8f2f0989037e232845f1f661c8463880df01e20eac08a893281e326bc2b089a281bf26941d58928813f06cc0dd89288033275c00c871b0e42027c1368c16803300642718077013a1d9c3b6842308420cfc372401981ae027403b876d084200642a780f081af01dc04e87670eda108c210831b0dca1c841a5871b124613ac2328459261a3d8204ec07708b2027403080d706361c249868d57048d035e04e90eb00b204ac03b8459013a018406b89d501be27443a081a881bf1d0437e90ce81af016409589cb00ee119422f877f038a0b9c4eb876b01be161406b819a838b1dfc02c812b1396116404e806108ca117c06f858501ae085c364819b80b201dc22c809d00c207140cd832d1e3a120c6ff41c580b2)))) (q (q (ReplayFast.packedGroup 6 0xd5e59a8c6085e7125c179835681bf009414380de86d7002c10140df8272037a1b4c49705f60d5a1b3c5ef15390d8e19484b306c50d96194800286c703b4001435b90b20d321abc49724de146416343518282216c2cb434d850e0ca43ad83c6868701544254341853e462a00ac015286d025600a8094867f005484d433d802a1632070c01501c1034600a80d086730054862432d802a4b52193c0151ddd0c7600a910a808700540214317802a45b218ac01526d10c4600a8ed2861700547f44303802a476a180c0151f390bee00a922285eb00548004233802a08ca179c0150a350bae00a911a85d3005477242e7802a3bc2167c0151d750b1e00a846a803b005400e42b78f2e1d4a13fc7910b61040e12d82a90bbe449c9b28103210909f600a802f03ce0a8c7989377239909b61499400849749e452341c1802a194423d8eef0382194c36585fb1806171a0d8c7910361091e2e8941c844b497c2ae40b183ce466c22e829d23464e2c11280b0848b227421242438f321a9211ec25b0e8502c600a908305421e6c0f3806326ee117479690b107ce1b2436c8f3523a202c485485e484770bc48424235854e4e2a114c50d2509089e25c8532844b1b448584223802a3cc40f3937705a21fac36f86f0842f5024140410f802a375c23f8eef021e0182102c01508fa018c24c8511207e3f8a0fcc4a924e107de44b880f000507ce32b8748839300542b741c7802a06c48ed8ec0838b14448fd41c3829220620e0c0150ca2126c23d8a9721dd06de0b48191214236d20d9c32919f106c624b8ddc835b0054048801c835308c43178f42825f203c9c140ff88d203fa08ac69d1542124c2e240f1825e231a06fc3292706080a057c015012204648d481a1209a426a054c0a91c7a12d46c840a9896212cc6c64003815e000c05440d789b24782051c0152356476c4234059814628b402c841301ae28ec1ef82b50e8e50fc2078a3906f60ed45138a1f05e607cc583814f029a052c52587770e0a088470c8d87097233da06bc059073a28e41b9866f25760bdc06f8a5a80b328f402c83971475028e0518a3d00b228ec1ca8a39284a289c17d8e530f6a1f1452d8a5725520a8c58b40a3882606b406b80a30352394a06bc7790e1209547ad87751476056408a40a3835a28e405181a901e1028e3bc841307be50fc13880d71f1a2b3c207814f146a295c37387050e0e289c1b08a1f14aa292c0fb82e901463422078c1ad0ef2104c68f81c10aa2056c51182af0362103c9dd80f1146a118c0358af51a9906c600a834506fe295c3d68a5b15c22ec490641ad802a19cc33d92bb14ae06a472987ad14b62b841f2920d0e82125c885846b215e15ec52841a985fa0bbc51392331469016651e805914ae1bf40d48a2d075e0ea450f8a3924c22bc432c41a98e8e1bf43ba87770336296c3da82710cee28d417690311ca5066e00a91ab2216211a02cca3d0e8e1f140cd8271145a0ebc17a83a9143e394c51c9261160e1c2412a8f4d15e2292c818833b06721bb40f78059144d066e51e87c506de1d1c51a819b079a0bb472981a914aa2ab4a0f862311be231435d866304aa28e41d58a1f24c206b451141a9947a1c143ba8677145a0c2c1d48a39034f0dd410a931483371a2434891ab14b505d60ba819b00f637cc02e8d3e833737b40bac07900fe3534095d1091c7504561c386db0da21b6436e88b5143e0e641d383a31a3e28f452c8a2d257e50941b991bf0e821d9c0f78a2714aa296c0788303146a045495d8a56822b1eb41748f4f258d03c69dd8fa881bf295c3d68e5281af1f641bf86fd07be2b1206ac015046a08ec00e40cf802a0fbc2c640cb803e4fda050c41b0a02408a04fc1770b32229204ec033047901de03c8d4c80b318a45b7404d8692406200dc59f1c4d00662ef8654802b005400d8615013a275c02c80770846107c35c8cc1063e355c11387051ed6071a00ac01b0c2a027400c8077002a454460680488037027c04e801900b201dc06b801b133a2734026824b22a2271c48089c50992032c0508958809b016400d809d13ae006466089d101aa1b5c4e3401b81ae027c04e89d7003201dc3e282ff063e037c7628d5701aa1bf44f689ab1412252c18a8363035a0f3c4ef8db113ee1c6406780f1022a283c0cd8995003601340fc812b12f9006e4d5801b043e04ae1388340809b01dc04e804d063e355c37e845f002a006476280710256063c0ba419b84521a3c7884175941201dc3a0809d08b20fbc180879d00c625f4863866b19f504ae03b80191d8a0274026831f1aae1bf44a5845f002a01c46a08ddf00d626541f7920d0b524e2208ac423083e1ca2078c09d13ae1f1403b8019013e035c06f8ec505fe0c7c6ab86fd129628244d5845f002a01c402c8423083e29a44b281f71c56190475b8995062201ac6a040df85fe02744eb87b50032016403b8cc1141a26bc125915113e2278c48984c9014225a206bc09d13ae006402c8077002a1c1406b831f1aae33048a88f67008d035e03b870500b2108c06582ff05ee25c4109905a81ab081400c40a183ee091204fc0770e120c6c6ab809d13ae006402c81a71981027603b80190fae027c06b870902ea045404e80d506de1e9406f83d102560ff40d981b7014203c4376868d1bcd05d62f784230c2a31bc0e382150bd1) (ReplayFast.packedGroup 6 0x3dc1238cff1986344467c8c331a2a014c24485d100520a1c12085bd1dc23044433800b03c2078c19183251d964fec67181350a0e041c860884902e60e2c2284423826a22fa123c1971ace35346a28d63051a091a0cbc07b09d6385c72482471c9903760cb8cff19f234540e08cd4813f01dc328831d177611ec217809f0a2e037407b8159088e4bbc22781f2813f2884124842f013e053c21180f72352024422f844701820dd48b24423829e21345dd8197080b33fc68a82e98d72346a0cbc02308e6065c6b38d4d1a8a34c412082870ba2314a0cbc47300f613ac2718e171c9a050c2e88278813f2eec04f80dd832e33fc6618cf919c634546898cd50ba204b404480dd105622fa04fc47b085e03dc0ac874f109a111ca16809f0906136c6b284cf17ed065e23981971ace35346a28d310383090414383290809065e25184e2821f0b5c4558fd31d823f7203bd2df00ed037e23d81590cfa1d3c87b4077858201dc0e0819708fe46e48e08063050a194423f82e92456043c02b8d451a7e35546a68d650846358c1fa90bf09720ca423780de832f428c5dd819700ee0d9c0e08cc31a8a35346b18289267e34c407b91ef251a15646b2419b97fa02b20cbc1c1085e01dc1b3814f0a2e49ec1248a21063a13845dd8a8b086e35346b284cf1a8a0a246b6814f0a2e49eca0083f71a6203dc04891712352117c060819b068e4aa40cb8bd70f5a2f4a0e0d0eb038201dc8518367a03e35320e0d0eb00ee19441b384ab1aaa01dc32883670956330c0e0846a8957126c0178fbb24de0c04544934088d7353494c8d62838303dc03b865108f610dc0ac855f038235346278d451aaa34dc1448a8b005211cc098843104f235b43fc87f50b920fdc42c886b0cfa109c3aa84ad21f90d9e03b8367165a428c6aa888f1986351469b8d311ac613241648329011212e480a436780ee0d9c2358d54886f30c40e08cc286cf01dc8518d4d19863514a018d30817b03dc834814b251a05f405e4077a5be43ac03b435b9c2e01f46f141f1978e341203bc2c100ee04062ba857680ef01a45dd8077111e00b424484ab092e07c48f781011a2233e467184b10052141c09a84271546219c2cf88731a360d9c21b41f1895601a45dd8077111e138c0f888cb020233fc6888cf91a3643940a383f706b621ba0f8c4e3111e00b420d8a2b03e2344460c8ce283e3009c029807b09d6016c70b8e491b821fcc3fa84b91ede022440781f0895701dc0348bbb095603dc273814b01224a3422f80c102d20dcc0ee85910202344430c8d12820301ec275810089cf00b42738d111a26338c09a943489cf00b403d8e491c961424a1a44ab80d22eec03b802d09c612ac6888d13028e50d2255c07b09d639242438e4a894713ac112c07b1c9644ec6e0407780d22884112857519fe01dc6f6422588f601a451082490ca20c74112815901ee2a2c3a7809f22e223b4048845f01820dcc79785470cfa0e447b4409f813e01ec278409f9c96370404f8e52844b01a45dd84e3004e11ec5108249005a1224217865109ce145c0a784af109a49ec27084f50d021a0c2e487050bae1da437280970956128c92a84ad033605a421588670ffa21cc112806c89eb10bc270806914420924142904d280233fc67c8d1b06520fdc5be8ba505fa29e459a8b2489cf138c0348bbb09ce0a148c584eb09e3139468944eb80f60a4c70b44e789ce500468944e7804e500467c8ce30652022409684b5217a338405644e599c6346c04fc50d013d138e66a807b1b1d137e76688948993008400f8d8a898f04d467144c58f161f7a260cc31186a4fbc66190bd1a2512ee2d083fc895f11ec19d870f0ee2156a24cc143026235e2241cd670e4a35b2235cc87038101de0e0807688cf215c1e344659b5e4432231d1ef1b81117e048814b2239116625784bb114d1146928864e88731404551856316f1037e1a8889b112e1d54416880f14f6172406f44239a62043c66a4421a72a42f220fc18f1ccd10562cf91dc882306b40b143dd87ba1d2a1fec4b115450fee1bc93ab1bd90fae74281471b3d0f8e540862315090f761a98f431ec50f6e24e82e687b3310c79a81ac87af067c7fc43d581ee48d21e9c2a904b61c5c99b834b22650eae07b83aa87a312fc8bd43cf8962173421243cd8552194438b825b0d8e1b4493791e50eee4c2a1bec47b06f9088e15182228797141c29b413785463cc481c813722950e362d690dd071a118c65c40d581aa2a7a1b4c47b0ca20b0c14f9107213e483c8c587050b8a07b41b44277919a09dc8e943c988121cca1b4c2c328520da4a1543b585860a7c4129429061e17141ff840b1dfe1a7424b874d0f3d0ece044812d015900ee14f803a85830b0c873407382b22a645c7403b80763e54160801300e601bc985817b225d0dfe1bf9196875f0ca40a180028757071443281590e9e060c26f43678f220d9a1d3c7650fc10e9615888e88747079c150826304363f242f0833716ae0d1416e86611f9e477a1cfc14d21550bd632e82f48733396478c8e18872f125c185865d042d0e560f381f2871b1dbc62a8a8a870b0b0ca148ec10d390e0e14e938a870313342dd42e185c22e5a115c013006208ac10c41c18936194493781c086ff1b84173437d8ca2436a1bcc3f507f2394a1b8c51109320b1a1b7c2b91581)) (q (ReplayFast.packedGroup 6 0xf4071831b092619449378035007e0fb480183310c0a04640ca8fab013b336c04e4195840e007204ed21307c500fe071831b007a124c328926f065e027401f8d731f550276197831b1ae60cc410382f101e62c8c047833f085100fe071803d063600fc909832f0926194493793dd06be07d43048b54807f00f4071831b065e124c328926f007e005c047835f05b20bc4304809c807f00f4071832f0636124c328926f1ae6007401f839d040e0652071c4930ca210bc071834507da11ac071865109260fb4217803505b60d9a071c4930ca249bc01e821d049e097ca1086e3006a038a10ed3a7043a005c0f280c12092456a235c0f703a6100c9dd83e523b10f8e1f181f487db0fc41f686a081c7023c80780f32656038a1ddc3bb02924a4a228cc05098e344221cc41f1a29046687a811888534d3c07144058f2216ac3f342cb859647643c98f4a87c70f8c314862515f10e7601f835f201e4cf205dc4290176011a137c40504de2d645d4839d177d0ec65f185f9169a1ee45f243a988720ec45db83a917b50ec61db83b1174d10e65b48b91075a2dd2217d21d007910a682992731fb510161f98ba304dd0f360489339018d0ed66c7812d1b810d062588244844f1744113430d828e089a174d0f52289067677d82c8832f0674038403da14643ac01e413f9a2a1c9468d403d861a04fc2498311007a0c3409f849306ce0d041da413f832e04fc8d182e9079a358a174c13f234600f4174835b1a890ba60cb813f028211fc18686511a0613fc2028029097504fe0cb842105d210140cb8429027e008c03c8d370a0e12ea214c2e9080a065c67c8ce30052473a210cd6300f23442174c03d061a239c0fa840505d21744014888f032e10e46888cc3028210a42d08ef70eb6346c3c88101061a124c54e8cc3007a239c01a842119aa2a840d64429a3aa344a202c197080a468c3498e3a880b00f40f843ff804212cc09741f183e235520cbd0eb032d089e2378226832f00f46778dfd1be60c344738e01032e378a1bec46f0962164c39e431d95064aba186c30d007a01d46ae8e4500fa37ea186d1a3007a01d46ae8d0b00f237ea01ed0eb00790b5e6c78c191b81089e8338899044d0b066b18f6f1a61091e7298e492836392a051ce871d36506c747406789722d0201ec0a3007a2e544738493048e019c5dd840505820ffc6a242c18582393403d8d6685830a4c08381311a6e01ec6e0424781460b5c01e41d7804611cc02d87f510d643940838d8a807b028c473803d198635146b38d631aaa065e1498246807b028c4738035058200f418e8d7b032e2eea01ec2df063e124c328926f05860a7ca148ddd1dfe0ed487c830d03ae3b04304817f002e238c766803c8583028c473803505820c746bd819706f90ffe03d8e1686fb0b045dd431d99f2345467f8d111a0a00a42e88241050e12c4447842918220364433886d0652002c0ef8ecb1df233540d68ce3026a141c92590c085af2e544738493063a0b5a033c06705cd0b5e1da837d0b5a1dbc20582d70fd20d2437f873285af0df42d6876f08160b5c3f481a30dfe2d1c83c43b5853e50a44238ddc86d3051c90c42c188160986161829f061d028e03a80a300ed066e19481430335028e16083b480ef3ffc7224075a14601d403b842f01463c641b382a904b60c34189822b18da30d403c8c4e8457096c1158260814701d41ff80a300ee10bc16f831f06d10e16016817120c5028e03a83ff00ea01dc8d181f505d2028c66184391aa9028e03a80a303e10ba61748cf8814701d403b81f5111e16f443388730aba17bc161829f28523bfc1c2869d061e115c98587cf014510e61499363020d10de14981068843435c25c886d10e23be43fd842100f246dc54d8d130362346a210cde3178233ba1ffd0eb06cd0f4e2678bb4879b01f4724436782020d9a1a6c5a10b710ba66a280791bc50b5e16587930802487a0ebc2cb07fe0c3a03ac07521e6075c16b8d4d00ea3c645dd82e9144209241469401044634c216bc0751e32075c510824904460ba403d80751e320b5c0eb84e302860d346e08089063a3cc472582b11d910ba603a8f1905d2335466182d721660d34671812d01123b2418e8d12869b01d478c82d703ae01dc5108249085e053c28b927b1e621fac2238ff685d301d478c8cc305ae075c859802d09122884124823b19c60c7468984c102ee21ec402806c85af01d478c83cd17760ba46b18d4d25320b5a174c0751e320f345dd82d71442092403a83cd00f639240118f19111e05241a68e5305d21d6c60c84b921ae37042ca886710da392c4398ef9092e2de429d84cb0b22493a1a6c075079a01ec7248f1905d2052403d802d0912008c03a8c190972435c6e0886711961ff44398e4b1e6210e497142d780ea3c6466183cd19fe34445108bbb04920b5c174c22309c50b5e03a8f19216601dc68a8c190972435c013814719c6219c3fe887324fe10e468988cb05d108ee0ac80f70a2e024493d91a9209208ea0ebc07500ee10bc1e9825b07a9043e048904903aa075c0bc823a813f12e40138aa280eb027c24d82d700ea05ec08743258262041a13cc3f70699091e0a48106813f01dc21783b5013d05ce0a38420825f0ca45e086d3025e1fd2083c5d101bb11cc13c409fa1d6027c03b86630d122eec447841b01ba) (q (ReplayFast.packedGroup 6 0x387a115d3a1256241ca106c0290eb612c42ca41f980420a4c9ff41a7834e3a2a0fac2932835028e0518e2b0526345205bc0b703f2393201fc03f007a07d481c82a31e620f9c78782dd1fca45e41a380330e1a0c5c15b8091066d08261319161215107e63588e9883eb07d483d82a91c6507d62ef825d22f1046673386ad1cd500fe08c803e834f506c74941039af6223c682403f807e11ec059c65705461a0a01fcf19007a02cc01f8dbb25fa3cc2070cd1900f635aa01fc03f01660aa433f85e30de610e4223803d055219fc944825b105102ce15180b2816f1ab435c8e50816700f433f80b321a2178c88a40b39ff2010c01e83b11ca602cc04981f4816700fc7fc80430762394c01e933703ea08dc38a40938e023c3a01fcf19054600d401e803f261619fc9ac80b90bc610fc9df85af0126096c97981a7008a07e4207844307be3e3c9a780b32049024e0f380b6807f00fc38d871d076232ca01fc2a3007d01d622b92e0807f00f4985867f0bb6178c01f8075034e083203ac72d1f3616bc16c8e5300ea08ac5ba82ed16bd01d601a92272786235201fc67f0bb64c2c01e8313034e00fc13783e7061d00fe10482591d6609340708aa6807b0b6c01f807502061944049803d08f6107415680768207024c01e82ad00ea00fc081807685f711d41e742f385460e520f9c47b03e509f61818396838711d40e141b7862a09f20c3c187036d03c601380f08447015411140439e06010a174c46906a90846239821085c711d41e5421788d2085a170c02f21510b3e24883be85970c549f742b78e12485213fc46f107d09863448bf484bf00a4608422388320f0a10ec0530bb1068e23b873c8207068c01e80930bbe0aa48b99127219a0b2c049803d224e177c12e91ed22e63d6c03a803f192e040a0d4c4871b35068e049803d055a097a0cac1cd009d059619f81a282c7342c0c78e5e812700f478c803d21e600fc03a8077007a0aa401f819502c6194413087cf0126433434d91d90b8a0c1410d409384c201d401f8c9902c601d401f8c97032a1f3c0d4803d080e1004154876524e2059479a869d01aa1714049911282c700f478c816283f3104c1bd8045043906a60d483050d39058e0fc822300ea00fc01e82a9006e096c95a82210b8a3d145aa8162813b40e46ec809c84bf01d401f826100ed08ae17182e1166d088e03a803f192e065401e86510bb6178c33a82f3007a00fc03a8195085e19d4111865109360c9c1ee8b4284473c6403b4215a7ce4612109c4a90a45083e0258afd1e6908362d78f9b0751065601e8f19032a07e601e803f00ea43cc03b4195807e00f432882a9261619fc93785db04b60c4c0b2869f0b8a183c593821906b2111c01c804882cb00f4154803f0455058e687818f1cc100fe473803e82330a8c808411189ae1b9201fcfc5007d03466108d1a816f4efc7d59112807f00fc23d8651092600d405c803d0c0a410c68185150a2649c401f803d08f6194415186848133166472540439e8a3c34110403f807a3c64249803f007a178c08880b7006a02e421786510132067c46880bb277e103c06880f503a2010c109906f05e1010e2f18111006a012c24980350172010c0b1927481a300f401a80bb092602e408c80470426082483782f1012a059459684c301c22eec06884170151034650e8ae509de2b7a04cc03f007a178c08880b701320342088cb47006a3c940234099822203d401e8035032a08240228ea90672129c0fc8098832b00f42f18035277e0cdc1518fe4822300f401a93bf092602e42f186050ca2011c1278213041241bc0ca816505d2025487a82cf0cea0d7c1908111056d06560e983ed067e0bc2068c0b7007a00fc2178b0302ce0654106825f04120342106c4c30e6202a45728a7d0c5239320cac035007a124c328804704be0b3c0fc918908860cbc0ca41f9892600d405c8b8b0641058e10686790cee1314249803501723f1400e81f9228902de05b803d007e10bc24980350172194446880bb02323eac109834f044502ee2068fe1264502de01a803d007e02dc10a820f065a011a05bc03d006a09fc3288605007e178c17d9275016e058c7d582090daa00d413f803d007e0bec24980b906ed02de2498035017206b40488fc5041202dc05d42fb842608347d5841084ff00f401f8493006a02e413f82a3073619d417d8f52873700f41bbd20f1f3e088a13fc03d007e178c3028b61168e03dc13f86770cea0ba41ca427f8fd209fc3f042e9892600d405c8fc505d10d563a89324868b007408890388167047c5a9817d05e100fe01a803f007a0d1433f80b31246097c1bb8046868b0a8c01e4331809a411a197c3ed1e0d0c6e1238cfe85b743cc01e42d985b2306c3e28bda848f091c71d42d98f821efc3dc8bd8843b07549cb81dc8423008c9a54207911e3754746873d1a35065646e836681731c8499d40b5874e437c3f0403f806a00f401f80b3016a02e40ca804683eb0bdc17f82ef16b504669c293ee81c7038c9f98bc481c7038c1d683a11779038e5d0839b174d02de1f6926f071e503a059c09d0079028e68a80a31ccd02760f382a3043d00fe249865124de00f430280e306360cc401f83551ec60fb480181190122024c05b80b30dca1e5c35083e103a600d4198809d00920844343843b240a163c2d88a408233) (ReplayFast.packedGroup 6 0x3dc99082e1088d0c7607e8035063a056c193805d06ce0b043558d190667239c197c6b51a290b0603d8d451ac6174c1608fab047e4dbc06e81df026606b469b43278a5200d440a8d051cc6322c5dd8e1f02ea125446e8021246e33640b481811b8a04cc7d392a51b261fe43f9934123c220b4765823f1cce49a42e79064863b0c7402e8367017a1ad49888d14817b0a4403d8d6303ea12c42c980bd034634da18ecd05177605d418dca9311b90c5e1e487de85573e3c15580c6860b389c1948d9c85db13841a491c68353342c0d48e7885bb3a1c2438da085b746e478a8db516da360216cc2b915850ade28084750b261d8429842ad8272286a155cf27018109be54192c084bb133c6ae4259a01a0b1a097c143025d09462438da6806300cc0188fa0841b01ec6b141f59a62121c6b141f18f1e1f9a0adc28b052233e208cc36b09f503f607e8e6503e20464790815a83e3399402e8e9103e2046472593d31aca39942388e4b11ce07d4714826327ae399474284b11b3e130c1f580f11b9a053417e8a7c83eb3a142588e7b08e200a41458ef510ce21b43fe8ef90ec20b34177845324fe14e45a4816902420fac2c8903c83e3056c73241a785c6467c29c4163815a45f429c415b80ba35940ad8e4a81fb03f4725415b80f6344a08cce4b1cca01746b2807d1bfd03f674886b51d1d0276194846680cb00f4032809d01fa3a4a051c09d00ca00ec6ff8d1300fe392a04ed1a300ca02746898079006e359204ec03b1bfe01960ad8065054a11ec031406580ca02742ce803b01461e043588cff00f21e941bc84131a9a058c01e8bdd0f424ac41f893d4814700f40f84065a34600dc01e809d02b6019401d81190d5a1e942da829f007a04643c083f908f616743d2864517ba063c0d38cc280cb056c23d809d0b3a00f473587810916028c15591f91b2632140328dc4814700ec051415b813a00ec3d2803d0b66056c209820d21d607d2106ce8b0d6239220fac3f90b3a1e943ad8bdb1eba2f743c081f1a04239420add1a302b5069e0b8831d1635056e0ad809d0206069c01b8420834f069c356848b0f02167428081411fbe224c440856d02e200dc6618d6703ea4b7c6a241a7807a3a2c68c81f51c5e01e48618d6a82b700ec01e815b2346028a0adce3b0d6239aa08ccd1900f200dc6b540a3806e07c204ec03b007a3814051803b1be6027408c85990f4a00f4702847b055619143c0815b02c71e942da415b855647e423d8f091b02056c6f141198f4a027401e8e050f0216d42cc803d1c0a1ab43d2811882b7083440d411999de380423d803d21da378c149829f0c8a2e4a04ec03d1c0a0274051c6b11bd902768d1803d1c0a1ab47008dfd0f4a33bc0fa8de322e6177c04e403b807a00ec74980a301fb1ac4725409984e24f5201dc0fd0d6200ea04bd3330a1a372a01dc099034e00ec04c80fd0232069c12c831f0f021e9401e80a3190202dc0ad814f0a2e4f340bd935307220e3c93d809702c649c4128917882b73914239805108f610642458dc105e614340988e1705921fcc43988490d1610ca01dc03b19fe056c8a34259a6aa125418f803d007602dc32b82e70dc2159c87741a78132069c01d8237a1d633fa0d3c0990f4a015c0d3803b06360a4c115d2df1c2d069e01e803b016d046604c803b1c7503f604c803d023239ac1158e2f01fa43ac68c40fd850e0fdc01e82df0f4a069c6578cad046e36944578159268203dc6e98131020e03f474c423788e600a40a18bc106521fd4993880f070e4d4c6e9808916e108ae08c803d1cd6026478c8d19051a069c11b822b1b4908de23d88af05e508ae01e8f191a32065614694008233026401e803b1ca103f61358a8927aa4eec0e940a3806e026605180991c9600f43588e92813343ac07e86b10131037e014832901121164056409981fa1e0405187a5007a0c7c71d8cff190200fc08c86570132053c28b816305ce05f424e87a1006a06540d68fd701ee454c0f684450bd2037a04cce1719fe11cc6a68dc108621fcc44080991465065670b82371b1d058e28b814f1c2e00f47df9371095e363c8d5814306522ae208cc0a30f4a0c7c01f8e1719fe38ec0fa8e4881fb028c01e80e11ca1028e875803d0146046468c8c3501fa065412e40fd8232344c01e8d190f02341466187a505be0c7c01f8cf901463354194826f0c2a08ac07e8445093a058c27281d18a2e0b9a07ec4b50b321e9444a824b01fa09645dc8bb3230e07441d8426f807a346412ec6ad1a2909662cc84b51772151c5d9420d86664aa41b98c1c832b09a40ac8a990f55046608c824d0f4a0b7c18f803f014604640ca820d0d5a10e211bc14f0a2e0ca40a184af15710836149803d195e3a640838143026236946e980f72062170c3978447006a06b20cac03d0f4a0b7c18f803f1c5e1ab47154119807a028c3d282df063e00fc7328e6b19161e0408c859904560654222849d03f30a7c1bf419584d2387c44a8c592536364c19481431772065455c4119807a0462051c7a505be0c7c01f80a319f23444689820d1a09028e08187a505be0c7c01f80a31cca3a147148f9b0eb605242588d2c81471e9416f831f007e07e411b80a3049b18540c740a38f4a1ab4051423783f21e9416f831f007e00f474581f51c5d07e608187a505be0c7c01f8e6303f2))))) (q (q (q (ReplayFast.packedGroup 6 0xbc0bd931f11ba111c095913d0096093c09bc28d05ba09840d4412b805e05ec76c806e824700f47508e931cd6048c74585ad08f61dbc9818dd3051a04c407e41239cd6008c28084b10b26068c5518dd3028a05ec98f8da48013000400480d11ca500260918e3b1c9604ac72485ad08f61dbc9818dc10012143472485ad08f61dbc9818dc125ce363c57593eb0f7a12b41428131042104ae0878e3a824700f4091812b0b5a11ec3b78c55260601ec6aa8c4b1ad6359469b841908e62a2c09081591a6212d4146842d1576172432490dc825701ec6b292df1aaa008c6b181031a8a0a240fa80f7025634dc09991c9243104ae9fd814b08be0dd41b981490e61048e09185ad08f61dbc981807b1ace02cc6aa8d371a8a0a24192412380f6358c6aa8d65021f140401184b10b260524551404984ae2cd47d081f11ed2012437241098b92174409b8e1681ff00f460f40fd8ede11ec5f380ff01b903ae68c8d0b1986344468a8cd521ae037e85c929680cf0a3410840099a9a05dc6e040018002393c06f8009000203f40338ded1c76392478a91b91b1e4ef46e04067800204ac07e800101be03ac6f68e3b0b263534029848d0962106423a85010ec248048f888970c9621ac72888e700cd03ae09585011bda39141c28d4c81bf03f400080df0011039e0ab80f7089e017a055c86d1dd6204400580aa81bf38ec02e8d4d013f3c8472484b108ea1d8419f82b70142385c44b8e45262221ac033c2fb1c99002600080091c75018638f8440801301741b380011ca600242d6852508e2017407e8cff1a9a0a6403082251b1e2bac07b8f2f03aa100c2048165002e079c88e406180ba33fc14c8d4d190216b40a780612802363c3b9809101ee3cbc204911c80c3053c2d68e4519fe320418f940127ea363c70b80f7021d002602e8367000203f4238805d0832392467f8d4d0a021d840a480230532123402d87f30fee1fec3fe8ecb1df2087449f85391ca2363c25690691b82108c0bb8109000e0e1c1d2806c80030024734800100c24ed404f4061801203f40008e6d01be35540338df31c3e027c23e91b91e2a01846e28d93024200948d68089103a0ca440780ed0149027e00480fd000239b406f8d5500ce05d468240679916019c165944280cf16b4033809f0582397a04fcf211a0a387c0288815013e37142868431066e1fca04fce1f1e4234140a788af02f6027c9e640df80120c740348009199e000204fc0df1b25002602e80091ad2027c00480011e4209ea06fc289055e050c7c78a608013002400080fd00ba056c6268c491a7e0d9c78a847d051e46e469880631a6e46b4410881d105a216440783f501be0a846a240df8112048c2e98329040613ec1de81e103c603ac073838b0712037c3f6415b80ba01f41b3847d00c2018c09082db103a0a844358ef506b501de79191a916460682024c5fd0c7d002602e80011e4203440008f2108e2017407e80490a5209240048263213201dc018815b19aa30e4661415b852201ec34a40318b5a3cbc0188faa80133c840048cc319f24fd403b88e723010026790815b00f6351400488e702e71aac6b5400980f601dc242825d1dea219c439843500120bf49b74049800201741a48f2100f60cba000c0011cd20004744805d000235a4024809f80fa380a024c0fd000205cc02485010b26420c0908157013e368a024c05d1c5a0d3c2c984b1006a140414382411d2e11140248fd701ca368c1b48147065207da120c4b1005211bc2e8824104be2d241dc8aa2869f00a46b48e7f067311bc25890bb217905ce02e8001250d02f6916893e800302f407e800102e637cc03383391cbe4e3c34943399cc637cc18e8d550a02480444988810d564e64735431d80fa37ca0b9c17300ce0b06473944282e7398c23a8e5f0b260b046aa8e63063a05cc6c9431d8b26140407b88a5251e05a49468dc4858311d47ec8dc500aa0ce444982e280cf1ad47334001817a03f402e80011ac601f46fe8067068e11c473c90bd10ea21a487293d880cf0d1c71393f51cf1000602e800100ce0b0498886b515b10b06033800108e2017405e80fd058234fc35a8aef04c60a3c3b083f506a20c361918fc8858301f41608dfa80cf000407e805d063a0cfc1ad400180ba02f407e8001061a4c4403383498d6a359a033c7610a0211c420c8053091a1ad4258859323e219940338354861b00d41a4844511ce3f5c355830c86931ad419f8e2a800303f4280805d017a0d243b0834f000235721a7c761051e0d3c13182fd05fe0a843cd9083163a2c841ef814d23ad0d3e3b084710d6a0d3a1aad3d71b410d2607e805d063a1d84238833f0691019e0a38066869f028473e4349814238921a3c6b50d563a1c4738e8a861b14047178da50ba6164c186433f8962470c44c82b6864f1fa41f287de800312c42c982b716920004449431d8a02351401484b10b261d845a440a1805a014c24290bd0142443c22640bd863a03f4193805d017a330c6888d0b058342f425888751fa20ada05ec32700ba0c7407e8175017a017403d8d6300ee0a44160833f10ce4be219fc02b090a0174439825d08690c9e18e881501fa34147318e5f00a20a442808bbb02ea0c9c70f802106721fcc0a492a48673140419bd319214639aa193ce5f0522014464582cb1cd64c643f9906b1b26) (ReplayFast.packedGroup 6 0x56c288884c808b00240258d1b0032011423d85ab0ede4c0c6718511109a056466a8ee9095a3414044810f00dd0116004804b1a3600646888d05020601140248cd50986024c0788ce2812712442d58c35186214740bf8fd5249e06242c584d90f1a024c68a8445166a3da494586470bfa14ba049c03d0165012624880350b5630d461880f701fa111421e88e51f2e4a2c26c84d51f3218cc024876b064d01166888d050962040c2d5803d1a3244b466182b3186a30c4685809319aa130c0758c1921ca338c433851d02fe1ff443991e30aba2de42f784cb1f2216243c68f871ed219f43e787cb03b62fa402286408127341468584b10b5600f468c912d1986123c1598c35185e30cc61880f723de024c671861501a249fc0b481db0806102479a908521522cd467c933d0052132c92c842681a3141c25884190ffe20047e88869068621dc29c8427084a2de401483808127330c685802d1a0a00f468c8c351862345485b8cf91e62079c1518093248e4ddc842404b80320024068812100961444426812a81a30064004912d0096034423d876f1dd212b4896828d177610b42e48b1e830312cc2588d928097012c00440b59f421e5405a404ba25a2eec94c820c803300240258cff0032035e098814301ad05e60a2813301af118c6c740198012012c7298cff1c9e00640bc85111ca2394c14c81810922062406b8d8f280238ea06bc491190231fc35380d71c99060614c912d1a9a11e40c08d8f01961fd443590e51c7506067228e530b5638ec011821101ba4a9425687f325e21ff443991e315b615720bcc1791c9d05f620c84b108a905e60bc8e4882f71d8420d85070686212443a8893034d006667f8e4f02fa05ec724886502d2232c24b8cff1c9e11e48968d4d1c8a0eac01684891b1e0a6406587f30ffa4b8c00c417d91ce393471d8299024505ee67f8e4f02f30a6403ad40b1c75012e00480750096346a0adc45123de0eea025c15b1a2e0ccc02541738ec2141c1a0416589621734122404b9a2e012c8c0415b9a321aac68b404b9a1644b46618d17009634440e283ab09963354682881524b24392025c8cb0f22125c2d58c351862149432e80190d3608e416a804b02973b3432186310c6a207c2024075801244b403a8c20825704c40a18dd523de369a03ac009225a4a1c03a812b0011035e06b843c826f16ac0bf873b029e04dc06d81d90f9e162209bc51102fe1cec981812f81b65032095d12d00f605ca03ac009225a4a1c00480750256239c14888cb225a01ec69b8d670262048c6aa412b88f20a44896807b1ac60eac69880cb0fea21ac8728d548247173406e4075801244b403a928681ff12c41084075852244b403d940b1aa9012e30786cb0db23fd418b8ff0803319744674009800243ac0048cff01fe0024000803d1862346c6898d051a3230d400c847b15161dbc0908159029e33546718027096a02240258cc3021e01d467c410f804e0ca458f80ad0b922044436842a809702241598ec9117e342c40e8445101e34f40d980ac803334146898d110a02164c0878123186200640178c350095043e68885931a0a1404661810f02474e3466a410f9a22043c671928f273e342a087c0f70b26140461a8c31263e05a40be8179114a2cd44728d0a81ff002467f8009000203f601e8d1501671abc68c406f816633e2025c0f71f2636da00cc02f088a4d540c24009800200f400480191ca631fc6408e3b1c9611cc011810f1c9211ec2d6876f26063704286804b15162bac25a865725be014686e8e170b9204ba025c5ad08f61dbc9818dc11c7600bc0a58d8f076a03f4973828502d2453a00cc0010012012c00c805100de321c7368c8b151616b43b78121029e371403a8d9301120a3400f8c8b190e11ec70f8b1f065217243708553095a02b4409882d05fa0012037c00100a201bc0ca8da6812f0a3425a821080eb177c1c682e080df16b423d876f2606315458f85c9051a126421684ad096a154c62d86e080a300bc07b93211b6e05643a78301088a18ec26d91e719662a240e9933d05722cd200cc0191cca4a6474240198096002400c8c871cc601446c982f7090d014664580fe8033012c0048001007a00647508f9b1d1a122c25882070a0201440bd931f246e369c1288457028a0a1413f40198032025c037812305c2039403a8d9d1b9612d45184123812e048c03ac0230962164c0d18aa3028635e2037c02f01ee4c846db83012152111431d826b05da01bc0b48a89194244a464c406f805e0c04038806f267a4334142845104220b4c2588ca0803300bc0bd931f04ca48dc46e84c308ae118409585df05c2098c00c93bf00ea12dc8f6876b12462e1c10a412ba532048e6ce94031c4d03fe01780f7264236dc85493fc80970024000812300961abc747404b80020024091804b0256000401e813701fe16b40a58499051a03f20a5c5ad0ede315401780f7264236dc0ac8f2f0602111c42691e703aa100c2048495094a4bcc55341378a2e053c42680fe809700040048123009604ae3578e6680970004004812301fe00bc01e804b0256052c18d9337088e093c09b913c8297052c1448e2706fa36f20a5c2dd03ae050c6ce837d1af104ae01780f7264236dc180844726aa125487488dd19b208b40c0935b1f42294c93580c905564f9475984428097)) (q (ReplayFast.packedGroup 6 0x3d40e681cb037e0c2415d85872312033a020cf0908ae0a9c855825b05be0c7c9728041088e00d405c8fc3204e07340e581bf0302501c18483ef0575064625988a2830b05cc7e1418385424dfc1d1418183ca4ad4848927482f30a6c719417384b6357c14d90911fc904de9f8855c8213079c150827c81cf12cc19480ed01cd036e09b873b02fe04248d580db0b1104b628b873b07b5024e044812d012602920b2c49308fa197418581e705424bfc10b415b892e46f20a5c70b0bd104c681c8f3105ce0f9c87d412f8cc232fc90d830882571dbc07e40af82a2470402f845b015d02fe05f84c282470ca4514410f8b5a2a2c20593ec821305fc9b840618e42018207ec657284503ae3bf8ddc81cf04ec0fb862a81c30a7c0fe40dd8986054499c40d7805e0dbc16c804681a31d8405bc46f0ba6470c05b886f08a64dd2065c7a5000102de2379158816b00bc0c88277035902ce248843d09b24c5c8f040a183ce40e41c8809506420bc48bc409f9d9a076a049c4f3015901be3ad841480b304b40bb80891466208c8b3405182863af2025c0352516402c24f901c8093013c917930080770ca412f401fa262128406140098092007c004803b09220c4400f90eb0092007c0048059007a02dc02593111c2d012e0048059003e00ec0818e490b3e38ec2588e4919fe05e40ce815b2829012600f804b1e32002401d912d00b238ec67f847300464b7c72280491c99012e00f80090076016471d8e170052014467f8473009611ec14980d700b61fd4435940100de47fa025c0591c8a38ec00f8009007644b467f804b1c9101be6d58d8e80b3007c02c8f21001200ec896803d00dd0166004801f007a00ec89680591e3201be35880e080b3007c004803b225a01440818bbb00b201bc6618d451ac634c4144933e80df01ec2718cf91a224394437885902b609e202cd12d23de01646618d451ac634dc144813301fd0166004807b19f2344467180290962167c283845115450146875801e808b2d2c8818f0d1e062e1201cc5c927d1007e00f8f21007238ec8848d4d1c9e00243d287790d521acc7288e4d11ce391401684891e4239240298e3b013e392c0228dc1029a47bc0288d8e808b11c409a817b0cca05ca00fc039003e363c67f8e3b1c9e0a64a00401f81ee00e471d8cff004644246a68e4f00121e9414c8759008a007c6e08131254a1fcc09188730d52393472888e71c8a122401690bd04222de472584ad233e13a42d480592255011671d87a51c92091c2cf91ef26be370201cc0451e4200e47448e6900de368c25c80090f4a1de41fb81470eb6130c2cf8ae71812073c5e8406f80123d9435c8e9711ce39fc0ab805f1e3a117422b91091ad23c84744846f0f4a1de41fb875b01423a448f78dd1026a2b3417e88d1159e2a1a02ac1811665011627b80398d6e002200fc7a523de45c49fd88472206095415a83b080330a6406540098012006401c8e5321d6007c7278f211c92363c23a8e3b008a03c46e040458b563c840a690e302fe0aec0ec87cf00a100e600c90eb0032002401c8e6d008a369c7908e8d1d3e1de46138da71e423a34736814d00a3130ca1d40459e423a3474f91ef02ae37543bc8761026a0bbc17f82fd155e2b349198a86807300242d580191e42007c26180391d12398c2388051068e3c846ce84b5004e44b46b180451cf2372c244802d21ca0224096886710da21cc4088b7923d6029c05684cb17d603941918305116218dc10440519d121ad474340399e42007c26185ab00a23f1401a8491017200e402a84452132190c9458795080618cc3f34055907601541ae8e6680ab01540378c190d6a373a037cc191ba101562378da31af236843b0850702c900e601a849101723f142d5814d21c614740bf88cb1faa47cc7fe927b00be076422e82bb04e200e47d0878d0f9e1f4c7f380550bce111421f40558e221b94303865e80a3007c0c08f21098616ac89680451076014402a8e691aaa322c6438dc51cbe11d40298489005a1aac0bd8e6b0c92125c3c88ff30d3608e416a814a80ab16ac022883b00de1d54049846f0b560114896805501e2435c6e88d3710ce21b435588731df2374c5bc91f50a7101562378da31af20154698406f80de024e6e48c191b3501be237883b0b5644b4037809301e23744a1d86ab0396199c6e9409388de03c486b8dd11a6e219c3b08873181250cc527406f88de368c6bc8d310ec2015602a8507091205f4332824480a3111c17b82ef05fe0bf45bd8b9b179e2cec1168409270d01160a690e30a3a05fc0978fb6803f16ac78e80f723de055c89c80e708ae116c22e8fb503ba07540c4840903060d7c8428f35166a08b411884470886160c623912f24361f7c36486868033002400c80451ca616ac037852508f61444774876f109a12b49818aeb19fe007c23d8e3b08e6195c179805080df38ec7248cff00de130c8968cff009639142488d8f0b56320463f82d70a3a05fc7ea924f280206242c584d9050a0a4c3c68e1711aa49c417890fe80df05e46408c7f225a03dc0258e45092201bc7268445087a239494584d909aa095c59a85fd0c6602d2037c04b1c8a00d432b803d021203747d58285052645340f38e168097008c23b940b00920a4c1158e4c809300f47288d4d021238d2022c0190012012c68d80450242) (q (ReplayFast.packedGroup 6 0xc4115822d1bee361470884b500a108b61e086a71bf108ae10e82178782085a112cda10443050c194829f1519016610a85250062016424c8e0104330a4c0838df280b3008424c8293043201645f98dcf1cce36845e084b506521fd440783b280b311ec1498499020e37146c98221025642b473680591cc908866c98329088e092c14f8b648433086410ece6701f23a5a10cc107042f1a9c73442158a4a00c46f18215029e145c7158e1f078221343568e30842b38ac6c58dbd1c3e11cc87283c110ce3b2c4399117252e38a48568e24841b0a64952415582aa069410a821702720ca41fa820d1565085e0aa82150559082600982090171085623e833b0e121c3c9bd420d8efa411a104d25b041201f48758e4e8413496c8dc80e100fa3c5470b8d8f1b82494c794874481c301f471d40df81be0384103c4491ace353435a8f191ad105760ae8fee81c311f4784807d1c7603848a4815502ba363c8ae8dc081bf496c06f82071acd080e2e88202840f35346a28d550ba21aac6b482031a620a948fc40dfa1d6037a101c02901da04e419484b508563ca400140dfa4b60694577807d01bd048e076812283fb2c341d08b0a817302e468841f98b4a13f20fbc2cf06bd07c69098f251fc906a62f88b7e8173004c0d283670026010c05c81a9186230d40f1c26903c30a6c0f3937707b204be0f3829b26ee04bc15f8f7c825f079c14d812e8353010c8768d17102a34141348cd5096a03b4872886d10220a6c0f38219064604e400140b98026010c66180b9035221740f040ab82d205ac05541e19a1611ec6188cc3186a1a240fc812b01fa441c230849d1a361da42d28f69097a4404265857f0ae216045bc920910f6338c402816b24fe1a4458d41a999f234143f18d17185e30cc0a5885d1a15052e14a864b0832123c029802d27ea3bd416688670eba1d5c3fe887310922de42ae84cd0be61a3c43f806d02d6143a05cccf919aa02e468284b508f6009407681390652078400140b999aa33e468b8d050ba6494c437886d105a204414a80b8821f235481c838f014102ae7df8ce2808706941b3888908f63454095814a8027010c01880ab0026217408740139bfa358c0099329021f07f472440138012004c8758e888027367473c8e6300aa009c23890e510ce21b44398811217a3a14009932f060a0ecc6e540ab9a2200c60188cef24b643ac0518dec814f3c546c040a38d56380a018c031008501662cc805881170ca468b87e30ba63bd414a80aa80633c840048cc304d2426400482691e4230c461a8d0b0146056407b807300622a640e98d131a3605a485e88790115028e7908d0b19aa028c67c8f21186a012c00440a39e42341401384b5014606a468b40a39e4234140138009186211ec19481e1014e0ecc0518ce31a36053c08741e1902221b49f1842a835346c49fa886d1a262044053c329076606a467140438086029c6888e8703ee37f2053cf150152029c67741d7806a3f1a053cf151a2a029c0ac829f0f7a346c61a807300c9029e78a81d68087010c16f81fd0152078c79086a721d6380a021c043014e392468891a302ef078474340a783e2029a070ce4d01bf1a9c72740a79112330c2478d1519de33fc66a80351a0a009c25a80e1215a344c05380df19c6145c426814b8d5a346a06fc027011214340bb9281103a203c435842b0b92174467c825b05523f0c11080e52221029e090814f01be338c00388bf103a203c1d980a7065203947e18cf881c3341401a847b1a2a1a24158812b215a43e40708f311a3604fc68981ed21a233e43c090270ba21cd4611814b181d037e090814f19c602240bb908d117d010e06f804303fa0b7c78a80a881bf037c6fe80df0086344474381f7a23207863538e8881bf037c02141cb82b2072a06fcf150d1233bc67f8d151a1617c42238f151a16056461a83d500e603dc7eb8b510e9e344c5e18b808087010c87580de8087010c0f081f683fb07d46fe41f79d0e07d43538e0c83eb0b7c00441e385be3c8457740df80860b7c054c00919dd010e06f81e3008639e402186631a22468c6a78d911cae02a41cc9297004e07d2021c04303ee39148a18dfa83ef342c021c04323460752021ccff1a2a17c43448cc319aa111c94b84b5004e21d4434842b0b92174467c82a9191204fc0218bff0bda4d0c87c41e381be078c68891a31c79078e06f8d0523463c846f440df81be39e406f8e8703c6037c34485f103ed07d643a85d103e907de2618e89088e01542e68bed25122fba06fc0df03c507d6434842a81bf037c0f8c47d2336075206fccc319aa1f8c68a8d0b01be43920f1ce631a0a38ec5cc8df283c3222479081d99c061a9c70041d78d4e345a0eac0091bd9042e140810b0039072e54c8f2e838b11ec09541bf839e2eba0d9c0f700e605647d5834b00224472020c013008106a60a785a90e7605fc04292ed03a9069e07c8008834705a484b8db481eb0564824404b82f20a6c0ac8a991ff10126222889501ea09a40a7804900964bdc30184de833b0a5425c814701a106560a781731955060613182a11f463fac32e82d505a2056c936820e823300241b340cf888e011e01a818480273c2422b82a72156096c1cf92e500263f0c02381cd1f69004e12d8013205e08642f083d6817303b408c404788b6409c16f831f008e) (ReplayFast.packedGroup 6 0xa54068404b807a032a018cb4b00c1006e00d80070062012c02784770a4a123c029800920fa4b7c72f8e69005a192c03691ef1b8a11440bd406d82f20022025c04b009f18540c7800880970024645804b1cc500ce004825b083e111c99b83c1167600cc15491e50c2201145f7862117e100c60188006809341ec00440478012011c004829b03ce096c22383c11fee444a018c00920f6011c004907b04b6111c0b9804e803707d400d402b8c96123c111401b800e006c01a800903ae061200dc31f000e006c00492df1a2e098c14d91e50d52346a00dc0b90a4a1a2461a8d050012111c6858d1520c212c412d85f106a6013c30880f709862fba00cc21b21aa087a003c00706ce001c67780191bfa11dc6f1801b1c0237cc024885d1bf5006e6fe84771be612c42e8842510e21fec03d40078012006c018800705be0c7c036806f0056217420f402b80de00ac20f818f19160a7c028402b80de087403d87f3029211dc247805304d23eac01583c11cd2397c325817b259a37148f78e6480df027c10b86150d120524149807b020e1fcc3fb8c8b1d963be432b829f01ee00d4813845f1b8a141c037810b1cda005c0f685c30bda102c33f830f219a1dac3b282bf04660444221409f82920a4c03d81070fe6085472f407b88ee4b4a036c0310036001c00c8e631af6012473c80f7006a21748138e870526117c2288106809300b485b818e8063002405c801b000e0064018829f006234142588029020603dc6188c3500a23454213886710e64a5c6858035204e117c2288ce30a0e0122028c269276d012668284b1005234542e88aa3048a16442cf87551a36102c8f28ae90fd100c668b864b0ec20a541668d048037001c00c8cf900120884713814901ee11dc63b8c791c56387c25891ff10ce21b44398ef9252e423c00d8e251c5238c401a840b0b56495c0ed4007806200646f1848f1b0237f42598cef028a11dc0108c6718d6027c0b3829306521fe43f987f5090e20b442c87fd101e37fc0cd8051076602b40748db5010a001c28e811d1f6e0e1c0b483c5264e01b43ad82e48063002403d80310186185402440c380f600c400c8221018612cc06484c305260ca414f826717062d9a064c4b308ee027c3f987f50fee21cc4078ef900a2039444a844504da397c7348b7909da0642061c019006201ec30a818f1cc502a632b829f213e44dc83a407b80620064054807b0171024e29d844b0a6901ee66a84b319f209a403d8d170776130c194829f23ca099c1898b831a362adc2cf81be80f733540ce8d048063002400c82df063e00c4264807b0456024c061829f1b4212cc0a28477013e0a4c19487f90fea121c4168859101e3a3c0cd83b3015a08fc6e7808502fe147408f838723ca0f143ad8e9a8187024c23b80c31b2612c48ff88710ff6027a061c0930966051426184770992027c1ff829306521fe43fa882d101e066c14f862716ce4aa45c4409f87760b22049cd9d04da398a03dce2b1c4e362c23b81451c3e435c99f886710da0a144398ef9252e49147128e290922389c86b886d1df2491471484b318f203c400d8dbd1c6205fc28e840b23ca16ac0c48253013d006e713801b282900c600c8031017101461dd83648063335467c8d150d1234142e890d710ce21cc94b8d0b033a345c66a8d0521ae21b477c881110de20b408184b3077649146898491053e195c012814706520ecc17580ad19c6116c042800b02fe3edc100811f047e0e441c7831323ca1e740e782ba8033014400c83671be61854292818f0061006600480510032149401882df063e056430a868918b209a407b844517c21d3c0c784bf191601cc0e5849d0a7a151412c40518a4a00c40288e011be601ec0ea83c108f604ac3568e0680a30064004852500620b7c18f805102b21a2407b8cab00c2024c064868901b600d40ac80f7195603f459180c3002e019465987f121c103f6032847b02b203dc6558cb30396151c07e40db82b203dc65580610e9e111c24e84db212a290c061853d05cd032623d815901ee32ac2d48b8f00e606cc7c28ae1060e32cc1498b30812708741e086ad1cd901867a292cf019101460ac8525006231e470f80f700e60f0465580651c61006600c81d5001215d200cc0510c2a149401880190093063c6c94019844a0b7c18f80510a4a00c400c8049049a37ca024c2690d1201849a68edd245e024c024812c81270a7c0f940618c2a1a24222818f00c2145c0a7884d1cda01942d480da80c3111472f829308f61a246e28bfb21ce04ac14f910701fa399415f8e6d0c6e3ccc2d48b308033089416f831f00a2149401880191c0637cc25a936b1d79006600c8035088a0184024814304d21114027802104960ca455a81cd0125006600c8e7f01f2397a00cc02d020a16a400c4105805a1a2408280db00330f047348e6508f2119400c409387822eac6e28e69012611e48a08018820b0ca40a1802d004209a4247805307823714734808908f21aa400c8e6d0fe61fd42058f7523ca14fc3fe88732632203c1588271067649fc8f581051741089602885250062088630a818f1c3d086623c8018842b21cc94b405180a2046202cc3c11be5014602c82150a4a00c402882211c024dac10c42218a2e053c2578293044a053c28b884d04421ab46d34221829e0a4c11040518a4a)))) (q (q (ReplayFast.packedGroup 6 0x2c875807d0071010e7f08abf018100e60038e4f0016010c01c80070a4a015c034820901be1a240c140398086001c01c8e491b1e01162d0808c8087002c78a8043000e050472440438016010c01c84710c96001c63f848f190239242d084b100f637048fb851d03260634022804f1c2d0116048815101ba41241e6937306be3cd40f2832c808700e4238864b000e003424780691e2a02bc02181b51c923704258807a80873c5401c84710c96001c24780530832392c72484b1234100e600380e08017001c0068100800f002c03c80068037063c7344013878239a2003c0390026002c02b8069000e006c0068c6d04b6010c15481e711aa4ddc047806c808700346f9800b00ae01a400382a90c2a1a246fd84471a1a17c494b8b3f10ea21a43128b3c8037002c034800d0036002c02b8069000e004c154800d1be6360412d802308e612d47f290e50646219c436887310224a5c6fd88d5010a050c0564039801601a4006801b831e37ca009c00b00d2003402c400b8016006c0218013008a168429282a7001a468c85581210f7605e40a88dd1047a1d8401c406f8b421d845a293e90b9a3682022c2df063e0034636803f02f1004e021800b003601a400982df063e1124650803f21560484784846d0892096c6ce805501da0c3455240438016010c96f800b00860aa403480b9001a33bc00d84b1186a0b7c18f87bb19c6043c0068cef00d202e40a08d150b4214943448d0b088e343494b85f1008a06a443a8bef1fa202fc04983b71759010e03480b9001a33bc2d0801b1a2e002c0a087611ade4fa2016cd15001f034417d400b8016006c006800f010e010c25880a90962468c42e8141005a013c061402d8282468c24780531c5a3894325802d00de0e0c6de40a988de378c8d18e030c961d8404f4087801e006c02180870b4212c48d180b301b602a46d140b3a34616846c58e2d011b1d845a24043801e002c00d80690026082464d8c9f1c4e468c42e8e891cf211c40a5400f8016006c03480070172050467c85a10962032c06d8d17013600a42378c2f186630d416f831f0832014c21387bb236a12ec433886d10e2338c68985050a061ff44398ef901664c5c0498d0b0ebe00b42ae8b7909a217d42f986c5011a003c0ef81ad21f23cd41588361008649fa06dd1c301a321b477c862a819733e403480b909621494003800d19aa130c076813b0193059c1948a1d25362ada054c13b01da11bc25883291549010e0b7884e8017006c006800b2346010c78a817703b216840a080a901871eec1c18dd081534f6c3b093e88087002c02180872346030c3538da3040638b2043d1a3001a36046f1819d1c05010e03480130412367474382031c4d002e3448069000e02e467c80430206345401484b1084e219c43992971a1600d40058cd50f76338c0d685ed0b4229c468b829f006a06b40f58cf9005212c468a842710da3be42e885a1186a0b7c18f8141211e4fa46898755262e19fc0fb80fb0b85002e68580290962109c436881110ce17442d08c2f186646dc076813b044e2d3c3db80031a26114c28285030996002c043832b0922134c22188850bde0c64453403f84b6078200dc2df063e006c01f8d0519160a9c12d938b025d01ee094816b18564e02022c5f115ad006e00d803f001a123c0298d051be6468c734864b028201ec42e8e5f005a01bc1c18dc4807f05e400d800d1a0a364c6f98e1f234616840738e68803701a41048e62801b002400d81a500d200fc02b8007001a00ae96f80488037006c006802b007e06940348057000e01142c9850100ae14941dd80a900460ff2054cf31057e0b7c18f82a91916096c96f80cf041d011679882bf057a0b7c18f82a91946096c96f913f041d00fe004802b0a4a003400d81a500d200fc25891a3000e344c154859304b64b7c8f2813f008a16bc6038049098500fe00691a31a0900ae0d280690026015c003800d0036002480982a904b6479401f400d801a01a40d2802b00ae004c00d8009015242ac1cf92e502424ccc0648e911ba2368c2c98116819311bc24780530c961d840be40a9801200ac03481a500ae004c00684b10036014c0548e911c5a14042c980292102048455140a988de12c420c864b0ec2027c714859310a1027e2e991c3052a22ea006c069034a00ac02b80130036123c0048e651cd2192c23a800d1c3e42ac1cf92e5024237146c9924524fa30aa006c00900d2069402b80130ec211d4325801b1cca014c00693291b2500362c985010966051c012832910a200340b1402b83ea00ac3f18419034a01a400d8053013e344c0098d170b2612c4325876110a1027e1e0800880570c7c71d81a500d239a43258d050036399400380530056398c2c9850108f20a640e184871126364c96681d71cbd00ae0d28069000e341400d8e650056322c11d81cb03ae37142c882291cbd00ae734829908f2364c89d86a91b8a0654736401b80d2069400d802b00830104004402b813e01a40d2801b00124ca40d28069003600248d1805700264cbc41d80a90962013c6c5802b1b79030e6d08e2b033a3a5a054cdd11832368a04fc069034a006c02b8013091e014c00491a31cd2192c04f885d265e397c6e2802d026a01ba04fc1a500d2006c004807ba346142c734406f88ea05ea036d059015101860a38362809f) (q (ReplayFast.packedGroup 6 0x31147258c1910fa370200bcded26c6005a00dc00b051a01fc6c0802f20d6121c3f98dff1d96061c8e2400b801632040db8e17052601d200bc8dd02d238ec3958023096237048da90871c95002e005800f80fe37ca005c28d26c603fa003c517005e3efc0a981ad2352062c0f58356800b001c002800f0016005c6d2800923463464735802b1c5e006c745801f8962052414982108037002407b8caf00e6056465580651d41005e00280071cd6003c00580092346346404d8069002e09b471740179cd600248d18d1925be011a007c005000e39ac00780090015003e00280071d3a005c0059329001e005c0058005000e3a2c6d2819d017a38bc0208e92801f003c00bc0050016001c74e8e6b034e3462002c03d0009004e02a804e80231adc0004005800a0044005880300110046008800b0012001484982c3053a4b44760811480230014005814d21020022007cf21001500160058009001e002c03482df063e00141e08c8b0586004410e826920e63ebc7d5401180d2002c00283c11cd2487470f82c3191603dc16f831f0c2a00442e785e70902004c2239061173a4bbc522806b1621004e01082970cba03dc01a8d031f5600b411f801703be07fc00f882d02421fe495240118c2a03dc0ac8cab058a39b2002c00b00d2001410e801b01f2364c90e8e1f052e0b0c7ba90731cda0fcc3ac821902860272002c00b00d20f040098d93102a487470f85cf0586197414b86d30432050c19481df0ff20a0c4168859070e00141e2823f0eb241b4736400f801630d46188d1700120044688800f19aa00c468a82691f563ebc33840319a2e1204688800f19aa002c0048d05186230d430a82fb0092219c67c88730052197416180311a16111c19c855d20c2344c2f78497048500c632e800908e200d46818fab047e00b40ef829501b100b61618fbd035a00743a881c70425003e0058d05001e067467c40118016002468b8c31186a341401680f700e605640e58d1319561d3c54c8d1b03a613740188d1510ba09a46858fab1ef24fd40088f3501ea33e2018c0f70136002416f81a50c2a173439280490062179c52e8bdf182a020c1b680cd100e205c077402d801600246828d1708e23354872886710e600b468a88e71a1642f42ae94171a2500b66828d1719aa002c004800f19f20a5416185cd08e200ec11f906d0059003e90e80088017001c0058e050cba014c00580451bfa00f47018df3096201646f6800f1bc6470c43388730d6e381c025815b0bde17fc2ae8dfa801f1974007903b0542002c02c8ded008a37f4029803d1c06098c7e48fa30e1a2c0417c876105fa2c8202cc00b008a37f42588053007a380c90e93f91bc637ec8e193f510ce37fc4398497026d014e005803d1c06380402986b51bd9014e005800f008a37f46f984b1243a378c14e803d1c06017c090804e808b002c0038e05008a11f417a803d00a6002c6f980450016380c6ff8e0108e2239c6fd8c39014d014e022847d001600f46f98e031bfe11c40298dfb18724fd46c0815d1bc5014e6f9803d1c06496c0ea847102ca378c0e080a6808b001c005800f1c09005628b82c6801f002c034803d1be633bc1e083668017002c0078045234601f400a400f801e011601e800b80fa002a021c517012246a402140398ec2050425880b6804f031c8cc92bc801b169c3d88d588017002c0068015800e3942006c015001a11f417a800b1c7600540068f150016393c2388e4b1b1e03b461c84b521ca391443688e7111a39340fc8000802b002c03c8cfe8017002c92d800c8017002c007c079000e3462005c00d24b601e40138d1700160c7c0078497002a239c6858c3503c63bfc67c85ef0bb9005668a8d17036200b2007c0790016345c0078d0b11ce0052007cd1327ea003a00ac0791a2e345400a802d8d66346a00ac0791a2a009c61a831f001a01a4016851702a602447df917100ee00548d48a830342151425f84bd0a9a4c1404a87330fbe030479b81e9066900b600580791a2612342cd800d004e02ac671850d114a342c249802d114203ac8b7402d9a2e21a477a85c119f1005628b815301223efc03b91a9150612fc25e93051e6a1ccc7b880c101aa111c00a8762804f002c03c8cd501da009c25a808b001f487467c400b801a496c005400d801e392403c800d001e33fc72784b10b4205043b0804f27d2385c2e485cd214e3932007c00d00f2001c0078e8b1a2200b403483831b9605ac401921d1d123a1c2e684710706389c2f38295053a424ca148b0903be0fa41c981991dd63c2c1919272805b3a246ce80ed00aa11c409c8aa5243a0c12007c00d063e001c016800f1d3a12c40038039070632bc82a804f007e38ba01cc007008a3692007c00f018612c42d0862b112e21ac17d81410ec21eec9f488031b9e08d49ed400f801e368c86b886d1022018490e8e2c801f16842588803001e368409d806e805b01e40038d19001a12c42d080790902345c01c8d13069a342c473802c80731eec1818ce2801b38ec7318e690b42001c034800b001a39ac7328171007202bc6e28abd05c6224c14e94291d96317201cc5b10b42364c26180ed0966292c1378b14801b16840038e6b100648747338e1f0bce173c14a829d036216dc5c6400b80f23412003c00b21d6003401c80a3001a00e40038dec8073) (ReplayFast.packedGroup 6 0x724007d1090035002e0068037001200040078cef002e0fd40058cd50272341407684b50059003e00b828d001e008c005800d006e00249b5847300b61fd443580330082435c00b800b001a00dc00480288067003400791090cae00cc00b828d0046002c01b800926d611cc02d87f31d961fe442c847b051a003401b800926d600bc03f8d81065200d43aa876f07f60f1a01aca770ab6005403884ff034500ce006800f2212005c146800b006e00249b58001005e082c03f8c691b02378c32b81e720723cc4151801d07ce2a4405084b905d21b540208a7705cd003e00680370012003c00b400b802e000400680370012006c002800d006e00c400691090016005c0008037001207240198cef1b6a21540094033801a442401b80090002005c017800b03922c8c0158d19032e29dc3b786b11a3500ae03f8016804f002400d400b800a00340178301164606b404891990016145c8d480272212322c8b140278a2e09cc8a981e70669005e000800d006e32040ea8e3b19fe442423980171b1e06dc70b803b0fe63b2c0198e4b0056013c23d80350c9a054c0134035801a00dc0ea800119fe005c6c78e3b08e6320488481b71c2e00ec3f98ecb0066392c01588810ff220b4149831f1b8214340b6803501f603cc16992e921d2391201ac00d005e00740ef80371c2e000467f8e3b004603141918fcd03f500ae042809122d2370200bc005001a00dc71d91090056001400680370062003401b8e4b1c76442432b800119fe11cc0ea847b006a370400a8495002d00d600680371c764ef40ea4033800a003401b8e3b221200ae0e480308003003400090eb2211000600f800d006e00246f98e6b004a3c548dc8d931b8a43ac1028e65091600cc0004025800a0092014c07f1b010096022800c803f428c00640118052385a006c01f00120d9c002801f001200446b1800d004a34dc0028d451a7e353478a8d3101da0552012c0050022358c78a8005003e002469f800d024e351469880ed004a0ca404480a5102221b4002800d1a8a34c48758d6924a63552006c0050022358c78a8005003e00446b180350306001401a8d551a6200446b1801f001234fc01e88e71ad23574238802b110e31146b68d37001a359201ac0050022081c6b14011800a00446a280050a4a002c01e8d69003e35341458009007234fa008c0050a4a002c01e8d69003e35346278c4b0d6e004435a8d6d02121e446b38fa5030100ae002801f0d6e353200fc0050056330c6aa818f000a355401a8d450056330c00f84730b7a21c43fd803b827a0b2201ac005006a35a401e801f189e312c154803b0016357c0e2803f0f5207c46b684831a6205cc1fc80ed147d00ee00280351ad200f4876800a806b00140158cc301023552015c005005635148d18d69052a007c01a8d311e2a358c01cc0391aa900d6002802b1a8a468c6b4803524b6358a01ac00500b100ae0028c4f189600ac01f8d30805700142248d63234635a43b090ab04b6007c0d2809b0076058200fc0051a7e00ac6a2801f19863c841cf92e50069007e00280510056351412d8d3f1aaa01241e080cf003d01460028615031e3552015c0051a7e01440028d6d00a635a400291a31986012c6aa8065000a11cc62780731a622f043fa886b0055014e02980051ac6355407c819d19864ca46984053800a3c8402a4051800a34fc0298f211986014402b4053800a014c6988d63009635a402cc19d1aa9015602a8cc280a7001462780531ac601642d5800b1aca00f46b48005067e355202cc005189e014c07b840b03ba055c661804b00af35a402ac0f91aa9014e2d681ca80a30714025404180823a2a027c0050015012e002803d0015011e0028045805e3f4c00540418082392400280371ac5010600282df0d1200c201dc79b1f463f24086870d2122067c58081aa80671674306402b88e616f40c7401f85522bf489a401380120a3403f8df31bfe381420c84730046122c02d87f30fea4cd44358649002601947034013a1ba172459e400b803e00c40058d6b1ac63554258802b1a62051c8d18d690ec2004c6a290d7183221b469b8ef9073e024c2d08d3e80573554258846f1896468c6b4864b0ec2027c0588d44803f002c00f8d31198600ac0198d3f01da358c6aa84c3096200c46b18cc31a6205140b38a1d02e6358c6618d31028a03246a240338016358c26180311aaa03e46b48d310962312c627826d1a8a34ac0878032803f002c6618d5500620f04015800b1aaa00c46b18cc31896313c00f8091053e40e40f38f31071e02549bb833c803f007c6a2402b8016330c01580359aaa358c69b8c191a6100ae0058d371aaa00c46b180351a7e03e40158d68806b04cc2838023097500ae0058d631a6e04cc6aa80311896313c14f802b00a2351421b8d66806300c40058d4d1ad643ac3558d6880630464005c0370012002c01890eb00ba398a018cdfd1c9201fc688400b8012002a00dc01b1be500a603f8cf8803701fc6824017988a3912005c00b00ba38ec005805d002d002e00582370016006c01490eb07ea05040b38cd5096603b4261802d943a0cc45634029a1d6002c682800b003630d40a081b719f200a48ea84bb1a26141c05a8ce28037002c8758cee8017002c0ba4017a88639a2005c47700ae002c0b3801b1bda363c00b8e451c76))) (q (ReplayFast.packedGroup 5 0x4c1fa93b5000212b4006802f006e06940058d19026240e496f8f31054612541f38d152686342c05d85f116ed005600993b5000212b40d28005002a30d409e8066802b06dc0064013801a00dc6408013036e0034009802f0002079c151801d278e0062009c00d034a003a008c00d006e004400681a521d6003e8848004800700940d2800d000200dc0018f15237248e423e85490a9e018c06b820503de0004628800d034a003c07181bb0372004c00a8329146e4b04069916a802b166c6cf401381c606bc0dd81fd161d003e0178099022609d400e4003801a00bc01b8001034a004c00184bf097a0014180910908f6003c1fa8017186a44841b88d130036048442a8517035a00547df8495231e342c2678043209a2dca00dc00d034a00040029109006e11ec25e84bf005e0c0461a912106e2344c2cd801b092a0b1c00a85410a7a338c564816d009a08bc535401b801a06940008005221211ec25e84bf005e0c0461a912106e2344c04d8d0b003615ac223800719c5006e68592cb1a26133c2b5802d15a1005e0d2800500fe003e0068037002600042568cff001704f41084003801a00dc00981a5000633fc6c7801f10221fdc09284730015000e0f7800d006e005c15781c90002314400984ad07ea003c09c832901da000c409880d101e21647658827077a0e1c03f8d130b3646b40de8ce302d2145c46e811b2596342c2a483d2802f07bc0008c51001a00dc009801b027a00840118017041a1fd4407807f003f0004256800d006e007c6c74023827a07bc62881c900fe363c72583290b362a342a48b68803f03b41d74017834a368c00b8e4e8037004c0d28cd519fe005e194812307ea0cc45b1401385260a1c67f400f80fe3352002c01f009e002c70f80051a0a0a8400292d91a0900160028df3006e01fc71d400b800a002c01b8e3a8017002c6c9801b001e3c54731400f8a4a011c002400b9be6000425680ed065204e414383f5000a000c409880d10b23b2c1e3807f1a0a002c3b08e63237237148d682051cc9002e8758e68800b00146aa4001801a00dc005803d221238ec00080268017001400680370062002c0908001001a00dc004802f001e026c0af85170026005c682910903920b9c68984951a1600a467c832901da166c25a84cf09f2000a00bc02b0027000400680370012002c0078121002e37cc04b8cee801f002c09080170002003401b80090046003c0198cef1b02054c6da800d006e004a019c001002e002c011807f1a32344c01680330d5e3452019c00d0ad64e3c685402d99aa054c671402983ce0d12007c00d006e00240074023802e000400680370012) (q (ReplayFast.packedGroup 3 0x60018001000e00246fd4001801a0004004828d19dd0006007800d001200046778005095a005410881d110a9003678a8024800f00240018005000212b4009803d1c0a00446368c69009e11ec78a83d119de0034146821123fe37fc43384cf10e64494700800710a900361b8800c800f001c006400b8016075200ac00b02e9004e884800c8023002c6f6400f892a0032004c009001700dc0064003800606940068025001e004400981a500160012009c015007a004c1fa93b5001a0c540178037034a0a1414681e7026240e496f8f3119aa30d468c801d092a0f9c68a8d0d0272342c05d80a10be2057c565400b807a) (ReplayFast.packedGroup 1 0x5800921d600140018000800b00240064001800e0a340029401000100360018cee80033604000800b80260024002400180960004003c0030015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36678 : (runProg 6 (evenMask 217) (s36678,get4 s36678 0) p36678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h30 h36 h40 h44 h56 h66 h68 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,Z4664,Z907,Z907⟩,⟨Z1641,Z5789,Z1641,Z1641⟩,⟨Z2627,(R (R Z7464 u40 40) u104 104),Z2627,Z2627⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u40 40),Z3666,(R (R u8 (R Z378 u4 4) 8) u40 40),(R (R u8 (R Z378 u4 4) 8) u40 40)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5082,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6464 u40 40) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2802 u120 120),(R (R Z7774 u40 40) u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,⟨Z1228,Z5185,Z1228,Z1228⟩,⟨(R u37 Z2278 37),Z6976,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z755,Z4368,Z755,Z755⟩,⟨(R u91 Z1428 91),(R Z5470 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2426,(R (R Z7194 u40 40) u104 104),Z2426,Z2426⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3447,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z935 u66 66),Z4915,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5860,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,(R Z7525 u98 98),Z2656,Z2656⟩⟩,⟨⟨Z475,Z3752,Z475,Z475⟩,⟨(R u85 Z1127 85),(R Z5105 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2096 121),(R (R Z6608 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2856 u120 120),(R (R Z7817 u40 40) u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5325,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z7030,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z775,Z4436,Z775,Z775⟩,⟨(R u30 Z1507 30),Z5591,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u44 Z2448 44),(R (R Z7268 u40 40) u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3262⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3563,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1002,Z5010,Z1002,Z1002⟩,⟨Z1815,Z6102,Z1815,Z1815⟩,⟨(R Z2695 u120 120),(R Z7649 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z506 u66 66),Z3826,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u85 Z1177 85),Z5132,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6710,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u30 Z687 30),Z4220,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1377 27),(R Z5379 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2362,Z7083,Z2362,Z2362⟩,(R u121 Z3132 121)⟩,⟨⟨Z806,Z4508,Z806,Z806⟩,⟨(R u30 Z1523 30),Z5673,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u121 Z2519 121),(R (R Z7335 u40 40) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3616,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1030,Z5058,Z1030,Z1030⟩,⟨(R u101 Z1895 101),Z6224,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7737 u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3864,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1202,Z5158,Z1202,Z1202⟩,⟨(R Z2221 u108 108),Z6923,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z720 u94 94),Z4292,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1394,Z5431,Z1394,Z1394⟩,⟨Z2388,Z7142,Z2388,Z2388⟩,(R u30 Z3178 30)⟩,⟨⟨(R u1 Z833 1),(R Z4584 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1584 91),Z5745,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,(R Z7401 u98 98),Z2582,Z2582⟩,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3395,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,Z4684,Z913,Z913⟩,⟨Z1651,Z5800,Z1651,Z1651⟩,⟨Z2639,Z7474,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z411 1),Z3726,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1107,Z5087,Z1107,Z1107⟩,⟨(R u37 Z1971 37),(R (R (R Z6539 u40 40) u98 98) u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2806,(R (R Z7805 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z642,Z4096,Z642,Z642⟩,⟨(R Z1248 u72 72),Z5216,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2287 37),(R Z6998 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z760,(R Z4384 u36 36),Z760,Z760⟩,⟨(R u30 Z1450 30),Z5478,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2431,(R Z7205 u98 98),Z2431,Z2431⟩,Z3236⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z4953,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u36 36),Z6038,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u56 Z2665 56),(R (R Z7541 u40 40) u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z482,Z3757,Z482,Z482⟩,⟨Z1134,Z5109,Z1134,Z1134⟩,⟨(R u121 Z2109 121),(R (R Z6618 u40 40) u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u56 Z2861 56)⟩,⟨⟨Z675,Z4164,Z675,Z675⟩,⟨(R u30 Z1324 30),Z5354,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2341,Z7034,Z2341,Z2341⟩,Z3089⟩,⟨⟨(R u8 Z779 8),Z4452,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1511 30),Z5606,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2465,Z7279,Z2465,Z2465⟩,(R u56 Z3266 56)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3574,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R Z1014 u4 4),Z5021,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1873 37),(R (R Z6137 u40 40) u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2700,(R (R Z7661 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z511 u66 66),Z3832,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1182,Z5141,Z1182,Z1182⟩,⟨(R (R Z2169 u98 98) u108 108),Z6900,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u30 Z691 30),Z4236,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1381 91),Z5388,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2368,Z7091,Z2368,Z2368⟩,(R u121 Z3142 121)⟩,⟨⟨Z813,Z4524,Z813,Z813⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨Z2541,(R (R Z7362 u40 40) u104 104),Z2541,Z2541⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨Z300,Z3633,Z300,Z300⟩,⟨(R u68 Z1034 68),Z5065,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1901 101),(R (R Z6318 u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2764 56),(R (R (R Z7745 u40 40) u98 98) u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u44 Z569 44),Z3875,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u56 Z1208 56),Z5164,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2227 44),Z6928,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z724,Z4312,Z724,Z724⟩,⟨(R u27 Z1398 27),Z5436,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,(R (R Z7149 u40 40) u104 104),Z2401,Z2401⟩,Z3192⟩,⟨⟨(R u65 Z866 65),Z4600,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),(R Z5753 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),(R Z7424 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z4704,Z920,Z920⟩,⟨(R Z1655 u94 94),Z5820,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2645,Z7483,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z437 65),Z3739,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1111,Z5093,Z1111,Z1111⟩,⟨(R u101 Z1995 101),(R Z6556 u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2815 56),(R (R Z7809 u40 40) u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5271 u36 36),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z2304 101),(R (R Z7010 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2998⟩,⟨⟨Z765,Z4400,Z765,Z765⟩,⟨(R u85 Z1493 85),Z5492,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2435,Z7232,Z2435,Z2435⟩,Z3245⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3509,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z971 91),Z4963,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1782,(R (R Z6070 u40 40) u104 104),Z1782,Z1782⟩,⟨Z2681,(R (R Z7545 u40 40) u104 104),Z2681,Z2681⟩⟩,⟨⟨Z486,Z3780,Z486,Z486⟩,⟨Z1148,Z5114,Z1148,Z1148⟩,⟨(R u44 Z2128 44),(R (R Z6626 u40 40) u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u56 Z2868 56)⟩,⟨⟨(R u30 Z679 30),Z4184,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1353,Z5360,Z1353,Z1353⟩,⟨Z2350,(R (R Z7045 u40 40) u104 104),Z2350,Z2350⟩,(R Z3101 u108 108)⟩,⟨⟨(R u8 Z788 8),Z4472,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1515 30),Z5619,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7293,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3271⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3589,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1019,Z5029,Z1019,Z1019⟩,⟨(R u37 Z1881 37),Z6148,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2729 101),(R (R Z7665 u40 40) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3840,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1187 85),(R Z5149 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2179 44),(R Z6907 u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2935 121)⟩,⟨⟨Z702,Z4256,Z702,Z702⟩,⟨(R u91 Z1385 91),Z5400,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2375,Z7113,Z2375,Z2375⟩,(R u121 Z3150 121)⟩,⟨⟨Z822,Z4544,Z822,Z822⟩,⟨(R u27 Z1560 27),Z5723,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2557,(R (R Z7374 u40 40) u104 104),Z2557,Z2557⟩,Z3296⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3641,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z5071,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1911 37),Z6332,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2778,(R Z7762 u98 98),Z2778,Z2778⟩⟩,⟨⟨Z592,Z3883,Z592,Z592⟩,⟨Z1212,Z5175,Z1212,Z1212⟩,⟨(R u44 Z2235 44),Z6940,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z733,Z4328,Z733,Z733⟩,⟨(R u27 Z1403 27),Z5452,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2413,Z7162,Z2413,Z2413⟩,Z3201⟩,⟨⟨Z892,Z4620,Z892,Z892⟩,⟨(R u91 Z1598 91),(R Z5758 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z7429,Z2600,Z2600⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3441,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z930 u66 66),Z4732,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5845,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2649,Z7506,Z2649,Z2649⟩⟩,⟨⟨Z455,Z3746,Z455,Z455⟩,⟨(R u30 Z1115 30),Z5099,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u101 Z1999 101),(R (R Z6572 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2850,(R (R Z7813 u40 40) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z666 u69 69),Z4132,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5296,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z7014 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z771,Z4420,Z771,Z771⟩,⟨(R u30 Z1503 30),Z5540,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u44 Z2441 44),(R Z7253 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z980 91),Z4984,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1797,Z6084,Z1797,Z1797⟩,⟨Z2688,Z7563,Z2688,Z2688⟩⟩,⟨⟨Z497,Z3809,Z497,Z497⟩,⟨(R Z1172 u21 21),Z5126,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2135,Z6680,Z2135,Z2135⟩,(R u56 Z2877 56)⟩,⟨⟨(R u30 Z683 30),Z4200,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1357,Z5370,Z1357,Z1357⟩,⟨Z2354,Z7062,Z2354,Z2354⟩,(R u57 Z3106 57)⟩,⟨⟨(R u8 Z795 8),Z4488,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u30 Z1519 30),Z5637,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u57 Z2490 57),Z7303,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3603,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1026,Z5040,Z1026,Z1026⟩,⟨(R u101 Z1890 101),Z6168,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2738 101),Z7675,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3859,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1193,(R Z5154 u36 36),Z1193,Z1193⟩,⟨Z2214,Z6913,Z2214,Z2214⟩,(R u121 Z2939 121)⟩,⟨⟨Z710,Z4272,Z710,Z710⟩,⟨(R u91 Z1390 91),Z5409,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2379,(R Z7134 u98 98),Z2379,Z2379⟩,(R u30 Z3173 30)⟩,⟨⟨(R Z827 u72 72),(R Z4564 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1570 27),Z5735,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2571,Z7384,Z2571,Z2571⟩,Z3303⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3647,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u85 Z1083 85),Z5077,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1915 37),(R (R Z6372 u40 40) u104 104),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2798,(R (R Z7770 u40 40) u104 104),Z2798,Z2798⟩⟩,⟨⟨Z603,Z4056,Z603,Z603⟩,⟨(R u8 Z1218 8),Z5180,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6951 u40 40) u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z751,Z4348,Z751,Z751⟩,⟨(R u91 Z1424 91),Z5462,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,(R (R Z7180 u40 40) u104 104),Z2418,Z2418⟩,(R Z3208 u94 94)⟩,⟨⟨Z901,Z4644,Z901,Z901⟩,⟨(R u30 Z1622 30),(R Z5771 u36 36),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2618,(R Z7450 u98 98),Z2618,Z2618⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z4668,Z908,Z908⟩,⟨Z1642,Z5793,Z1642,Z1642⟩,⟨Z2630,(R (R Z7465 u40 40) u104 104),Z2630,Z2630⟩⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u40 40),Z3670,(R (R u8 (R Z379 u4 4) 8) u40 40),(R (R u8 (R Z379 u4 4) 8) u40 40)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5083,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1958,Z6488,Z1958,Z1958⟩,⟨(R Z2803 u120 120),(R (R Z7775 u40 40) u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z621,(R Z4084 u36 36),Z621,Z621⟩,⟨Z1229,Z5190,Z1229,Z1229⟩,⟨(R u37 Z2281 37),Z6979,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z757,Z4372,Z757,Z757⟩,⟨(R u91 Z1429 91),(R Z5472 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z7196,Z2427,Z2427⟩,Z3232⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3449,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z4930,Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5861,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2658 56),(R Z7528 u98 98),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z478,Z3753,Z478,Z478⟩,⟨(R u85 Z1128 85),Z5106,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2100 121),(R (R Z6612 u40 40) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2857 u120 120),Z7836,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z672,(R Z4152 u36 36),Z672,Z672⟩,⟨Z1307,Z5333,Z1307,Z1307⟩,⟨Z2325,Z7031,Z2325,Z2325⟩,Z3052⟩,⟨⟨Z776,Z4440,Z776,Z776⟩,⟨(R u30 Z1508 30),Z5596,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2451,(R (R Z7269 u40 40) u104 104),Z2451,Z2451⟩,Z3263⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3564,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1011,(R Z5013 u36 36),Z1011,Z1011⟩,⟨Z1817,Z6104,Z1817,Z1817⟩,⟨(R Z2696 u120 120),(R Z7650 u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z507 u66 66),Z3828,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u85 Z1178 85),Z5135,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6893 u40 40) u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u30 Z688 30),Z4224,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1378 91),Z5382,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2365,(R Z7085 u98 98),Z2365,Z2365⟩,(R u121 Z3136 121)⟩,⟨⟨Z807,Z4512,Z807,Z807⟩,⟨(R u30 Z1524 30),Z5678,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u121 Z2523 121),Z7337,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3619,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1031 68),Z5059,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1896 101),Z6280,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,(R (R (R Z7742 u40 40) u98 98) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,⟨Z1203,Z5159,Z1203,Z1203⟩,⟨Z2222,(R (R Z6924 u40 40) u104 104),Z2222,Z2222⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z721 u94 94),Z4296,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1395 27),Z5432,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,(R (R Z7146 u40 40) u104 104),Z2389,Z2389⟩,Z3179⟩,⟨⟨(R u1 Z840 1),(R Z4588 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1585 91),Z5750,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,(R (R Z7403 u40 40) u104 104),Z2585,Z2585⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3410,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,Z4688,Z914,Z914⟩,⟨Z1652,Z5805,Z1652,Z1652⟩,⟨Z2641,Z7475,Z2641,Z2641⟩⟩,⟨⟨(R u1 Z415 1),Z3727,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1108,Z5088,Z1108,Z1108⟩,⟨(R u37 Z1972 37),(R (R (R Z6540 u40 40) u98 98) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2807 56),(R (R Z7806 u40 40) u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z643,Z4100,Z643,Z643⟩,⟨(R Z1249 u120 120),Z5236,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2290 37),(R (R Z7001 u40 40) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z761,Z4388,Z761,Z761⟩,⟨(R u30 Z1457 30),Z5479,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2432,(R (R Z7207 u40 40) u104 104),Z2432,Z2432⟩,Z3239⟩⟩,⟨⟨⟨Z88,Z3491,Z88,Z88⟩,⟨(R u91 Z964 91),Z4957,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1736 u36 36),Z6040,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2675,(R (R Z7542 u40 40) u104 104),Z2675,Z2675⟩⟩,⟨⟨Z483,Z3763,Z483,Z483⟩,⟨Z1137,Z5110,Z1137,Z1137⟩,⟨Z2112,(R (R Z6620 u40 40) u104 104),Z2112,Z2112⟩,(R u56 Z2863 56)⟩,⟨⟨Z676,Z4168,Z676,Z676⟩,⟨Z1327,Z5356,Z1327,Z1327⟩,⟨Z2342,Z7037,Z2342,Z2342⟩,Z3096⟩,⟨⟨(R u8 Z782 8),Z4460,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1512 30),(R Z5610 u36 36),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2471,Z7280,Z2471,Z2471⟩,Z3267⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3575,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R Z1015 u4 4),Z5022,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1875 37),(R (R Z6138 u40 40) u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u37 Z2703 37),(R (R Z7662 u40 40) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3835,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1183,Z5143,Z1183,Z1183⟩,⟨Z2170,Z6901,Z2170,Z2170⟩,(R u121 Z2932 121)⟩,⟨⟨Z698,Z4244,Z698,Z698⟩,⟨(R u91 Z1382 91),Z5390,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2371,Z7092,Z2371,Z2371⟩,(R u121 Z3143 121)⟩,⟨⟨Z815,Z4528,Z815,Z815⟩,⟨(R u27 Z1554 27),Z5700,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2548,(R (R Z7371 u40 40) u104 104),Z2548,Z2548⟩,Z3291⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3635,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u68 Z1035 68),Z5066,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6319 u40 40) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2766 56),(R (R (R Z7746 u40 40) u98 98) u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z577,Z3880,Z577,Z577⟩,⟨(R u8 Z1209 8),Z5165,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2229 44),(R Z6936 u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z726,Z4316,Z726,Z726⟩,⟨(R u27 Z1399 27),Z5437,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2404,(R (R Z7150 u40 40) u104 104),Z2404,Z2404⟩,Z3195⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4604,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1592 91),(R Z5754 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),Z7425,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z4708,Z922,Z922⟩,⟨(R Z1656 u94 94),Z5821,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2646,Z7486,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z441 65),Z3742,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1112 30),Z5094,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z1996 101),(R Z6558 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,(R (R Z7810 u40 40) u104 104),Z2824,Z2824⟩⟩,⟨⟨Z656,Z4120,Z656,Z656⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5272 u36 36),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u101 Z2307 101),(R (R Z7011 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z766,Z4404,Z766,Z766⟩,⟨(R Z1496 u94 94),Z5493,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u44 Z2436 44),(R (R (R Z7249 u40 40) u98 98) u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3246⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3510,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z973 91),Z4964,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1786 u36 36),(R (R Z6071 u40 40) u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2682,Z7554,Z2682,Z2682⟩⟩,⟨⟨Z488,Z3784,Z488,Z488⟩,⟨Z1158,Z5116,Z1158,Z1158⟩,⟨(R u44 Z2130 44),(R (R Z6628 u40 40) u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u56 Z2870 56)⟩,⟨⟨Z680,Z4188,Z680,Z680⟩,⟨(R Z1354 u94 94),Z5361,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2351,Z7047,Z2351,Z2351⟩,(R Z3102 u108 108)⟩,⟨⟨(R u8 Z791 8),(R Z4476 u36 36),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1516 30),Z5624,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2485 u104 104),(R Z7297 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3591,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u68 Z1021 68),Z5033,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1885 37),Z6152,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),(R (R Z7666 u40 40) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3841,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1188 85),(R Z5150 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2196,Z6908,Z2196,Z2196⟩,(R u121 Z2936 121)⟩,⟨⟨Z704,Z4260,Z704,Z704⟩,⟨(R u91 Z1387 91),Z5401,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2376,Z7116,Z2376,Z2376⟩,Z3155⟩,⟨⟨(R Z824 u72 72),Z4548,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1564 27),Z5729,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,(R (R Z7375 u40 40) u104 104),Z2560,Z2560⟩,Z3297⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3642,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1072 85),Z5072,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1912 37),Z6336,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2788,(R Z7763 u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u68 Z593 68),Z3884,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u56 Z1214 56),Z5176,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2236 44),Z6942,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2952 57)⟩,⟨⟨Z735,(R Z4332 u36 36),Z735,Z735⟩,⟨(R u91 Z1421 91),Z5456,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2414,Z7167,Z2414,Z2414⟩,Z3205⟩,⟨⟨Z894,Z4624,Z894,Z894⟩,⟨Z1606,(R Z5761 u36 36),Z1606,Z1606⟩,⟨Z2606,(R (R (R Z7445 u40 40) u98 98) u104 104),Z2606,Z2606⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3443,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z932 u66 66),Z4908,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5850,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2651,Z7509,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3747,Z459,Z459⟩,⟨(R u85 Z1122 85),Z5100,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z2000 101),(R (R Z6605 u40 40) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2853 u120 120),(R (R Z7814 u40 40) u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z4136,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5297,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),(R (R Z7015 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z772,Z4424,Z772,Z772⟩,⟨(R u30 Z1504 30),(R Z5542 u36 36),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u44 Z2442 44),(R (R Z7257 u40 40) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z982 91),Z4995,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,Z6088,Z1799,Z1799⟩,⟨Z2689,(R (R (R Z7644 u40 40) u98 98) u104 104),Z2689,Z2689⟩⟩,⟨⟨Z498,Z3813,Z498,Z498⟩,⟨Z1173,(R Z5128 u36 36),Z1173,Z1173⟩,⟨Z2137,Z6692,Z2137,Z2137⟩,(R u56 Z2881 56)⟩,⟨⟨Z684,Z4204,Z684,Z684⟩,⟨(R Z1358 u94 94),(R Z5373 u36 36),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2355,Z7067,Z2355,Z2355⟩,(R u57 Z3110 57)⟩,⟨⟨(R u8 Z797 8),Z4492,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u30 Z1520 30),Z5640,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u57 Z2493 57),Z7304,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3276⟩⟩,⟨⟨⟨Z272,Z3604,Z272,Z272⟩,⟨(R u68 Z1027 68),Z5041,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1891 101),(R (R Z6202 u40 40) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),Z7683,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3860,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1194,(R Z5155 u36 36),Z1194,Z1194⟩,⟨(R Z2217 u108 108),Z6917,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z712,Z4280,Z712,Z712⟩,⟨(R u91 Z1391 91),Z5420,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2380,(R Z7136 u98 98),Z2380,Z2380⟩,(R u30 Z3174 30)⟩,⟨⟨(R Z828 u72 72),(R Z4568 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1571 27),Z5736,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z7385,Z2574,Z2574⟩,Z3306⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3651,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5078 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1939 101),(R Z6454 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2799,(R (R Z7771 u40 40) u104 104),Z2799,Z2799⟩⟩,⟨⟨(R u68 Z605 68),Z4060,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u56 Z1219 56),Z5181,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6956,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z752,Z4352,Z752,Z752⟩,⟨(R u91 Z1425 91),(R Z5464 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2420,Z7182,Z2420,Z2420⟩,(R Z3209 u94 94)⟩,⟨⟨Z904,Z4648,Z904,Z904⟩,⟨Z1626,(R Z5774 u36 36),Z1626,Z1626⟩,⟨Z2621,(R (R Z7453 u40 40) u104 104),Z2621,Z2621⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z4672,Z909,Z909⟩,⟨Z1649,Z5796,Z1649,Z1649⟩,⟨Z2632,(R (R Z7466 u40 40) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z406,Z3718,Z406,Z406⟩,⟨Z1095,Z5085,Z1095,Z1095⟩,⟨(R u37 Z1969 37),(R (R (R Z6537 u40 40) u98 98) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2804,(R (R Z7803 u40 40) u104 104),Z2804,Z2804⟩⟩,⟨⟨Z634,Z4088,Z634,Z634⟩,⟨Z1232,Z5191,Z1232,Z1232⟩,⟨(R u37 Z2284 37),(R (R (R Z6993 u40 40) u98 98) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z758,Z4376,Z758,Z758⟩,⟨(R u91 Z1430 91),Z5474,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2429,Z7198,Z2429,Z2429⟩,Z3233⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3470,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z941 27),Z4935,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1733 u36 36),Z5872,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u56 Z2660 56),(R (R Z7531 u40 40) u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z480,Z3754,Z480,Z480⟩,⟨(R u85 Z1131 85),Z5107,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2102 121),(R (R Z6614 u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2858,Z7848,Z2858,Z2858⟩⟩,⟨⟨Z673,Z4156,Z673,Z673⟩,⟨(R u30 Z1318 30),Z5344,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2329,Z7032,Z2329,Z2329⟩,(R u44 Z3069 44)⟩,⟨⟨Z777,Z4444,Z777,Z777⟩,⟨(R u30 Z1509 30),Z5600,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u44 Z2454 44),(R (R Z7270 u40 40) u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3264⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3568,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1012 u4 4),(R Z5014 u36 36),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u68 Z1854 68),Z6114,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2698 u120 120),(R (R Z7652 u40 40) u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z509 u66 66),Z3829,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1180,Z5136,Z1180,Z1180⟩,⟨(R (R Z2167 u98 98) u108 108),Z6897,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z689,Z4228,Z689,Z689⟩,⟨(R u91 Z1379 91),Z5383,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2366,(R (R Z7087 u40 40) u104 104),Z2366,Z2366⟩,(R u121 Z3137 121)⟩,⟨⟨Z809,(R Z4516 u36 36),Z809,Z809⟩,⟨(R u30 Z1525 30),Z5691,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u121 Z2529 121),(R (R (R Z7354 u40 40) u98 98) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3620,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u68 Z1032 68),(R Z5063 u36 36),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1898 101),Z6284,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2754 56),(R (R (R Z7743 u40 40) u98 98) u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨Z1206,Z5162,Z1206,Z1206⟩,⟨(R u44 Z2224 44),Z6926,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z722 u94 94),Z4304,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u27 Z1396 27),(R Z5433 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,(R (R Z7147 u40 40) u104 104),Z2392,Z2392⟩,Z3186⟩,⟨⟨(R u65 Z859 65),Z4592,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z5751,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2588 u98 98),Z7405,(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z4692,Z916,Z916⟩,⟨(R Z1653 u94 94),Z5814,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2642,Z7476,Z2642,Z2642⟩⟩,⟨⟨Z429,Z3729,Z429,Z429⟩,⟨(R u30 Z1109 30),Z5089,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1973 37),(R Z6548 u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2811 56),(R (R Z7807 u40 40) u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z647,Z4104,Z647,Z647⟩,⟨(R (R Z1250 u72 72) u120 120),Z5247,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z2291 37),Z7004,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z763,Z4392,Z763,Z763⟩,⟨(R Z1473 u21 21),Z5488,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2433,(R Z7228 u98 98),Z2433,Z2433⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z967 91),Z4959,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1737,Z6044,Z1737,Z1737⟩,⟨Z2676,(R (R Z7543 u40 40) u104 104),Z2676,Z2676⟩⟩,⟨⟨Z484,Z3765,Z484,Z484⟩,⟨Z1140,Z5112,Z1140,Z1140⟩,⟨Z2117,(R (R Z6622 u40 40) u104 104),Z2117,Z2117⟩,(R u56 Z2864 56)⟩,⟨⟨(R u30 Z677 30),Z4172,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1331,Z5357,Z1331,Z1331⟩,⟨Z2345,Z7039,Z2345,Z2345⟩,(R Z3099 u108 108)⟩,⟨⟨(R u8 Z785 8),Z4464,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1513 30),(R Z5612 u36 36),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2477,Z7286,Z2477,Z2477⟩,(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3577,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1016,Z5026,Z1016,Z1016⟩,⟨(R u37 Z1876 37),(R (R Z6139 u40 40) u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u37 Z2714 37),(R (R Z7663 u40 40) u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3837,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1184,Z5146,Z1184,Z1184⟩,⟨(R u44 Z2172 44),Z6902,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2933 121)⟩,⟨⟨Z699,Z4248,Z699,Z699⟩,⟨(R u91 Z1383 91),Z5394,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2372,(R (R Z7110 u40 40) u104 104),Z2372,Z2372⟩,(R u121 Z3144 121)⟩,⟨⟨Z816,Z4532,Z816,Z816⟩,⟨(R u27 Z1558 27),Z5705,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2553,(R (R Z7372 u40 40) u104 104),Z2553,Z2553⟩,Z3293⟩⟩,⟨⟨⟨Z326,Z3637,Z326,Z326⟩,⟨Z1037,Z5067,Z1037,Z1037⟩,⟨Z1905,(R (R Z6320 u40 40) u104 104),Z1905,Z1905⟩,⟨(R u56 Z2768 56),(R (R (R Z7747 u40 40) u98 98) u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u44 Z578 44),Z3881,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u56 Z1210 56),Z5171,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2230 44),Z6937,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2949 57)⟩,⟨⟨Z728,Z4320,Z728,Z728⟩,⟨(R u27 Z1400 27),Z5441,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2406,(R (R Z7151 u40 40) u104 104),Z2406,Z2406⟩,Z3196⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4612,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1596 91),(R Z5755 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),(R (R Z7426 u40 40) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4724,Z924,Z924⟩,⟨Z1657,Z5825,Z1657,Z1657⟩,⟨Z2647,(R Z7502 u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z443 65),Z3743,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 Z1113 30),Z5095,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u101 Z1997 101),(R Z6564 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2845,(R (R Z7811 u40 40) u104 104),Z2845,Z2845⟩⟩,⟨⟨Z660,Z4124,Z660,Z660⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5278,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),(R (R Z7012 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z768,Z4412,Z768,Z768⟩,⟨(R u30 Z1501 30),Z5507,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2438,(R Z7251 u98 98),Z2438,Z2438⟩,Z3247⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3512,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z977 91),Z4972,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1787 u36 36),(R (R Z6072 u40 40) u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2683,Z7558,Z2683,Z2683⟩⟩,⟨⟨Z491,Z3786,Z491,Z491⟩,⟨(R Z1169 u21 21),(R Z5117 u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 Z2132 44),Z6660,(R u44 Z2132 44),(R u44 Z2132 44)⟩,(R u56 Z2872 56)⟩,⟨⟨(R u30 Z681 30),Z4192,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R Z1355 u94 94),Z5364,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2352,Z7056,Z2352,Z2352⟩,(R Z3103 u108 108)⟩,⟨⟨(R u8 Z792 8),Z4480,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u30 Z1517 30),Z5625,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7299 u40 40) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3598,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1022,Z5036,Z1022,Z1022⟩,⟨(R u37 Z1888 37),Z6156,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u101 Z2734 101),Z7673,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3854,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1189 85),(R Z5151 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2207,(R (R Z6909 u40 40) u104 104),Z2207,Z2207⟩,(R u121 Z2937 121)⟩,⟨⟨Z706,Z4264,Z706,Z706⟩,⟨(R u91 Z1388 91),Z5403,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2377,(R (R (R Z7129 u40 40) u98 98) u104 104),Z2377,Z2377⟩,Z3158⟩,⟨⟨(R Z825 u72 72),Z4552,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1565 27),Z5730,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2563,(R (R Z7376 u40 40) u104 104),Z2563,Z2563⟩,Z3300⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3644,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1073 85),Z5074,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1913 37),Z6340,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2796,(R Z7764 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u68 Z596 68),Z3886,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u56 Z1216 56),Z5177,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2239 44),Z6947,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z737,Z4336,Z737,Z737⟩,⟨(R u91 Z1422 91),Z5457,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2415,Z7170,Z2415,Z2415⟩,(R Z3206 u94 94)⟩,⟨⟨Z896,Z4628,Z896,Z896⟩,⟨(R u30 Z1620 30),(R Z5763 u36 36),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2613,(R Z7447 u98 98),Z2613,Z2613⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3445,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z933 u66 66),Z4912,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5851,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u56 Z2652 56),Z7510,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z471,Z3749,Z471,Z471⟩,⟨(R u85 Z1124 85),Z5101,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2009 u104 104),(R (R Z6606 u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2854 u120 120),(R (R Z7815 u40 40) u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z669 u69 69),Z4140,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5316,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z7022,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z773,Z4428,Z773,Z773⟩,⟨(R u30 Z1505 30),(R Z5545 u36 36),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2445,(R (R Z7266 u40 40) u104 104),Z2445,Z2445⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,Z5005,Z985,Z985⟩,⟨Z1813,Z6092,Z1813,Z1813⟩,⟨Z2693,(R Z7646 u98 98),Z2693,Z2693⟩⟩,⟨⟨Z501,Z3816,Z501,Z501⟩,⟨(R u85 Z1175 85),Z5129,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2150,Z6696,Z2150,Z2150⟩,(R u56 (R Z2884 u40 40) 56)⟩,⟨⟨(R u30 Z685 30),Z4212,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1364 27),(R Z5376 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2356,Z7068,Z2356,Z2356⟩,(R u57 Z3112 57)⟩,⟨⟨Z800,Z4496,Z800,Z800⟩,⟨(R u30 Z1521 30),Z5656,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2511,(R (R Z7312 u40 40) u104 104),Z2511,Z2511⟩,Z3277⟩⟩,⟨⟨⟨Z293,Z3613,Z293,Z293⟩,⟨Z1028,Z5044,Z1028,Z1028⟩,⟨(R u101 Z1892 101),(R (R Z6204 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7685,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3861,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1199,(R Z5156 u36 36),Z1199,Z1199⟩,⟨(R Z2219 u108 108),Z6920,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z715,Z4284,Z715,Z715⟩,⟨(R u91 Z1392 91),(R Z5421 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2381,(R (R Z7137 u40 40) u104 104),Z2381,Z2381⟩,(R u30 Z3176 30)⟩,⟨⟨(R Z829 u72 72),(R Z4572 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1572 27),Z5737,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,Z7397,Z2578,Z2578⟩,Z3309⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3661,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5079,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1940 101),(R Z6456 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2800 u120 120),(R (R Z7772 u40 40) u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u68 Z608 68),Z4068,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5182,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6972 u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z753,Z4360,Z753,Z753⟩,⟨(R u91 Z1426 91),(R Z5467 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,Z7190,Z2421,Z2421⟩,(R Z3210 u94 94)⟩,⟨⟨Z905,Z4652,Z905,Z905⟩,⟨Z1631,(R Z5776 u36 36),Z1631,Z1631⟩,⟨Z2623,(R (R Z7462 u40 40) u104 104),Z2623,Z2623⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3394,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z911,Z4676,Z911,Z911⟩,⟨Z1650,Z5799,Z1650,Z1650⟩,⟨Z2636,(R (R Z7467 u40 40) u104 104),Z2636,Z2636⟩⟩,⟨⟨(R u1 Z408 1),Z3725,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1106 30),Z5086,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1970 37),(R (R (R Z6538 u40 40) u98 98) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2805 u120 120),(R (R Z7804 u40 40) u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z640,Z4092,Z640,Z640⟩,⟨Z1238,Z5192,Z1238,Z1238⟩,⟨(R u37 Z2285 37),(R Z6995 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z759,Z4380,Z759,Z759⟩,⟨Z1447,Z5475,Z1447,Z1447⟩,⟨Z2430,Z7203,Z2430,Z2430⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3471,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),Z4945,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1734 u36 36),Z6032,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2662,(R (R Z7540 u40 40) u104 104),Z2662,Z2662⟩⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,⟨Z1133,Z5108,Z1133,Z1133⟩,⟨(R u121 Z2106 121),(R (R Z6616 u40 40) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2860 56),Z7849,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u30 Z674 30),Z4160,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1319 30),Z5350,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2339,Z7033,Z2339,Z2339⟩,Z3074⟩,⟨⟨Z778,Z4448,Z778,Z778⟩,⟨(R u30 Z1510 30),Z5601,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2464,(R (R Z7271 u40 40) u104 104),Z2464,Z2464⟩,Z3265⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3572,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R Z1013 u4 4),(R Z5018 u36 36),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6116,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2699 u120 120),Z7658,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z510 u66 66),Z3830,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1181,Z5139,Z1181,Z1181⟩,⟨(R Z2168 u98 98),Z6898,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u30 Z690 30),Z4232,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1380 91),Z5387,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2367,Z7089,Z2367,Z2367⟩,(R u121 Z3138 121)⟩,⟨⟨Z810,Z4520,Z810,Z810⟩,⟨(R u30 Z1526 30),Z5693,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2537,(R Z7356 u98 98),Z2537,Z2537⟩,Z3283⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3632,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1033,Z5064,Z1033,Z1033⟩,⟨(R u101 Z1899 101),(R (R Z6317 u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2758,(R (R (R Z7744 u40 40) u98 98) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z566,Z3874,Z566,Z566⟩,⟨(R u8 Z1207 8),Z5163,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2226 44),Z6927,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z2946⟩,⟨⟨(R Z723 u94 94),Z4308,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1397 27),Z5434,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2395,(R (R Z7148 u40 40) u104 104),Z2395,Z2395⟩,Z3187⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4596,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1590 91),Z5752,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),Z7408,(R Z2590 u98 98),(R Z2590 u98 98)⟩,(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3415,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z918,Z4700,Z918,Z918⟩,⟨(R Z1654 u94 94),Z5815,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2644,Z7477,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z434 65),Z3732,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1110 30),(R Z5092 u36 36),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1974 37),(R Z6554 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2813 56),(R (R Z7808 u40 40) u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,⟨(R (R Z1251 u72 72) u120 120),Z5266,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2299,Z7005,Z2299,Z2299⟩,(R u121 Z2982 121)⟩,⟨⟨Z764,Z4396,Z764,Z764⟩,⟨(R u85 Z1487 85),Z5491,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2434,(R (R Z7230 u40 40) u104 104),Z2434,Z2434⟩,Z3241⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3508,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z970 91),Z4960,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,(R (R Z6069 u40 40) u104 104),Z1765,Z1765⟩,⟨Z2677,(R (R Z7544 u40 40) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z485,Z3776,Z485,Z485⟩,⟨(R Z1147 u94 94),Z5113,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2126,(R (R Z6624 u40 40) u104 104),Z2126,Z2126⟩,(R u56 Z2866 56)⟩,⟨⟨Z678,Z4180,Z678,Z678⟩,⟨Z1347,Z5358,Z1347,Z1347⟩,⟨Z2348,(R Z7043 u98 98),Z2348,Z2348⟩,Z3100⟩,⟨⟨(R u8 Z786 8),Z4468,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1514 30),Z5618,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7292,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3270⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3579,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u68 Z1018 68),Z5027,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1879 37),(R (R Z6140 u40 40) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2722 u21 21),(R (R Z7664 u40 40) u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u27 Z531 27),Z3839,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1186 85),(R Z5148 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2175 44),Z6905,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2934 121)⟩,⟨⟨Z701,Z4252,Z701,Z701⟩,⟨(R u91 Z1384 91),Z5397,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,Z7112,Z2374,Z2374⟩,(R u121 Z3149 121)⟩,⟨⟨Z819,Z4536,Z819,Z819⟩,⟨(R u27 Z1559 27),(R Z5708 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2554,(R (R Z7373 u40 40) u104 104),Z2554,Z2554⟩,Z3294⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3639,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z5070,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1910 37),Z6328,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2771,(R Z7756 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R Z586 u4 4),Z3882,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5172,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u44 Z2233 44),(R (R Z6938 u40 40) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z732,Z4324,Z732,Z732⟩,⟨(R u27 Z1401 27),Z5443,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2407,Z7158,Z2407,Z2407⟩,Z3198⟩,⟨⟨Z883,Z4616,Z883,Z883⟩,⟨(R u91 Z1597 91),(R Z5756 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z7428,Z2594,Z2594⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z4728,Z927,Z927⟩,⟨(R Z1658 u94 94),Z5841,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u56 Z2648 56),(R (R Z7504 u40 40) u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1114,Z5096,Z1114,Z1114⟩,⟨(R u101 Z1998 101),(R (R Z6570 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2847,(R (R Z7812 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z665 u69 69),Z4128,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5283,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),(R (R Z7013 u40 40) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z770,Z4416,Z770,Z770⟩,⟨(R u30 Z1502 30),Z5535,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2439,(R Z7252 u98 98),Z2439,Z2439⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3515,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z979 91),Z4980,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1788 u36 36),Z6080,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2687,Z7561,Z2687,Z2687⟩⟩,⟨⟨Z495,Z3787,Z495,Z495⟩,⟨(R Z1170 u21 21),Z5118,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2133 44),Z6668,(R u44 Z2133 44),(R u44 Z2133 44)⟩,(R u56 Z2874 56)⟩,⟨⟨Z682,Z4196,Z682,Z682⟩,⟨(R Z1356 u94 94),Z5366,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2353,(R (R Z7060 u40 40) u104 104),Z2353,Z2353⟩,Z3105⟩,⟨⟨(R u8 Z794 8),Z4484,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1518 30),Z5636,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7301,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3274⟩⟩,⟨⟨⟨Z247,Z3602,Z247,Z247⟩,⟨(R u68 Z1025 68),Z5039,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1889 101),Z6160,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7674,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3858,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1190 85),(R Z5152 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2211,Z6911,Z2211,Z2211⟩,(R u121 Z2938 121)⟩,⟨⟨Z708,Z4268,Z708,Z708⟩,⟨(R u91 Z1389 91),Z5405,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2378,(R Z7133 u98 98),Z2378,Z2378⟩,(R u30 Z3167 30)⟩,⟨⟨Z826,(R Z4556 u36 36),Z826,Z826⟩,⟨(R u27 Z1566 27),Z5731,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,Z7383,Z2568,Z2568⟩,Z3302⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3645,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1079 85),Z5076,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1914 37),(R (R Z6370 u40 40) u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2797,(R Z7765 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u68 Z602 68),Z4052,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5178,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u44 Z2242 44),(R Z6949 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2954 57)⟩,⟨⟨Z739,Z4344,Z739,Z739⟩,⟨(R u91 Z1423 91),Z5459,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2417,(R Z7178 u98 98),Z2417,Z2417⟩,(R Z3207 u94 94)⟩,⟨⟨Z898,Z4640,Z898,Z898⟩,⟨(R u30 Z1621 30),(R Z5765 u36 36),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2616,(R Z7449 u98 98),Z2616,Z2616⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3446,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z934 u66 66),Z4914,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5854,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2654 56),(R (R (R Z7523 u40 40) u98 98) u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z472,Z3750,Z472,Z472⟩,⟨(R u85 Z1125 85),Z5103,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2093 121),(R (R Z6607 u40 40) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2855 u120 120),(R (R Z7816 u40 40) u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),Z4144,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5322,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z7023,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z774,(R Z4432 u36 36),Z774,Z774⟩,⟨(R u30 Z1506 30),Z5587,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u44 Z2447 44),(R (R Z7267 u40 40) u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z5009,Z989,Z989⟩,⟨Z1814,Z6096,Z1814,Z1814⟩,⟨(R Z2694 u120 120),(R Z7648 u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,⟨(R u85 Z1176 85),Z5131,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2162,Z6704,Z2162,Z2162⟩,(R u56 (R Z2885 u40 40) 56)⟩,⟨⟨Z686,(R Z4216 u36 36),Z686,Z686⟩,⟨(R u27 Z1371 27),(R Z5377 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2361,(R (R Z7074 u40 40) u104 104),Z2361,Z2361⟩,(R u57 Z3118 57)⟩,⟨⟨Z804,Z4504,Z804,Z804⟩,⟨(R u30 Z1522 30),Z5661,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u121 Z2516 121),Z7314,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3614,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u68 Z1029 68),Z5057,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1894 101),Z6210,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7733 u40 40) u98 98) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3862,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1201,Z5157,Z1201,Z1201⟩,⟨(R Z2220 u108 108),(R Z6922 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z718 u94 94),Z4288,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1393 91),Z5424,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z7139,Z2382,Z2382⟩,(R u30 Z3177 30)⟩,⟨⟨Z830,(R Z4580 u36 36),Z830,Z830⟩,⟨(R u91 Z1580 91),Z5740,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2580,Z7399,Z2580,Z2580⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3663,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5081,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1941 101),(R (R Z6462 u40 40) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2801 u120 120),(R (R Z7773 u40 40) u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z614 u108 108),Z4072,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5184,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2276,(R (R Z6974 u40 40) u104 104),Z2276,Z2276⟩,(R u121 Z2974 121)⟩,⟨⟨Z754,Z4364,Z754,Z754⟩,⟨(R u91 Z1427 91),(R Z5468 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2425,(R Z7192 u98 98),Z2425,Z2425⟩,Z3211⟩,⟨⟨Z906,Z4656,Z906,Z906⟩,⟨Z1640,(R Z5780 u36 36),Z1640,Z1640⟩,⟨Z2626,(R (R Z7463 u40 40) u104 104),Z2626,Z2626⟩,Z3384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36678 ok36678)
